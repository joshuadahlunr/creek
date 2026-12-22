// Allocator-backed containers in the style DOIR v2 is written in: `Vec(T)`, `PagedVec(T)` and `Map(K, V)`.

export enum struct ContainerError {
	OutOfMemory = 1,
	OutOfRange = 2,
};

export constexpr type Vec(constexpr type T) {
	return struct {
		T *data;
		size_t length;
		size_t capacity;
		creek::Allocator allocator;

		creek::Result(void, ContainerError) push(Self *self, T value) {
			if (self->length == self->capacity) {
				size_t grown = self->capacity == 0 ? 4 : self->capacity * 2;
				void *moved = self->allocator.reallocate(self->data, self->capacity * sizeof(T), grown * sizeof(T), alignof(T));
				if (moved == nullptr) return .Error(.OutOfMemory);
				self->data = (T *)moved;
				self->capacity = grown;
			}
			self->data[self->length] = value;
			self->length += 1;
			return .Ok;
		}

		creek::Option(T) at(const Self *self, size_t index) {
			if (index >= self->length) return .None;
			return .Value(self->data[index]);
		}

		T[] items(Self *self) { return self->data[0..<self->length]; }

		void release(Self *self) {
			if (self->data != nullptr) self->allocator.deallocate(self->data, self->capacity * sizeof(T), alignof(T));
			self->data = nullptr;
			self->length = 0;
			self->capacity = 0;
		}
	};
}

// Elements never move, so a pointer to one stays valid as it grows.
export constexpr type PagedVec(constexpr type T) {
	return struct {
		constexpr size_t PAGE = 8;
		T *pages[16];
		size_t length;
		creek::Allocator allocator;

		creek::Result(T *, ContainerError) push(Self *self, T value) {
			size_t page = self->length / Self::PAGE;
			if (page >= 16) return .Error(.OutOfRange);
			if (self->pages[page] == nullptr) {
				void *fresh = self->allocator.allocate(Self::PAGE * sizeof(T), alignof(T));
				if (fresh == nullptr) return .Error(.OutOfMemory);
				self->pages[page] = (T *)fresh;
			}
			T *slot = &self->pages[page][self->length % Self::PAGE];
			*slot = value;
			self->length += 1;
			return .Ok(slot);
		}

		T *at(Self *self, size_t index) { return &self->pages[index / Self::PAGE][index % Self::PAGE]; }

		void release(Self *self) {
			for (size_t page : 0..<16) {
				if (self->pages[page] != nullptr) self->allocator.deallocate(self->pages[page], Self::PAGE * sizeof(T), alignof(T));
				self->pages[page] = nullptr;
			}
			self->length = 0;
		}
	};
}

// Open addressing with linear probing; the key is hashed through its integer value.
export constexpr type Map(constexpr type K, constexpr type V) {
	return struct {
		constexpr type Entry = struct {
			K key;
			V value;
			bool used;
		};
		Entry *entries;
		size_t count;
		size_t capacity;
		creek::Allocator allocator;

		static size_t slot_of(const Entry *entries, size_t capacity, K key) {
			size_t slot = (size_t)(((uint64_t)key * 11400714819323198485ull) >> 32) & (capacity - 1);
			while (entries[slot].used && entries[slot].key != key) slot = (slot + 1) & (capacity - 1);
			return slot;
		}

		creek::Result(void, ContainerError) grow(Self *self) {
			size_t capacity = self->capacity == 0 ? 8 : self->capacity * 2;
			Entry *fresh = (Entry *)self->allocator.allocate(capacity * sizeof(Entry), alignof(Entry));
			if (fresh == nullptr) return .Error(.OutOfMemory);
			for (size_t i : 0..<capacity) fresh[i].used = false;
			for (size_t i : 0..<self->capacity) {
				if (self->entries[i].used) fresh[Self::slot_of(fresh, capacity, self->entries[i].key)] = self->entries[i];
			}
			if (self->entries != nullptr) self->allocator.deallocate(self->entries, self->capacity * sizeof(Entry), alignof(Entry));
			self->entries = fresh;
			self->capacity = capacity;
			return .Ok;
		}

		creek::Result(void, ContainerError) put(Self *self, K key, V value) {
			if ((self->count + 1) * 4 > self->capacity * 3) self->grow() or return;
			Entry *entry = &self->entries[Self::slot_of(self->entries, self->capacity, key)];
			if (!entry->used) self->count += 1;
			*entry = { .key = key, .value = value, .used = true };
			return .Ok;
		}

		creek::Option(V) get(const Self *self, K key) {
			if (self->capacity == 0) return .None;
			const Entry *entry = &self->entries[Self::slot_of(self->entries, self->capacity, key)];
			if (!entry->used) return .None;
			return .Value(entry->value);
		}

		void release(Self *self) {
			if (self->entries != nullptr) self->allocator.deallocate(self->entries, self->capacity * sizeof(Entry), alignof(Entry));
			self->entries = nullptr;
			self->count = 0;
			self->capacity = 0;
		}
	};
}
