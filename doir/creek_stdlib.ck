export namespace creek {
	export inline [[noreturn]] void unreachable(void) {
		__builtin_trap();
	}

	export inline constexpr const char[] from_cstr(const char *s) {
		if (s == nullptr) {
			const char *empty = "";
			return empty[0..<0];
		}
		size_t n = 0;
		while (s[n] != '\0') {
			n += 1;
		}
		return s[0..<n];
	}

	export namespace detail {
		export constexpr type InvokeResult(constexpr type Fn, constexpr type Arg) {
			return typeof_unqual((*((Fn *)0))(*((Arg *)0)));
		}

		export constexpr type InvokeNoArgumentsResult(constexpr type Fn) {
			return typeof_unqual((*((Fn *)0))());
		}

		export inline void *heap_alloc(void *ctx, size_t size, size_t align) {
			(void)ctx;
			return doir::std::os::heap::allocate(size, align);
		}

		export inline void *heap_realloc(void *ctx, void *ptr, size_t old_size, size_t new_size, size_t align) {
			(void)ctx;
			(void)old_size;
			return doir::std::os::heap::reallocate(ptr, new_size, align);
		}

		export inline void heap_free(void *ctx, void *ptr, size_t size, size_t align) {
			(void)ctx;
			(void)size;
			(void)align;
			doir::std::os::heap::free(ptr);
		}
	}

	export constexpr type Option(constexpr type T) {
		return enum union {
			None;
			Value(T value);

			constexpr type ValueType = T;

			constexpr bool is_value(const Self *self) {
				return switch (*self) {
					case .Value(_) => true;
					case .None => false;
				};
			}

			constexpr bool is_none(const Self *self) {
				return switch (*self) {
					case .Value(_) => false;
					case .None => true;
				};
			}

			constexpr T unwrap(const Self *self) {
				return switch (*self) {
					case .Value(v) => v;
					case .None => creek::panic("Option::unwrap called on None");
				};
			}

			constexpr creek::Result(T, Err) ok_or(constexpr type Err, const Self *self, Err error) {
				return switch (*self) {
					case .Value(v) => .Ok(v);
					case .None => .Error(error);
				};
			}

			constexpr bool operator error(const Self *self) {
				return switch (*self) {
					case .Value(_) => false;
					case .None => true;
				};
			}

			constexpr Self operator error(void) {
				return .None;
			}

			constexpr switch (T) {
				case void => {}
				default => {
					constexpr T operator or(const Self *self) {
						return self.unwrap();
					}

					constexpr T *as_ptr(Self *self) {
						return switch (*self) {
							case .Value(*v) => v;
							case .None => nullptr;
						};
					}

					constexpr const T *as_const_ptr(const Self *self) {
						return switch (*self) {
							case .Value(*v) => v;
							case .None => nullptr;
						};
					}
				}
			}
		};
	}

	export constexpr type Result(constexpr type T, constexpr type E) {
		return enum union {
			Ok(T value);
			Error(E error);

			constexpr type ValueType = T;
			constexpr type ErrorType = E;

			constexpr bool is_ok(const Self *self) {
				return switch (*self) {
					case .Ok(_) => true;
					case .Error(_) => false;
				};
			}

			constexpr bool is_error(const Self *self) {
				return switch (*self) {
					case .Ok(_) => false;
					case .Error(_) => true;
				};
			}

			constexpr T unwrap(const Self *self) {
				return switch (*self) {
					case .Ok(v) => v;
					case .Error(_) => creek::panic("Result::unwrap called on Error");
				};
			}

			constexpr E unwrap_error(const Self *self) {
				return switch (*self) {
					case .Error(e) => e;
					case .Ok(_) => creek::panic("Result::unwrap_error called on Ok");
				};
			}

			constexpr creek::Option(T) to_option(const Self *self) {
				return switch (*self) {
					case .Ok(v) => .Value(v);
					case .Error(_) => .None;
				};
			}

			constexpr creek::Result(T, creek::detail::InvokeResult(Fn, E)) map_error(constexpr type Fn, const Self *self, Fn fn) {
				return switch (*self) {
					case .Ok(v) => .Ok(v);
					case .Error(e) => .Error(fn(e));
				};
			}

			constexpr switch (E) {
				case void => {
					constexpr bool operator error(const Self *self) {
						return switch (*self) {
							case .Ok(_) => false;
							case .Error(_) => true;
						};
					}

					constexpr Self operator error(void) {
						return .Error;
					}
				}
				default => {
					constexpr creek::Option(E) operator error(const Self *self) {
						return switch (*self) {
							case .Ok(_) => .None;
							case .Error(e) => .Value(e);
						};
					}

					constexpr Self operator error(E err) {
						return .Error(err);
					}
				}
			}

			constexpr switch (T) {
				case void => {}
				default => {
					constexpr T operator or(const Self *self) {
						return self.unwrap();
					}

					constexpr T *as_ptr(Self *self) {
						return switch (*self) {
							case .Ok(*v) => v;
							case .Error(_) => nullptr;
						};
					}

					constexpr const T *as_const_ptr(const Self *self) {
						return switch (*self) {
							case .Ok(*v) => v;
							case .Error(_) => nullptr;
						};
					}
				}
			}
		};
	}

	export struct Allocator {
		void *ctx;
		void *(*alloc_fn)(void *ctx, size_t size, size_t align);
		void *(*realloc_fn)(void *ctx, void *ptr, size_t old_size, size_t new_size, size_t align);
		void (*free_fn)(void *ctx, void *ptr, size_t size, size_t align);

		inline void *allocate(const Self *self, size_t size, size_t align) {
			return self->alloc_fn(self->ctx, size, align);
		}

		inline void *reallocate(const Self *self, void *ptr, size_t old_size, size_t new_size, size_t align) {
			return self->realloc_fn(self->ctx, ptr, old_size, new_size, align);
		}

		inline void deallocate(const Self *self, void *ptr, size_t size, size_t align) {
			self->free_fn(self->ctx, ptr, size, align);
		}
	};

	export inline creek::Allocator heap_allocator(void) {
		return {
			.ctx = nullptr,
			.alloc_fn = creek::detail::heap_alloc,
			.realloc_fn = creek::detail::heap_realloc,
			.free_fn = creek::detail::heap_free,
		};
	}

	export constexpr creek::Option(T) checked_add(constexpr type T, T a, T b) {
		if (doir::std::would_overflow::add(a, b)) return .None;
		return .Value(a + b);
	}

	export constexpr creek::Option(T) checked_sub(constexpr type T, T a, T b) {
		if (doir::std::would_overflow::subtract(a, b)) return .None;
		return .Value(a - b);
	}

	export constexpr creek::Option(T) checked_mul(constexpr type T, T a, T b) {
		if (doir::std::would_overflow::multiply(a, b)) return .None;
		return .Value(a * b);
	}

	export constexpr T clz(constexpr type T, T v) {
		return doir::std::integer::leading_zeros(v);
	}

	export constexpr T ctz(constexpr type T, T v) {
		return doir::std::integer::trailing_zeros(v);
	}

	export constexpr T popcount(constexpr type T, T v) {
		return doir::std::integer::count_ones(v);
	}

	export constexpr T rotl(constexpr type T, T v, T amount) {
		return doir::std::integer::rotate_left(v, amount);
	}

	export constexpr T rotr(constexpr type T, T v, T amount) {
		return doir::std::integer::rotate_right(v, amount);
	}

	export namespace detail {
		export constexpr type EnumeratedItem(constexpr type T) {
			return struct {
				size_t index;
				T value;
			};
		}

		export constexpr type EnumerateRange(constexpr type T) {
			return struct {
				const T[] slice;
				size_t cursor;

				constexpr type ValueType = T;

				creek::Option(creek::detail::EnumeratedItem(T)) operator next(Self *self) {
					if (self->cursor >= self->slice.length())
						return .None;
					size_t idx = self->cursor;
					self->cursor = idx + 1;
					creek::detail::EnumeratedItem(T) item = { .index = idx, .value = self->slice[idx] };
					return .Value(item);
				}
			};
		}

		export constexpr type EnumerateIteratorRange(constexpr type Iter, constexpr type Item) {
			return struct {
				Iter inner;
				size_t cursor;

				constexpr type ValueType = Item;

				creek::Option(creek::detail::EnumeratedItem(Item)) operator next(Self *self) {
					auto val = self->inner->operator next() or return .None;
					size_t idx = self->cursor;
					self->cursor = idx + 1;
					creek::detail::EnumeratedItem(Item) item = { .index = idx, .value = val };
					return .Value(item);
				}
			};
		}

		export constexpr type EnumeratedIterable(constexpr type R) {
			constexpr if (compiles(((R *)0)->operator for())) {
				constexpr type Iter = typeof_unqual(((R *)0)->operator for());
				constexpr type Item = typeof_unqual(((Iter *)0)->operator next().unwrap());
				return creek::detail::EnumerateIteratorRange(Iter, Item);
			} else {
				constexpr type Item = typeof_unqual(((R *)0)->operator next().unwrap());
				return creek::detail::EnumerateIteratorRange(R, Item);
			}
		}

		export constexpr type EnumeratedMutableItem(constexpr type T) {
			return struct {
				size_t index;
				T *value;
			};
		}

		export constexpr type EnumerateMutableRange(constexpr type T) {
			return struct {
				T[] slice;
				size_t cursor;

				constexpr type ValueType = T;

				creek::Option(creek::detail::EnumeratedMutableItem(T)) operator next(Self *self) {
					if (self->cursor >= self->slice.length())
						return .None;
					size_t idx = self->cursor;
					self->cursor = idx + 1;
					creek::detail::EnumeratedMutableItem(T) item = { .index = idx, .value = &self->slice[idx] };
					return .Value(item);
				}
			};
		}

		export constexpr type ReverseRange(constexpr type T) {
			return struct {
				const T[] slice;
				size_t remaining;

				creek::Option(T) operator next(Self *self) {
					if (self->remaining == 0)
						return .None;
					size_t next_idx = self->remaining - 1;
					self->remaining = next_idx;
					return .Value(self->slice[next_idx]);
				}
			};
		}

		export constexpr type ReverseMutableRange(constexpr type T) {
			return struct {
				T[] slice;
				size_t remaining;

				creek::Option(T *) operator next(Self *self) {
					if (self->remaining == 0)
						return .None;
					size_t next_idx = self->remaining - 1;
					self->remaining = next_idx;
					return .Value(&self->slice[next_idx]);
				}
			};
		}

		export constexpr type StepRange(constexpr type T) {
			return struct {
				T current;
				T stop;
				T step;

				creek::Option(T) operator next(Self *self) {
					if (self->step == 0)
						return .None;
					if (self->step > 0) {
						if (self->current >= self->stop)
							return .None;
					} else {
						if (self->current <= self->stop)
							return .None;
					}
					T val = self->current;
					self->current = val + self->step;
					return .Value(val);
				}
			};
		}
	}

	export creek::detail::EnumerateRange(T) enumerate(constexpr type T, const T[] slice) {
		return { .slice = slice, .cursor = 0 };
	}

	export creek::detail::EnumeratedIterable(R) enumerate(constexpr type R, R iterable) {
		constexpr if (compiles(iterable.operator for())) {
			auto it = iterable.operator for();
			return { .inner = it, .cursor = 0 };
		} else {
			constexpr if (compiles(iterable->operator for())) {
				auto it = iterable->operator for();
				return { .inner = it, .cursor = 0 };
			} else {
				auto it = iterable;
				return { .inner = it, .cursor = 0 };
			}
		}
	}

	export creek::detail::EnumerateMutableRange(T) enumerate_mutable(constexpr type T, T[] slice) {
		return { .slice = slice, .cursor = 0 };
	}

	export creek::detail::ReverseRange(T) reverse(constexpr type T, const T[] slice) {
		return { .slice = slice, .remaining = slice.length() };
	}

	export creek::detail::ReverseMutableRange(T) reverse_mutable(constexpr type T, T[] slice) {
		return { .slice = slice, .remaining = slice.length() };
	}

	export creek::detail::StepRange(T) range(constexpr type T, T start, T stop, T step = 1) {
		return { .current = start, .stop = stop, .step = step };
	}

	export creek::Option(P) pointer_to_option(constexpr type P, P p) {
		if (p == nullptr) return .None;
		return .Value(p);
	}

	export creek::Result(P, Err) pointer_or(constexpr type P, constexpr type Err, P p, Err error) {
		if (p == nullptr) return .Error(error);
		return .Ok(p);
	}

	// `errno` bridge (CK-Errno): C's thread-local error side channel becomes a typed `creek::Result(T, creek::Errno)` at the call site.
	export typedef creek::Distinct(int) Errno;

	export namespace detail {
		// The C library's per-thread `errno` (glibc and musl spell it `__errno_location`).
		[[creek::link_name("__errno_location")]] extern int *c_errno_location(void);

		export inline int *errno_location(void) {
			return c_errno_location();
		}
	}

	export creek::Result(T, creek::Errno) from_errno(constexpr type T, T value, constexpr T failure) {
		if (value == failure) return .Error((creek::Errno)*creek::detail::errno_location());
		return .Ok(value);
	}

	export creek::Result(creek::detail::InvokeNoArgumentsResult(Fn), creek::Errno) from_cleared_errno(constexpr type Fn, Fn call) {
		int *location = creek::detail::errno_location();
		*location = 0;
		auto value = call();
		if (*location != 0) return .Error((creek::Errno)*location);
		return .Ok(value);
	}

	export inline creek::Result(void, creek::Errno) from_error_code(int code) {
		if (code != 0) return .Error((creek::Errno)code);
		return .Ok();
	}
}
