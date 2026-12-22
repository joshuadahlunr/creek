export constexpr int BASE = 100;
export int shared_counter = 1;

int hidden_common(void) { return 999; }

export void bump_shared(void) {
	shared_counter = shared_counter + 1;
}
