export enum union ModShape {
	Empty;
	Dot(int v);
	Box { int w; int h; };
};

export int mod_area(ModShape s) {
	return switch (s) {
		case .Empty => 0;
		case .Dot(v) => v;
		case .Box { .w, .h } => w * h;
	};
}
