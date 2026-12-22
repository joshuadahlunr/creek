// error: cannot convert
struct Meters {
	double v;
	operator double(const Self *self) { return self->v; }
};

double take(double d) { return d; }

int main(void) {
	Meters m = { .v = 1.5 };
	double d = take(m);
	return (int)d;
}
