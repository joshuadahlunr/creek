// error: non-exhaustive
int bad_nested(creek::Option(creek::Option(int)) o) {
	switch (o) {
		case .Value(.Value(v)) => v;
		case .None => 0;
	}
}

int main(void) {
	return bad_nested(creek::Option(creek::Option(int))::None);
}
