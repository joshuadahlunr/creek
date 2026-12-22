unittest "passing" {
	creek::expect(1 + 1 == 2);
}

unittest "failing" {
	creek::expect(2 + 2 == 5);
}
