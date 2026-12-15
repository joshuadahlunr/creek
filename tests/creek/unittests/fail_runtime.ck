unittest "passing" {
	creek::expect(1 + 1 == 2);
}

unittest "failing" {
	creek::expect_equal(2 + 2, 5);
}
