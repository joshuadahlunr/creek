#if !defined(__CREEK__) || !defined(__CREEK_EXTENSIONS__)
#error missing __CREEK__ predefined macro
#endif
int type = ANSWER;
#ifdef __CREEK_DIALECT__
int dialect_flag = __CREEK_DIALECT__;
#endif
int main(void) {
	return type;
}
