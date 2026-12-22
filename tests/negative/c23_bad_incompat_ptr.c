// error: incompatible pointer
int main(void) {
	double x = 1.0;
	double *dp = &x;
	int *ip = dp;
	return *ip;
}
