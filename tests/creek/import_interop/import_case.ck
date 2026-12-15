import "helper_mod.doir" as hmod;
import <stdio.h> as c;
import "clean_hdr.h" as hdr;

#ifdef SECRET_MACRO
#error "import leaked header macro into caller preprocessor!"
#endif

int main(void) {
	int scaled = hmod::scale(6);
	int fac = hmod::factor;
	int secret = hdr::SECRET_MACRO;
	int mode = hdr::MODE_OK;
	int eof = c::EOF;
	c::printf("%d %d %d %d %d\n", scaled, fac, secret, mode, eof);
	return 0;
}
