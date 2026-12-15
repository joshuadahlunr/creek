import "generated_hdr.doir" as gmod;
import <stdio.h> as c;

int main(void) {
	int secret = gmod::SECRET_MACRO;
	int mode = gmod::MODE_OK;
	int added = gmod::hdr_add_one(41);
	c::printf("%d %d %d\n", secret, mode, added);
	return 0;
}
