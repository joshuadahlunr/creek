// error: struct
// dialect: creek

typedef int NotRecord;

[[creek::method(NotRecord)]]
int bad_target(NotRecord *p) { *p }

int main(void) { 0 }
