// error: struct
// dialect: creek

typedef int NotRecord;

[[creek::cxx::method(NotRecord)]]
int bad_target(NotRecord *p) { return *p; }

int main(void) { return 0; }
