extern "C" int input();
extern "C" void observe(int);
extern "C" int twice(int);
void inspect(int flag) {
    int x = input();
    if (flag)
        x = twice(x);
    observe(x);
}
