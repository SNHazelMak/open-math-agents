#include <stdio.h>
#include <stdlib.h>
#include <setjmp.h>
#include <string.h>
static jmp_buf drat_failure;
static FILE *audit;
#define printf(...) fprintf(audit,__VA_ARGS__)
#define getc_unlocked _getc_nolock
#define putc_unlocked _putc_nolock
#define exit(status) longjmp(drat_failure,1)
#define main drat_main
#include "drat-trim.c"
__declspec(dllexport) int check(char *input, char *proof, char *log) {
    char *args[] = {"drat-trim", input, proof, NULL};
    audit = fopen(log, "a");
    if (!audit) return -1;
    int status = setjmp(drat_failure) ? -1 : drat_main(3, args);
    fclose(audit);
    return status;
}
