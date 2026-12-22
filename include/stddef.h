#if !defined(__need_size_t) && !defined(__need_ptrdiff_t) && !defined(__need_wchar_t) && !defined(__need_NULL) && !defined(__need_wint_t)
#ifndef _CREEK_BUILTIN_STDDEF_H
#define _CREEK_BUILTIN_STDDEF_H
#define _CREEK_STDDEF_ALL 1
#endif
#endif

#if defined(_CREEK_STDDEF_ALL) || defined(__need_size_t)
#ifndef __SIZE_T_DEFINED
#define __SIZE_T_DEFINED
typedef __SIZE_TYPE__ size_t;
#endif
#undef __need_size_t
#endif

#if defined(_CREEK_STDDEF_ALL) || defined(__need_ptrdiff_t)
#ifndef __PTRDIFF_T_DEFINED
#define __PTRDIFF_T_DEFINED
typedef __PTRDIFF_TYPE__ ptrdiff_t;
#endif
#undef __need_ptrdiff_t
#endif

#if defined(_CREEK_STDDEF_ALL) || defined(__need_wchar_t)
#ifndef __WCHAR_T_DEFINED
#define __WCHAR_T_DEFINED
typedef __WCHAR_TYPE__ wchar_t;
#endif
#undef __need_wchar_t
#endif

#if defined(_CREEK_STDDEF_ALL) || defined(__need_wint_t)
#ifndef __WINT_T_DEFINED
#define __WINT_T_DEFINED
typedef __WINT_TYPE__ wint_t;
#endif
#undef __need_wint_t
#endif

#if defined(_CREEK_STDDEF_ALL) || defined(__need_NULL)
#ifndef NULL
#define NULL ((void *)0)
#endif
#undef __need_NULL
#endif

#if defined(_CREEK_STDDEF_ALL)
#define __STDC_VERSION_STDDEF_H__ 202311L
typedef typeof(nullptr) nullptr_t;
typedef struct {
	long long __max_align_ll;
	long double __max_align_ld;
} max_align_t;
#define offsetof(type, member) __builtin_offsetof(type, member)
#define unreachable() __builtin_unreachable()
#undef _CREEK_STDDEF_ALL
#endif
