#ifndef _CREEK_BUILTIN_STDATOMIC_H
#define _CREEK_BUILTIN_STDATOMIC_H

#include <stddef.h>

typedef enum memory_order {
	memory_order_relaxed = 0,
	memory_order_consume = 1,
	memory_order_acquire = 2,
	memory_order_release = 3,
	memory_order_acq_rel = 4,
	memory_order_seq_cst = 5
} memory_order;

typedef _Atomic bool atomic_bool;
typedef _Atomic char atomic_char;
typedef _Atomic signed char atomic_schar;
typedef _Atomic unsigned char atomic_uchar;
typedef _Atomic short atomic_short;
typedef _Atomic unsigned short atomic_ushort;
typedef _Atomic int atomic_int;
typedef _Atomic unsigned int atomic_uint;
typedef _Atomic long atomic_long;
typedef _Atomic unsigned long atomic_ulong;
typedef _Atomic long long atomic_llong;
typedef _Atomic unsigned long long atomic_ullong;
typedef _Atomic size_t atomic_size_t;
typedef _Atomic ptrdiff_t atomic_ptrdiff_t;

#define ATOMIC_VAR_INIT(value) (value)
#define atomic_init(obj, val) (*(obj) = (val))

#define atomic_thread_fence(order) __creek_atomic_fence((order))
#define atomic_signal_fence(order) __creek_atomic_fence((order))

#define atomic_load(obj) __creek_atomic_load((obj), memory_order_seq_cst)
#define atomic_load_explicit(obj, order) __creek_atomic_load((obj), (order))
#define atomic_store(obj, desired) __creek_atomic_store((obj), (desired), memory_order_seq_cst)
#define atomic_store_explicit(obj, desired, order) __creek_atomic_store((obj), (desired), (order))
#define atomic_exchange(obj, desired) __creek_atomic_exchange((obj), (desired), memory_order_seq_cst)
#define atomic_exchange_explicit(obj, desired, order) __creek_atomic_exchange((obj), (desired), (order))
#define atomic_compare_exchange_strong(obj, expected, desired) __creek_atomic_cas_strong((obj), (expected), (desired), memory_order_seq_cst, memory_order_seq_cst)
#define atomic_compare_exchange_strong_explicit(obj, expected, desired, succ, fail) __creek_atomic_cas_strong((obj), (expected), (desired), (succ), (fail))
#define atomic_compare_exchange_weak(obj, expected, desired) __creek_atomic_cas_weak((obj), (expected), (desired), memory_order_seq_cst, memory_order_seq_cst)
#define atomic_compare_exchange_weak_explicit(obj, expected, desired, succ, fail) __creek_atomic_cas_weak((obj), (expected), (desired), (succ), (fail))

#define atomic_fetch_add(obj, arg) __creek_atomic_fetch_add((obj), (arg), memory_order_seq_cst)
#define atomic_fetch_add_explicit(obj, arg, order) __creek_atomic_fetch_add((obj), (arg), (order))
#define atomic_fetch_sub(obj, arg) __creek_atomic_fetch_sub((obj), (arg), memory_order_seq_cst)
#define atomic_fetch_sub_explicit(obj, arg, order) __creek_atomic_fetch_sub((obj), (arg), (order))
#define atomic_fetch_and(obj, arg) __creek_atomic_fetch_and((obj), (arg), memory_order_seq_cst)
#define atomic_fetch_and_explicit(obj, arg, order) __creek_atomic_fetch_and((obj), (arg), (order))
#define atomic_fetch_or(obj, arg) __creek_atomic_fetch_or((obj), (arg), memory_order_seq_cst)
#define atomic_fetch_or_explicit(obj, arg, order) __creek_atomic_fetch_or((obj), (arg), (order))
#define atomic_fetch_xor(obj, arg) __creek_atomic_fetch_xor((obj), (arg), memory_order_seq_cst)
#define atomic_fetch_xor_explicit(obj, arg, order) __creek_atomic_fetch_xor((obj), (arg), (order))

#endif
