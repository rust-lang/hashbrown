//! Compare `insert` and `insert_unique_unchecked` operations performance.
#[cfg(feature = "default-hasher")]
use hashbrown::DefaultHashBuilder;

#[cfg(not(feature = "default-hasher"))]
use std::hash::RandomState as DefaultHashBuilder;

use criterion::Criterion;
use hashbrown::HashMap;
use std::hint::black_box;

pub(crate) fn register_benches(c: &mut Criterion) {
    let keys: Vec<String> = (0..1000).map(|i| format!("xxxx{i}yyyy")).collect();

    c.bench_function("insert", |b| {
        let mut m = HashMap::with_capacity_and_hasher(1000, DefaultHashBuilder::default());
        b.iter(|| {
            m.clear();
            for k in &keys {
                m.insert(k, k);
            }
            black_box(m.len())
        });
    });

    c.bench_function("insert_unique_unchecked", |b| {
        let mut m = HashMap::with_capacity_and_hasher(1000, DefaultHashBuilder::default());
        b.iter(|| {
            m.clear();
            for k in &keys {
                unsafe {
                    m.insert_unique_unchecked(k, k);
                }
            }
            black_box(m.len())
        });
    });
}
