//! Size statistics over a stream of elementary sets, kept as a histogram
//! (memory O(max size), independent of the number of sets).

#[derive(Debug, Default, Clone)]
pub struct SizeStats {
    /// hist[k] = number of sets of size k
    hist: Vec<u64>,
    count: u64,
    sum: u128,
}

impl SizeStats {
    pub fn add(&mut self, size: usize) {
        if self.hist.len() <= size {
            self.hist.resize(size + 1, 0);
        }
        self.hist[size] += 1;
        self.count += 1;
        self.sum += size as u128;
    }

    pub fn count(&self) -> u64 {
        self.count
    }

    pub fn min(&self) -> Option<usize> {
        self.hist.iter().position(|&c| c > 0)
    }

    pub fn max(&self) -> Option<usize> {
        self.hist.iter().rposition(|&c| c > 0)
    }

    pub fn mean(&self) -> Option<f64> {
        (self.count > 0).then(|| self.sum as f64 / self.count as f64)
    }

    /// k-th smallest size (0-based)
    fn kth(&self, k: u64) -> usize {
        let mut seen = 0;
        for (size, &c) in self.hist.iter().enumerate() {
            seen += c;
            if seen > k {
                return size;
            }
        }
        unreachable!("k out of range")
    }

    /// Median; for an even count the mean of the two middle values.
    pub fn median(&self) -> Option<f64> {
        if self.count == 0 {
            return None;
        }
        let lo = self.kth((self.count - 1) / 2);
        let hi = self.kth(self.count / 2);
        Some((lo + hi) as f64 / 2.0)
    }

    /// Most frequent size; ties go to the smallest size.
    pub fn mode(&self) -> Option<usize> {
        let best = *self.hist.iter().max()?;
        (best > 0).then(|| self.hist.iter().position(|&c| c == best).unwrap())
    }

    /// `key=value` fields for the stats line (empty values when there are no sets).
    pub fn fields(&self) -> String {
        self.fields_named("size")
    }

    /// Same as `fields`, with `min_<name>=...` etc.
    pub fn fields_named(&self, name: &str) -> String {
        let f = |v: Option<String>| v.unwrap_or_default();
        format!(
            "min_{name}={} max_{name}={} mean_{name}={} median_{name}={} mode_{name}={}",
            f(self.min().map(|v| v.to_string())),
            f(self.max().map(|v| v.to_string())),
            f(self.mean().map(|v| format!("{v:.3}"))),
            f(self.median().map(|v| format!("{v}"))),
            f(self.mode().map(|v| v.to_string())),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn of(sizes: &[usize]) -> SizeStats {
        let mut s = SizeStats::default();
        for &k in sizes {
            s.add(k);
        }
        s
    }

    #[test]
    fn empty() {
        let s = of(&[]);
        assert_eq!((s.min(), s.max(), s.mean(), s.median(), s.mode()), (None, None, None, None, None));
        assert_eq!(s.fields(), "min_size= max_size= mean_size= median_size= mode_size=");
    }

    #[test]
    fn odd_even_ties() {
        let s = of(&[3, 1, 2]);
        assert_eq!((s.min(), s.max(), s.median(), s.mode()), (Some(1), Some(3), Some(2.0), Some(1)));
        assert_eq!(s.mean(), Some(2.0));
        let s = of(&[1, 2, 4, 4]);
        assert_eq!((s.median(), s.mode(), s.mean()), (Some(3.0), Some(4), Some(2.75)));
        let s = of(&[5, 2, 5, 2, 7]);
        assert_eq!((s.median(), s.mode()), (Some(5.0), Some(2)));
    }
}
