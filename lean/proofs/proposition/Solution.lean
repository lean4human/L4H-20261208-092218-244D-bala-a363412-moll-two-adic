-- trureturing-ref: 319003fd4fb142c40fd66dcc33ac1295944461b1
import Target
import D5.S3.Arith.Congruence.BalaA363411
import Mathlib.Analysis.SpecialFunctions.Log.Base

open scoped BigOperators
open Filter

private def raw (x : ℤ) : ℤ√(-3) := ⟨1, x⟩

/-- Eight consecutive factors starting at 8x+1, divided by 16. -/
private def block (x : ℤ) : ℤ√(-3) :=
  ⟨17311 + 16 * (5308416*x^8 + 23887872*x^7 + 44513280*x^6 + 44416512*x^5 +
      25565904*x^4 + 8473248*x^3 + 1501233*x^2 + 113427*x),
   -147924 - 16 * (1769472*x^7 + 6967296*x^6 + 11257344*x^5 + 9616320*x^4 +
      4652760*x^3 + 1261008*x^2 + 174386*x)⟩

private def rawSeg (x : ℤ) (k : ℕ) : ℤ√(-3) :=
  ∏ j ∈ Finset.range k, raw (x + (j : ℤ) + 1)

private theorem rawSeg_succ (x : ℤ) (k : ℕ) :
    rawSeg x (k + 1) = rawSeg x k * raw (x + (k : ℤ) + 1) :=
  Finset.prod_range_succ _ _

private theorem raw_eight (x : ℤ) : rawSeg (8*x) 8 = (16 : ℤ√(-3)) * block x := by
  simp only [rawSeg, Finset.prod_range_succ, Finset.range_zero,
    Finset.prod_empty, one_mul, raw, block]
  apply Zsqrtd.ext <;>
    simp [Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring

private def seg (x k : ℕ) : ℤ√(-3) := ∏ j ∈ Finset.range k, block ((x : ℤ) + (j : ℤ))

private theorem seg_add (x k l : ℕ) : seg x (k + l) = seg x k * seg (x + k) l := by
  simp only [seg, Finset.prod_range_add, Nat.cast_add]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  congr 1
  ring

private def CoeffEq (q : ℤ) (a b : ℤ√(-3)) : Prop :=
  (a.re ≡ b.re [ZMOD q]) ∧ (a.im ≡ b.im [ZMOD q])

private theorem coeff_mul {q : ℤ} {a b c d : ℤ√(-3)} (ab : CoeffEq q a b)
    (cd : CoeffEq q c d) : CoeffEq q (a*c) (b*d) := by
  refine ⟨?_, ?_⟩
  · simpa only [Zsqrtd.re_mul] using
      (ab.1.mul cd.1).add ((ab.2.mul_left (-3)).mul cd.2)
  · simpa only [Zsqrtd.im_mul] using (ab.1.mul cd.2).add (ab.2.mul cd.1)

private theorem coeff_prod {q : ℤ} (a b : ℕ → ℤ√(-3)) (k : ℕ)
    (h : ∀ j, CoeffEq q (a j) (b j)) :
    CoeffEq q (∏ j ∈ Finset.range k, a j) (∏ j ∈ Finset.range k, b j) := by
  induction k with
  | zero => simp [CoeffEq]
  | succ k ih => simpa only [Finset.prod_range_succ] using coeff_mul ih (h k)

private theorem block_congr {q x y : ℤ} (h : x ≡ y [ZMOD q]) :
    CoeffEq (16*q) (block x) (block y) := by
  have scale (a b : ℤ) (hab : a ≡ b [ZMOD q]) : 16*a ≡ 16*b [ZMOD 16*q] := by
    exact hab.mul_left'
  constructor <;> simp only [block]
  · apply Int.ModEq.add (Int.ModEq.refl 17311)
    apply scale
    have c1 := (h.pow 8).mul_left 5308416
    have c2 := c1.add ((h.pow 7).mul_left 23887872)
    have c3 := c2.add ((h.pow 6).mul_left 44513280)
    have c4 := c3.add ((h.pow 5).mul_left 44416512)
    have c5 := c4.add ((h.pow 4).mul_left 25565904)
    have c6 := c5.add ((h.pow 3).mul_left 8473248)
    have c7 := c6.add ((h.pow 2).mul_left 1501233)
    have c8 := c7.add (h.mul_left 113427)
    exact c8
  · apply Int.ModEq.sub (Int.ModEq.refl (-147924))
    apply scale
    have c1 := (h.pow 7).mul_left 1769472
    have c2 := c1.add ((h.pow 6).mul_left 6967296)
    have c3 := c2.add ((h.pow 5).mul_left 11257344)
    have c4 := c3.add ((h.pow 4).mul_left 9616320)
    have c5 := c4.add ((h.pow 3).mul_left 4652760)
    have c6 := c5.add ((h.pow 2).mul_left 1261008)
    have c7 := c6.add (h.mul_left 174386)
    exact c7

private theorem seg_shift (x k : ℕ) :
    CoeffEq (16*(k : ℤ)) (seg x k) (seg (x + k) k) := by
  apply coeff_prod
  intro j
  apply block_congr
  apply Int.modEq_iff_dvd.mpr
  exact ⟨1, by push_cast; ring⟩

private def Good (d k : ℤ) (z : ℤ√(-3)) : Prop :=
  (z.re ≡ 1 [ZMOD 2]) ∧ (z.im ≡ k*d [ZMOD 2*d])

private theorem good_mul {d k l : ℤ} {a b : ℤ√(-3)} (ha : Good d k a)
    (hb : Good d l b) (hd : (2 : ℤ) ∣ d) : Good d (k+l) (a*b) := by
  obtain ⟨u, hu⟩ := Int.modEq_iff_dvd.mp ha.1.symm
  obtain ⟨v, hv⟩ := Int.modEq_iff_dvd.mp hb.1.symm
  obtain ⟨s, hs⟩ := Int.modEq_iff_dvd.mp ha.2.symm
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hb.2.symm
  have hreA : a.re = 1 + 2*u := by linarith
  have hreB : b.re = 1 + 2*v := by linarith
  have himA : a.im = (k+2*s)*d := by linear_combination hs
  have himB : b.im = (l+2*t)*d := by linear_combination ht
  constructor
  · have hi : a.im ≡ 0 [ZMOD 2] := by
      rw [Int.modEq_zero_iff_dvd, himA]
      exact dvd_mul_of_dvd_right hd _
    simpa [Zsqrtd.re_mul] using (ha.1.mul hb.1).add ((hi.mul_left (-3)).mul_right b.im)
  · apply Int.modEq_iff_dvd.mpr
    refine ⟨-(s+t+u*(l+2*t)+v*(k+2*s)), ?_⟩
    rw [Zsqrtd.im_mul, hreA, hreB, himA, himB]
    ring

private theorem good_square {d : ℤ} {a : ℤ√(-3)} (ha : Good d 1 a) (hd : (2 : ℤ) ∣ d) :
    Good (2*d) 1 (a*a) := by
  obtain ⟨u, hu⟩ := Int.modEq_iff_dvd.mp ha.1.symm
  obtain ⟨s, hs⟩ := Int.modEq_iff_dvd.mp ha.2.symm
  have hre : a.re = 1 + 2*u := by linarith
  have him : a.im = (1+2*s)*d := by linear_combination hs
  constructor
  · have hi : a.im ≡ 0 [ZMOD 2] :=
      Int.modEq_zero_iff_dvd.mpr (by rw [him]; exact dvd_mul_of_dvd_right hd _)
    simpa [Zsqrtd.re_mul, mul_assoc] using (ha.1.mul ha.1).add ((hi.mul hi).mul_left (-3))
  · apply Int.modEq_iff_dvd.mpr
    refine ⟨-(u+s+2*u*s), ?_⟩
    rw [Zsqrtd.im_mul, hre, him]
    ring

private theorem good_block (x : ℤ) : Good 4 1 (block x) := by
  have h : CoeffEq 16 (block x) (block 0) := by
    simpa using block_congr (q := 1) (x := x) (y := 0) (by simp [Int.ModEq])
  exact ⟨(h.1.of_dvd (by decide : (2 : ℤ) ∣ 16)).trans (by decide),
    (h.2.of_dvd (by decide : (8 : ℤ) ∣ 16)).trans (by decide)⟩

/-- Shift the second half by one block length and compare with the square of the first half. -/
private theorem good_seg_pow (r x : ℕ) : Good (4 * (2 : ℤ)^r) 1 (seg x (2^r)) := by
  induction r generalizing x with
  | zero => simpa [seg] using good_block (x : ℤ)
  | succ r ih =>
    have hd : (2 : ℤ) ∣ 4 * (2 : ℤ)^r := dvd_mul_of_dvd_left (by decide) _
    have hs := good_square (ih x) hd
    have he := seg_shift x (2^r)
    have hc : (2 : ℤ) ∣ 16 * ((2^r : ℕ) : ℤ) :=
      dvd_mul_of_dvd_left (by decide) _
    have hre := (coeff_mul (q := 2)
      (show CoeffEq 2 (seg x (2^r)) (seg x (2^r)) from ⟨rfl, rfl⟩)
      ⟨(he.1.of_dvd hc).symm, (he.2.of_dvd hc).symm⟩).1.trans hs.1
    have him := (coeff_mul
      (show CoeffEq (16 * ((2^r : ℕ) : ℤ)) (seg x (2^r)) (seg x (2^r)) from ⟨rfl, rfl⟩)
      ⟨he.1.symm, he.2.symm⟩).2
    rw [pow_succ (2 : ℤ), pow_succ (2 : ℕ), Nat.mul_two, seg_add]
    refine ⟨hre, ?_⟩
    push_cast at him
    have hmod : (16 : ℤ) * 2^r = 2 * (2 * (4 * 2^r)) := by ring
    rw [hmod] at him
    convert him.trans hs.2 using 1 <;> ring

private theorem good_seg_mul (r x k : ℕ) : Good (4 * (2 : ℤ)^r) (k : ℤ) (seg x (2^r*k)) := by
  induction k with
  | zero => simp [seg, Good, Int.ModEq]
  | succ k ih =>
    rw [Nat.mul_succ, seg_add, Nat.cast_succ]
    exact good_mul ih (good_seg_pow r _) (dvd_mul_of_dvd_left (by decide) _)

private def ExactVal (e : ℕ) (z : ℤ) : Prop :=
  z ≡ (2 : ℤ)^e [ZMOD (2 : ℤ)^(e+1)]

private theorem exact_eval {e : ℕ} {z : ℤ} (h : ExactVal e z) :
    z ≠ 0 ∧ padicValInt 2 z = e := by
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp h.symm
  rw [pow_succ] at ht
  have hz : z = 2^e * (1+2*t) := by linear_combination ht
  have hu : (1 : ℤ) + 2*t ≠ 0 := by omega
  have hv : padicValInt 2 (1+2*t) = 0 := padicValInt.eq_zero_of_not_dvd (by omega)
  have hp : (2 : ℤ)^e ≠ 0 := pow_ne_zero _ (by decide)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [hz, padicValInt.mul hp hu, hv, add_zero]
  exact ⟨mul_ne_zero hp hu, by
    have hcast : (2 : ℤ)^e = ((2^e : ℕ) : ℤ) := by norm_cast
    rw [hcast, padicValInt.of_nat, padicValNat.prime_pow]⟩

private theorem exact_scale {e t : ℕ} {z : ℤ} (h : ExactVal e z) :
    ExactVal (e+t) ((2 : ℤ)^t*z) := by
  exact (by simpa only [ExactVal, pow_add, mul_left_comm, mul_comm, mul_assoc, Nat.add_comm,
    Nat.add_left_comm, Nat.add_assoc] using h.mul_left' (c := (2 : ℤ)^t))

private theorem seg_exact {m : ℕ} (hm : m ≠ 0) :
    ExactVal (2 + padicValNat 2 m) (seg 0 m).im := by
  let r := padicValNat 2 m
  obtain ⟨k, hk⟩ : 2^r ∣ m := pow_padicValNat_dvd
  have hodd : ¬ 2 ∣ k := by
    rintro ⟨u, hu⟩
    apply (show ¬ 2^(r+1) ∣ m from pow_succ_padicValNat_not_dvd (p := 2) hm)
    exact ⟨u, by rw [hk, hu, pow_succ, Nat.mul_assoc]⟩
  have hg := good_seg_mul r 0 k
  rw [← hk] at hg
  have he : (k : ℤ) * (4 * (2 : ℤ)^r) ≡ (2 : ℤ)^(2+r) [ZMOD (2 : ℤ)^((2+r)+1)] := by
    apply Int.modEq_iff_dvd.mpr
    have hkodd : (k : ℤ) % 2 = 1 := by
      rw [Nat.dvd_iff_mod_eq_zero] at hodd
      omega
    obtain ⟨q, hkform⟩ : ∃ q : ℤ, (k : ℤ) = 1+2*q := ⟨(k : ℤ)/2, by omega⟩
    refine ⟨-q, ?_⟩
    rw [pow_succ, pow_add, hkform]
    ring
  have hmod : (2 : ℤ)^(2+r+1) = 2 * (4 * 2^r) := by rw [pow_succ, pow_add]; ring
  rw [hmod] at he
  unfold ExactVal
  change _ ≡ _ [ZMOD (2 : ℤ)^(2+r+1)]
  rw [hmod]
  exact hg.2.trans he

private theorem product_add (n k : ℕ) :
    D5.S3.Arith.Congruence.BalaA363411.P (n+k) =
      D5.S3.Arith.Congruence.BalaA363411.P n * rawSeg (n : ℤ) k := by
  unfold D5.S3.Arith.Congruence.BalaA363411.P rawSeg
  rw [show n+k+1 = n+1+k by omega, Finset.prod_range_add]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  simp only [raw, Nat.cast_add, Nat.cast_one]
  congr 1
  ring

private theorem product_block (m : ℕ) :
    D5.S3.Arith.Congruence.BalaA363411.P (8*m) = ((16 : ℤ√(-3))^m) * seg 0 m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.mul_succ, product_add, ih, pow_succ, seg_add]
    push_cast
    rw [raw_eight]
    simp [seg]
    ac_rfl

private theorem re_intCast_mul (a : ℤ) (z : ℤ√(-3)) : ((a : ℤ√(-3))*z).re = a*z.re := by
  simp [Zsqrtd.re_mul]

private theorem im_intCast_mul (a : ℤ) (z : ℤ√(-3)) : ((a : ℤ√(-3))*z).im = a*z.im := by
  simp [Zsqrtd.im_mul]

private theorem block_coords (m : ℕ) :
    let P := D5.S3.Arith.Congruence.BalaA363411.P (8*m)
    P.re = (2 : ℤ)^(4*m) * (seg 0 m).re ∧
    P.im = (2 : ℤ)^(4*m) * (seg 0 m).im := by
  have h : ((16 : ℤ√(-3))^m) = (((2 : ℤ)^(4*m) : ℤ) : ℤ√(-3)) := by
    rw [pow_mul]
    push_cast
    norm_num
  dsimp only
  rw [product_block, h, re_intCast_mul, im_intCast_mul]
  exact ⟨rfl, rfl⟩

private theorem seg_mod_four (m : ℕ) :
    (seg 0 m).re ≡ 1 [ZMOD 2] ∧ (seg 0 m).im ≡ 0 [ZMOD 4] := by
  have h := good_seg_mul 0 0 m
  simp only [pow_zero, one_mul, mul_one] at h
  refine ⟨h.1, (h.2.of_dvd (by decide : (4 : ℤ) ∣ 2*4)).trans ?_⟩
  exact (dvd_mul_left (4 : ℤ) (m : ℤ)).modEq_zero_int

private theorem tail_congr (m r : ℕ) : CoeffEq 8 (rawSeg (8*(m : ℤ)) r) (rawSeg 0 r) := by
  apply coeff_prod
  intro j
  constructor
  · rfl
  · apply Int.modEq_iff_dvd.mpr
    exact ⟨-(m : ℤ), by simp [raw]⟩

private theorem seg_tail_exact (m r : ℕ) (hr : r ∈ ({1,2,3,4,5,6} : Finset ℕ)) :
    ExactVal (if r ≤ 2 then 0 else 2) ((seg 0 m)*rawSeg (8*(m : ℤ)) r).im := by
  have h4 := seg_mod_four m
  have h2 := h4.2.of_dvd (by decide : (2 : ℤ) ∣ 4)
  have ht := tail_congr m r
  have ht2 := ht.2.of_dvd (by decide : (2 : ℤ) ∣ 8)
  have he : (r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6) := by simpa using hr
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try
    change _ ≡ 1 [ZMOD 2]
    rw [Zsqrtd.im_mul]
    have hi := ht2.trans (by decide : (rawSeg 0 _).im ≡ 1 [ZMOD 2])
    simpa using (h4.1.mul hi).add (h2.mul_right (rawSeg (8*(m : ℤ)) _).re)
  all_goals
    change _ ≡ 4 [ZMOD 8]
    rw [Zsqrtd.im_mul]
    have hi := ht.2.trans (by decide : (rawSeg 0 _).im ≡ 4 [ZMOD 8])
    have hre := (ht.1.of_dvd (by decide : (2 : ℤ) ∣ 8)).trans
      (by decide : (rawSeg 0 _).re ≡ 0 [ZMOD 2])
    have ho : (seg 0 m).re * 4 ≡ 4 [ZMOD 8] := by
      simpa using h4.1.mul_right' (c := 4)
    have hz0 {a b : ℤ} (ha : a ≡ 0 [ZMOD 4]) (hb : b ≡ 0 [ZMOD 2]) :
        a*b ≡ 0 [ZMOD 8] := by
      obtain ⟨s, hs⟩ := Int.modEq_zero_iff_dvd.mp ha
      obtain ⟨t, ht⟩ := Int.modEq_zero_iff_dvd.mp hb
      exact Int.modEq_zero_iff_dvd.mpr ⟨s*t, by rw [hs, ht]; ring⟩
    have hz := hz0 h4.2 hre
    simpa using ((hi.mul_left (seg 0 m).re).trans ho).add hz

private theorem exact_sub_dvd {e : ℕ} {y z : ℤ} (h : ExactVal e y)
    (hz : (2 : ℤ)^(e+1) ∣ z) : ExactVal e (y-z) := by
  exact h.sub hz.modEq_zero_int |>.trans (by rw [sub_zero])

/-- Removing the last factor of an eight-term block preserves the imaginary valuation. -/
private theorem step_back_exact (q : ℕ) (hq : q ≠ 0) :
    (D5.S3.Arith.Congruence.BalaA363411.P (8*q-1)).im ≠ 0 ∧
      padicValInt 2 (D5.S3.Arith.Congruence.BalaA363411.P (8*q-1)).im =
      2 + padicValNat 2 q + 4*q := by
  let r := padicValNat 2 q
  let e := 2+r+4*q
  let prev := D5.S3.Arith.Congruence.BalaA363411.P (8*q-1)
  let next := D5.S3.Arith.Congruence.BalaA363411.P (8*q)
  let k : ℤ := 8*(q : ℤ)
  have hs : next = prev * raw k := by
    have he : 8*q-1+1 = 8*q := by omega
    have ha : ((8*q-1 : ℕ) : ℤ) + 1 = k := by
      calc
        _ = ((8*q-1+1 : ℕ) : ℤ) := by push_cast; rfl
        _ = k := by rw [he]; simp [k]
    have htail : rawSeg ((8*q-1 : ℕ) : ℤ) 1 = raw k := by
      rw [show (1 : ℕ) = 0+1 by rfl, rawSeg_succ]
      simpa [rawSeg] using congrArg raw ha
    simpa only [he, htail] using product_add (8*q-1) 1
  have he : (1+3*k^2)*prev.im = next.im - k*next.re := by
    rw [hs]
    simp [Zsqrtd.re_mul, Zsqrtd.im_mul, raw]
    ring
  have hb := block_coords q
  have ht : ExactVal e next.im := by
    change ExactVal e (D5.S3.Arith.Congruence.BalaA363411.P (8*q)).im
    rw [hb.2]
    exact exact_scale (t := 4*q) (seg_exact hq)
  have hd : (2 : ℤ)^(e+1) ∣ k*next.re := by
    obtain ⟨u, hu⟩ : 2^r ∣ q := pow_padicValNat_dvd
    refine ⟨(u : ℤ) * (seg 0 q).re, ?_⟩
    change 8*(q : ℤ)*(D5.S3.Arith.Congruence.BalaA363411.P (8*q)).re = _
    rw [hb.1, show (q : ℤ) = 2^r*(u : ℤ) by exact_mod_cast hu]
    simp only [e, pow_add]
    ring
  have hh := exact_eval (he.symm ▸ (exact_sub_dvd ht hd) : ExactVal e ((1+3*k^2)*prev.im))
  have hprev : prev.im ≠ 0 := right_ne_zero_of_mul hh.1
  have hf : padicValInt 2 (1+3*k^2) = 0 := by
    apply padicValInt.eq_zero_of_not_dvd
    have hk : k % 2 = 0 := by dsimp [k]; omega
    have hm : k ≡ 0 [ZMOD 2] := by simpa [Int.ModEq] using hk
    have h1 := ((hm.pow 2).mul_left 3).add_left 1
    have h2 : (1+3*k^2) ≡ 1 [ZMOD 2] := by simpa using h1
    exact fun h => (by decide : ¬ (2 : ℤ) ∣ 1) (h2.dvd_iff.mp h)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [padicValInt.mul (left_ne_zero_of_mul hh.1) hprev, hf, zero_add] at hh
  exact ⟨hprev, hh.2⟩

private theorem bounds {n : ℕ} (hn : n ≠ 0) :
    BalaA363412TwoAdic.b n ≠ 0 ∧
      4*(n/8) ≤ padicValInt 2 (BalaA363412TwoAdic.b n) ∧
      padicValInt 2 (BalaA363412TwoAdic.b n) ≤ 4*(n/8) + 6 + Nat.log 2 (n+1) := by
  let m := n/8
  let r := n%8
  have hnform : n = 8*m+r := by dsimp [m,r]; omega
  have hr : r < 8 := Nat.mod_lt _ (by decide)
  change (D5.S3.Arith.Congruence.BalaA363411.P n).im ≠ 0 ∧
      4*m ≤ padicValInt 2 (D5.S3.Arith.Congruence.BalaA363411.P n).im ∧
      padicValInt 2 (D5.S3.Arith.Congruence.BalaA363411.P n).im ≤ 4*m+6+Nat.log 2 (n+1)
  rcases eq_or_ne r 0 with h0 | h0
  · have hm : m ≠ 0 := by omega
    have he := exact_scale (t := 4*m) (seg_exact hm)
    have hl := (padicValNat_le_nat_log (p := 2) m).trans
      (Nat.log_mono_right (b := 2) (show m ≤ n+1 by omega))
    rw [h0, add_zero] at hnform
    rw [hnform, (block_coords m).2]
    obtain ⟨hz, hv⟩ := exact_eval he
    exact ⟨hz, by omega, by rw [← hnform]; omega⟩
  rcases eq_or_ne r 7 with h7 | h7
  · have he : 8*(m+1)-1 = n := by omega
    have hl := (padicValNat_le_nat_log (p := 2) (m+1)).trans
      (Nat.log_mono_right (b := 2) (show m+1 ≤ n+1 by omega))
    obtain ⟨hz, hv⟩ := step_back_exact (m+1) (by omega)
    rw [he] at hz hv
    exact ⟨hz, by omega, by omega⟩
  have hmem : r ∈ ({1,2,3,4,5,6} : Finset ℕ) := by simp; omega
  have hs := seg_tail_exact m r hmem
  have he := exact_scale (t := 4*m) hs
  have hp := product_add (8*m) r
  rw [← hnform, product_block, mul_assoc] at hp
  have hc : ((16 : ℤ√(-3))^m) = (((2 : ℤ)^(4*m) : ℤ) : ℤ√(-3)) := by
    rw [pow_mul]
    push_cast
    norm_num
  rw [hc] at hp
  have him := congrArg Zsqrtd.im hp
  rw [im_intCast_mul] at him
  push_cast at him
  rw [him]
  obtain ⟨hz, hv⟩ := exact_eval he
  split at hv <;> exact ⟨hz, by omega, by omega⟩

theorem wishpool_solution : wishpool_target_prop := by
  have hn : ∀ᶠ n : ℕ in atTop, n ≠ 0 := eventually_ne_atTop 0
  refine ⟨hn.mono (fun _ h => (bounds h).1), ?_⟩
  have hlo : Tendsto (fun n : ℕ => (1 : ℝ)/2 - 4/(n : ℝ)) atTop (nhds (1/2)) := by
    simpa only [sub_zero] using (tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ)).const_sub (1/2)
  have hlog : Tendsto (fun n : ℕ => Real.log ((n : ℝ)+1)/(n : ℝ)) atTop (nhds 0) := by
    have hc : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have ht := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp hc
    convert ht using 1
    ext n
    simp
  have hlogb : Tendsto (fun n : ℕ => Real.logb 2 ((n : ℝ)+1)/(n : ℝ)) atTop (nhds 0) := by
    simpa only [Real.logb, div_right_comm, zero_div] using hlog.div_const (Real.log 2)
  have hhi : Tendsto (fun n : ℕ => (1 : ℝ)/2 + (6/(n : ℝ) + Real.logb 2 ((n : ℝ)+1)/(n : ℝ)))
      atTop (nhds (1/2)) := by
    simpa only [add_zero] using
      ((tendsto_const_div_atTop_nhds_zero_nat (6 : ℝ)).add hlogb).const_add (1/2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [hn] with n hn
    have hp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hb : (4 : ℝ)*((n/8 : ℕ) : ℝ) ≤ (padicValInt 2 (BalaA363412TwoAdic.b n) : ℝ) := by
      exact_mod_cast (bounds hn).2.1
    have hround : (n : ℝ) ≤ 8*((n/8 : ℕ) : ℝ)+7 := by
      exact_mod_cast (show n ≤ 8*(n/8)+7 by omega)
    calc
      _ = ((n : ℝ)/2-4)/(n : ℝ) := by field_simp
      _ ≤ _ := (div_le_div_iff_of_pos_right hp).mpr (by linarith)
  · filter_upwards [hn] with n hn
    have hp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hb : (padicValInt 2 (BalaA363412TwoAdic.b n) : ℝ) ≤
        4*((n/8 : ℕ) : ℝ)+6+(Nat.log 2 (n+1) : ℝ) := by
      exact_mod_cast (bounds hn).2.2
    have hround : 8*((n/8 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (show 8*(n/8) ≤ n by omega)
    have hl : (Nat.log 2 (n+1) : ℝ) ≤ Real.logb 2 ((n : ℝ)+1) := by
      simpa using Real.natLog_le_logb (n+1) 2
    have hb' : (padicValInt 2 (BalaA363412TwoAdic.b n) : ℝ) ≤
        (n : ℝ)/2+6+Real.logb 2 ((n : ℝ)+1) := by linarith
    calc
      _ ≤ ((n : ℝ)/2+6+Real.logb 2 ((n : ℝ)+1))/(n : ℝ) :=
        (div_le_div_iff_of_pos_right hp).mpr hb'
      _ = _ := by field_simp; ring
