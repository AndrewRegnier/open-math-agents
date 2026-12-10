import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib

namespace OddWeird47528b7e

open Finset

/- Common arithmetic definitions for prime-power tails -/

def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e * p + 1

private theorem powerSum_eq_sum_range (p e : ℕ) :
    powerSum p e = ∑ j ∈ range (e + 1), p ^ j := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih =>
    rw [powerSum, ih, Finset.sum_mul, Finset.sum_range_succ' (fun j => p ^ j) (e + 1), pow_zero]
    simp only [pow_succ]

private theorem powerSum_eq_sigma_primePow {p e : ℕ} (hp : p.Prime) :
    powerSum p e = ∑ d ∈ (p ^ e).divisors, d := by
  rw [powerSum_eq_sum_range, Nat.sum_divisors_prime_pow hp]

private theorem powerSum_pos (p e : ℕ) : 0 < powerSum p e := by
  cases e <;> simp [powerSum]

private theorem powerSum_ge_pow (p e : ℕ) : p ^ e ≤ powerSum p e := by
  rw [powerSum_eq_sum_range]
  exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self e))

private theorem powerSum_mul_pred_lt (p e : ℕ) (hp : 1 < p) :
    powerSum p e * (p - 1) < p ^ e * p := by
  induction e with
  | zero => simp [powerSum]; omega
  | succ e ih =>
    rw [powerSum, Nat.add_mul, Nat.one_mul, pow_succ]
    have h1 : powerSum p e * (p - 1) ≤ p ^ e * p - 1 := Nat.le_pred_of_lt ih
    have h2 : powerSum p e * p * (p - 1) = powerSum p e * (p - 1) * p := by ring
    have hlt : powerSum p e * p * (p - 1) + (p - 1) ≤ (p ^ e * p - 1) * p + (p - 1) := by
      rw [h2]; exact Nat.add_le_add_right (Nat.mul_le_mul_right p h1) _
    have hppos : 1 ≤ p ^ e * p := Nat.mul_pos (pow_pos (by omega) e) (by omega)
    have hsub : (p ^ e * p - 1) * p + (p - 1) = p ^ e * p * p - 1 := by
      rw [Nat.sub_mul, Nat.one_mul]
      have : p ≤ p ^ e * p * p := by simpa using Nat.mul_le_mul_right p hppos
      omega
    have hlt' : powerSum p e * p * (p - 1) + (p - 1) ≤ p ^ e * p * p - 1 := hlt.trans hsub.le
    have hppos2 : 1 ≤ p ^ e * p * p := Nat.mul_pos hppos (by omega)
    exact lt_of_le_of_lt hlt' (Nat.sub_lt hppos2 (by decide))

def prodList : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: ys => p ^ e * prodList ys

def sigmaList : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: ys => powerSum p e * sigmaList ys

def TailFits : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | nxt, (p, e) :: ys =>
      nxt ≤ p ∧ p.Prime ∧ Odd p ∧ 0 < e ∧ TailFits (p + 2) ys

private theorem tailFits_weaken {a b : ℕ} {ys : List (ℕ × ℕ)} (hab : a ≤ b)
    (h : TailFits b ys) : TailFits a ys := by
  cases ys with
  | nil => trivial
  | cons y ys => exact ⟨hab.trans h.1, h.2⟩

private theorem tailFits_not_dvd_prodList {a p : ℕ} {ys : List (ℕ × ℕ)}
    (hp : p.Prime) (hpa : p < a) (ht : TailFits a ys) : ¬ p ∣ prodList ys := by
  induction ys generalizing a with
  | nil => simpa [prodList] using hp.not_dvd_one
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨haq, hq, _, _, ht'⟩ := ht
    intro hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h1)
      omega
    · exact ih (by omega) ht' h2

private theorem tailFits_coprime_of_lt {u a : ℕ} {ys : List (ℕ × ℕ)}
    (hu : ∀ q, q.Prime → q ∣ u → q < a) (ht : TailFits a ys) :
    Nat.Coprime u (prodList ys) := by
  refine Nat.coprime_of_dvd fun q hq hqu hqy => ?_
  exact tailFits_not_dvd_prodList hq (hu q hq hqu) ht hqy

private theorem prodList_pos {a : ℕ} {ys : List (ℕ × ℕ)} (ht : TailFits a ys) :
    0 < prodList ys := by
  induction ys generalizing a with
  | nil => simp [prodList]
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨_, hq, _, _, ht'⟩ := ht
    exact Nat.mul_pos (pow_pos hq.pos e) (ih ht')

private theorem sum_divisors_prodList {a : ℕ} {ys : List (ℕ × ℕ)} (ht : TailFits a ys) :
    (∑ d ∈ (prodList ys).divisors, d) = sigmaList ys := by
  induction ys generalizing a with
  | nil => simp [prodList, sigmaList]
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨_, hq, _, _, ht'⟩ := ht
    have hcop : Nat.Coprime (q ^ e) (prodList ys) := by
      apply Nat.Coprime.pow_left
      exact hq.coprime_iff_not_dvd.mpr (tailFits_not_dvd_prodList hq (by omega) ht')
    rw [prodList, sigmaList, hcop.sum_divisors_mul, powerSum_eq_sigma_primePow hq, ih ht']

/- ## Part A: Root Palette Reduction (n weird in 47528b7e -> sigma(n) = 2n + 2 or 2n + 14) -/

def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

private theorem cover_mono {D E : Finset ℕ} {a b : ℕ} (hsub : D ⊆ E)
    (hc : Covered D a b) : Covered E a b := fun x h1 h2 =>
  let ⟨t, ht, hs⟩ := hc x h1 h2
  ⟨t, ht.trans hsub, hs⟩

private theorem subsetSumIntervalInsert {D : Finset ℕ} {w a b : ℕ}
    (hnot : w ∉ D) (hc : Covered D a b) (hstep : a + w ≤ b + 1) :
    Covered (insert w D) a (b + w) := by
  intro x hlo hhi
  by_cases hx : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hc x hlo hx
    exact ⟨t, ht.trans (subset_insert w D), hs⟩
  · have hlo' : a ≤ x - w := by omega
    have hhi' : x - w ≤ b := by omega
    obtain ⟨t, ht, hs⟩ := hc (x - w) hlo' hhi'
    have hwt : w ∉ t := fun h => hnot (ht h)
    refine ⟨insert w t, insert_subset_insert w ht, ?_⟩
    rw [sum_insert hwt, hs]
    omega

def bitsStep (bits value : ℕ) : ℕ := bits ||| (bits <<< value)

def subsetBits : List ℕ → ℕ
  | [] => 1
  | w :: ws => bitsStep (subsetBits ws) w

private theorem testBit_subsetBits {ds : List ℕ} (hnodup : ds.Nodup) {x : ℕ}
    (h : (subsetBits ds).testBit x = true) :
    ∃ t ⊆ ds.toFinset, ∑ d ∈ t, d = x := by
  induction ds generalizing x with
  | nil =>
    have hx : x = 0 := by
      cases x with
      | zero => rfl
      | succ x =>
        change (1 : ℕ).testBit (x + 1) = true at h
        simp [Nat.testBit_succ] at h
    exact ⟨∅, by simp, by simp [hx]⟩
  | cons w ws ih =>
    obtain ⟨hnmem, hnd⟩ := List.nodup_cons.mp hnodup
    simp only [subsetBits, bitsStep, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hl | ⟨hlo, hr⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hl
      exact ⟨t, ht.trans (by simp), hs⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hr
      have hnot : w ∉ t := fun hmem => hnmem (List.mem_toFinset.mp (ht hmem))
      refine ⟨insert w t, by simpa using Finset.insert_subset_insert w ht, ?_⟩
      rw [sum_insert hnot, hs]
      omega

def bitIntervalOk (ds : List ℕ) (a b : ℕ) : Bool :=
  let mask := 2 ^ (b + 1 - a) - 1
  decide (((subsetBits ds >>> a) &&& mask) = mask)

private theorem cover_of_bitIntervalOk {ds : List ℕ} {a b : ℕ}
    (hnodup : ds.Nodup) (h : bitIntervalOk ds a b = true) :
    Covered ds.toFinset a b := by
  intro x hlo hhi
  simp only [bitIntervalOk, decide_eq_true_eq] at h
  have hb := congrArg (fun k : ℕ => k.testBit (x - a)) h
  have hj : x - a < b + 1 - a := by omega
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    decide_eq_true hj, Bool.and_true] at hb
  rw [show a + (x - a) = x by omega] at hb
  exact testBit_subsetBits hnodup hb

def growIntervalOk (a : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, w :: ws => decide (a + w ≤ b + 1) && growIntervalOk a (b + w) ws

private theorem cover_of_growIntervalOk {ds ws : List ℕ} {a b : ℕ}
    (hnodup : (ds ++ ws).Nodup) (hcover : Covered ds.toFinset a b)
    (h : growIntervalOk a b ws = true) :
    Covered (ds ++ ws).toFinset a (b + ws.sum) := by
  induction ws generalizing ds b with
  | nil => simpa using hcover
  | cons w ws ih =>
    simp only [growIntervalOk, Bool.and_eq_true, decide_eq_true_eq] at h
    have heq : ds ++ w :: ws = (ds ++ [w]) ++ ws := by simp [List.append_assoc]
    rw [heq] at hnodup ⊢
    rw [List.sum_cons, ← Nat.add_assoc]
    apply ih hnodup _ h.2
    have hnot : w ∉ ds.toFinset := by
      intro hw
      have hnd : (ds ++ [w]).Nodup := (List.nodup_append.mp hnodup).1
      exact (List.nodup_append.mp hnd).2.2 _ (List.mem_toFinset.mp hw) _ (by simp) rfl
    have heq' : (ds ++ [w]).toFinset = insert w ds.toFinset := by
      ext d; simp [or_comm]
    rw [heq']
    exact subsetSumIntervalInsert hnot hcover h.1

def PrefixGapBound : ℕ → List ℕ → Prop
  | _, [] => True
  | G, d :: ds => d ≤ G ∧ PrefixGapBound (G + d) ds

private theorem PrefixGapBound.scale {G : ℕ} {ds : List ℕ} (h : PrefixGapBound G ds) (v : ℕ) :
    PrefixGapBound (v * G) (ds.map (v * ·)) := by
  induction ds generalizing G with
  | nil => trivial
  | cons d ds ih =>
    obtain ⟨hd, hs⟩ := h
    exact ⟨Nat.mul_le_mul_left v hd, by simpa only [Nat.mul_add] using ih hs⟩

private theorem PrefixGapBound.mono {G1 G2 : ℕ} {l : List ℕ} (hle : G1 ≤ G2)
    (hl : PrefixGapBound G1 l) : PrefixGapBound G2 l := by
  induction l generalizing G1 G2 with
  | nil => trivial
  | cons a l ih => exact ⟨hl.1.trans hle, ih (by omega) hl.2⟩

private theorem PrefixGapBound.append {G : ℕ} {l1 l2 : List ℕ}
    (h1 : PrefixGapBound G l1) (h2 : PrefixGapBound (G + l1.sum) l2) :
    PrefixGapBound G (l1 ++ l2) := by
  induction l1 generalizing G with
  | nil => simpa using h2
  | cons a l1 ih => exact ⟨h1.1, ih h1.2 (by simpa [List.sum_cons, Nat.add_assoc] using h2)⟩

private theorem growIntervalOk_of_prefixGapBound {C T G : ℕ} {ws : List ℕ}
    (hgap : PrefixGapBound G ws) (hwidth : G + 2 * C ≤ T + 1) :
    growIntervalOk C (T - C) ws = true := by
  induction ws generalizing T G with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨hw, htail⟩ := hgap
    simp only [growIntervalOk, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    rw [show T - C + w = T + w - C by omega]
    exact ih htail (by omega)

private theorem sum_toFinset_of_nodup {l : List ℕ} (h : l.Nodup) :
    ∑ x ∈ l.toFinset, x = l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hnd⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons, sum_insert (by simpa using ha), ih hnd, List.sum_cons]

private theorem cover_of_fresh_prefixGapBound {D : Finset ℕ} {ws : List ℕ} {C T G : ℕ}
    (hcover : Covered D C (T - C)) (hnd : ws.Nodup) (hfresh : Disjoint D ws.toFinset)
    (hgap : PrefixGapBound G ws) (hwidth : G + 2 * C ≤ T + 1) :
    Covered (D ∪ ws.toFinset) C (T + ws.sum - C) := by
  have hnodup : (D.toList ++ ws).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨Finset.nodup_toList _, hnd, ?_⟩
    intro d hd d' hd' h
    subst d'
    exact (Finset.disjoint_left.mp hfresh) (Finset.mem_toList.mp hd) (List.mem_toFinset.mpr hd')
  have hg := cover_of_growIntervalOk hnodup (by simpa using hcover)
    (growIntervalOk_of_prefixGapBound hgap hwidth)
  simpa only [List.toFinset_append, Finset.toList_toFinset, show T - C + ws.sum = T + ws.sum - C by omega]
    using hg

private theorem sumDivisors_coprime_prime_power {u p : ℕ} (hp : p.Prime) (hpu : ¬ p ∣ u)
    (b : ℕ) : (∑ d ∈ (u * p ^ b).divisors, d) =
      (∑ d ∈ u.divisors, d) * ∑ j ∈ range (b + 1), p ^ j := by
  rw [((hp.coprime_iff_not_dvd.mpr hpu).symm.pow_right b).sum_divisors_mul,
    Nat.sum_divisors_prime_pow hp]

private theorem sumProperDivisors_raise {u p a : ℕ} (hp : p.Prime) (hpu : ¬ p ∣ u) :
    (∑ d ∈ (u * p ^ (a + 1)).properDivisors, d) =
      (∑ d ∈ (u * p ^ a).properDivisors, d) + p ^ (a + 1) * (∑ d ∈ u.properDivisors, d) + u * p ^ a := by
  let hsum := sumDivisors_coprime_prime_power hp hpu
  have h : (∑ d ∈ (u * p ^ (a + 1)).divisors, d) =
      (∑ d ∈ (u * p ^ a).divisors, d) + (∑ d ∈ u.divisors, d) * p ^ (a + 1) := by
    rw [hsum, hsum, sum_range_succ, Nat.mul_add]
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ a),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ (a + 1)), Nat.add_mul,
    mul_comm (∑ d ∈ u.properDivisors, d)] at h
  omega

private theorem mul_sumProperDivisors_le_raise {u p a : ℕ} (hp : p.Prime) (hpu : ¬ p ∣ u) :
    p * (∑ d ∈ (u * p ^ a).properDivisors, d) ≤ (∑ d ∈ (u * p ^ (a + 1)).properDivisors, d) := by
  have h : (∑ d ∈ (u * p ^ (a + 1)).divisors, d) =
      p * (∑ d ∈ (u * p ^ a).divisors, d) + ∑ d ∈ u.divisors, d := by
    rw [sumDivisors_coprime_prime_power hp hpu (a + 1), sumDivisors_coprime_prime_power hp hpu a,
      geom_sum_succ, Nat.mul_add, Nat.mul_one, mul_left_comm]
  have hm : u * p ^ (a + 1) = p * (u * p ^ a) := by rw [pow_succ]; ac_rfl
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ (a + 1)),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ a), Nat.mul_add] at h
  conv at h => lhs; arg 2; rw [hm]
  omega

private theorem raise_step_full {u p a C G : ℕ} {ds dm : List ℕ}
    (hu : 0 < u) (hp : p.Prime) (hpu : ¬ p ∣ u) (hC : 0 < C)
    (hnd : ds.Nodup) (hds : ds.toFinset = u.properDivisors) (hgap : PrefixGapBound G ds)
    (hndm : dm.Nodup) (hdm : dm.toFinset = (u * p ^ a).properDivisors) (hgapm : PrefixGapBound G dm) :
    let m := u * p ^ a
    let n := u * p ^ (a + 1)
    let v := p ^ (a + 1)
    let T := ∑ d ∈ m.properDivisors, d
    let U := ∑ d ∈ u.properDivisors, d
    Covered m.properDivisors C (T - C) →
    v * G + 2 * C ≤ T + 1 →
    m + 2 * C ≤ T + v * U + 1 →
    Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C) ∧
      ∃ dn : List ℕ, dn.Nodup ∧ dn.toFinset = n.properDivisors ∧ PrefixGapBound G dn := by
  intro m n v T U hcover hscaled hlast
  let ws := ds.map (v * ·)
  have hv : 0 < v := pow_pos hp.pos _
  have hm : 0 < m := Nat.mul_pos hu (pow_pos hp.pos _)
  have hn : n = m * p := by simp only [n, m, pow_succ, mul_assoc]
  have hvnot : ¬ v ∣ m := by
    intro hvm
    apply hpu
    apply (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos a)).mp
    simpa only [v, m, pow_succ, mul_comm p, mul_comm u] using hvm
  have hval {d : ℕ} (hd : d ∈ ws.toFinset) : ∃ e ∈ u.properDivisors, d = v * e := by
    obtain ⟨e, he, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
    exact ⟨e, hds ▸ List.mem_toFinset.mpr he, heq.symm⟩
  have hfresh : Disjoint m.properDivisors ws.toFinset := by
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    obtain ⟨e, _, rfl⟩ := hval hd'
    exact hvnot ((dvd_mul_right v e).trans (Nat.mem_properDivisors.mp hd).1)
  have hws : ws.Nodup := hnd.map (mul_right_injective₀ hv.ne')
  have hsum : ws.sum = v * U := by
    unfold U
    rw [← hds, sum_toFinset_of_nodup hnd]
    simpa only [List.map_id, ws, id_eq] using List.sum_map_mul_left ds id v
  have hnot : m ∉ m.properDivisors ∪ ws.toFinset := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact Nat.self_notMem_properDivisors h
    · obtain ⟨e, _, he⟩ := hval h
      exact hvnot ⟨e, he⟩
  have hset_eq : insert m (m.properDivisors ∪ ws.toFinset) = n.properDivisors := by
    have hmlt : m < n := by
      rw [hn]; simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hp.one_lt hm
    have hmdvd : m ∣ n := hn ▸ dvd_mul_right m p
    ext d
    simp only [mem_insert, mem_union, Nat.mem_properDivisors]
    constructor
    · rintro (rfl | ⟨hdvd, hlt⟩ | hmem)
      · exact ⟨hmdvd, hmlt⟩
      · exact ⟨hdvd.trans hmdvd, hlt.trans hmlt⟩
      · obtain ⟨e, he, rfl⟩ := hval hmem
        obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp he
        change v * e ∣ u * v ∧ v * e < u * v
        rw [mul_comm u v]
        exact ⟨mul_dvd_mul_left v hdvd, Nat.mul_lt_mul_of_pos_left hlt hv⟩
    · rintro ⟨hdvd, hlt⟩
      by_cases hvd : v ∣ d
      · obtain ⟨e, rfl⟩ := hvd
        have heu : e ∣ u := (Nat.mul_dvd_mul_iff_left hv).mp (by simpa [n, v, mul_comm] using hdvd)
        have helt : e < u := by
          have : v * e < v * u := by simpa [n, v, mul_comm] using hlt
          exact Nat.lt_of_mul_lt_mul_left this
        right; right
        rw [List.mem_toFinset]
        exact List.mem_map.mpr ⟨e, List.mem_toFinset.mp (hds.symm ▸ Nat.mem_properDivisors.mpr ⟨heu, helt⟩), rfl⟩
      · have hdm' : d ∣ m := by
          have hcop : Nat.Coprime u (p ^ (a + 1)) := (hp.coprime_iff_not_dvd.mpr hpu).symm.pow_right _
          have hfac : d = Nat.gcd d u * Nat.gcd d (p ^ (a + 1)) := by
            have := hcop.gcd_mul d
            rw [Nat.gcd_eq_left hdvd] at this
            exact this
          have h1 : Nat.gcd d u ∣ u := Nat.gcd_dvd_right d u
          have h2 : Nat.gcd d (p ^ (a + 1)) ∣ p ^ a := by
            obtain ⟨j, hj, heq⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right d (p ^ (a + 1)))
            rw [heq]
            have hltj : j ≤ a := by
              by_contra! hgt
              have hjeq : j = a + 1 := by omega
              subst hjeq
              exact hvd (show v ∣ d by change p ^ (a + 1) ∣ d; rw [← heq]; exact Nat.gcd_dvd_left _ _)
            exact Nat.pow_dvd_pow p hltj
          rw [hfac]
          exact mul_dvd_mul h1 h2
        by_cases hdeq : d = m
        · left; exact hdeq
        · right; left; exact ⟨hdm', lt_of_le_of_ne (Nat.le_of_dvd hm hdm') hdeq⟩
  constructor
  · have hc := cover_of_fresh_prefixGapBound hcover hws hfresh (hgap.scale v) hscaled
    rw [hsum] at hc
    have hmore := subsetSumIntervalInsert hnot hc (by omega : C + m ≤ T + v * U - C + 1)
    have htotal : (∑ d ∈ n.properDivisors, d) = T + v * U + m := sumProperDivisors_raise (a := a) hp hpu
    rw [htotal, show T + v * U + m - C = T + v * U - C + m by omega, ← hset_eq]
    exact hmore
  · refine ⟨dm ++ ws ++ [m], ?_, ?_, ?_⟩
    · have hnd1 : (dm ++ ws).Nodup := by
        apply List.nodup_append.mpr
        refine ⟨hndm, hws, ?_⟩
        intro x hx y hy h; subst h
        exact Finset.disjoint_left.mp hfresh (hdm ▸ List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy)
      apply List.nodup_append.mpr
      refine ⟨hnd1, List.nodup_singleton m, ?_⟩
      intro x hx y hy h
      simp only [List.mem_singleton] at hy; subst hy; subst h
      rcases List.mem_append.mp hx with hx | hx
      · exact Nat.self_notMem_properDivisors (hdm ▸ List.mem_toFinset.mpr hx)
      · exact hnot (Finset.mem_union_right _ (List.mem_toFinset.mpr hx))
    · rw [← hset_eq]
      ext d
      simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, mem_union,
        mem_insert, notMem_empty, or_false, hdm]
      change (d ∈ m.properDivisors ∨ d ∈ ws.toFinset) ∨ d = m ↔ d = m ∨ d ∈ m.properDivisors ∨ d ∈ ws.toFinset
      tauto
    · have hdm_sum : dm.sum = T := by unfold T m; rw [← hdm, sum_toFinset_of_nodup hndm]
      have hws_gap : PrefixGapBound (G + dm.sum) ws := (hgap.scale v).mono (by rw [hdm_sum]; omega)
      have h12 : PrefixGapBound G (dm ++ ws) := hgapm.append hws_gap
      apply h12.append
      have hsum12 : (dm ++ ws).sum = T + v * U := by rw [List.sum_append, hdm_sum, hsum]
      refine ⟨by rw [hsum12]; omega, trivial⟩

private theorem cover_mul_primePow_full {u p e C G : ℕ} {ds : List ℕ}
    (hu : 0 < u) (hp : p.Prime) (hpu : ¬ p ∣ u) (he : 0 < e) (hC : 0 < C)
    (hnd : ds.Nodup) (hds : ds.toFinset = u.properDivisors) (hgap : PrefixGapBound G ds)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C))
    (h1 : p * G + 2 * C ≤ (∑ d ∈ u.properDivisors, d) + 1)
    (h2 : u + 2 * C ≤ (p + 1) * (∑ d ∈ u.properDivisors, d) + 1) :
    Covered (u * p ^ e).properDivisors C ((∑ d ∈ (u * p ^ e).properDivisors, d) - C) ∧
      ∃ dn : List ℕ, dn.Nodup ∧ dn.toFinset = (u * p ^ e).properDivisors ∧ PrefixGapBound G dn := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  induction k with
  | zero =>
    simpa [pow_zero, pow_one, mul_one, add_mul, one_mul, add_comm] using
      raise_step_full (a := 0) hu hp hpu hC hnd hds hgap hnd (by simpa using hds) hgap
        (by simpa using hcover) (by simpa using h1) (by simpa [add_mul, add_comm] using h2)
  | succ k ih =>
    obtain ⟨hprev, dm, hndm, hdm, hgapm⟩ := ih (Nat.succ_pos k)
    have hmul : ∀ j, p ^ j * (∑ d ∈ u.properDivisors, d) ≤ ∑ d ∈ (u * p ^ j).properDivisors, d := by
      intro j
      induction j with
      | zero => simp
      | succ j ihj =>
        calc p ^ (j + 1) * (∑ d ∈ u.properDivisors, d)
            = p * (p ^ j * ∑ d ∈ u.properDivisors, d) := by rw [pow_succ']; ring
          _ ≤ p * (∑ d ∈ (u * p ^ j).properDivisors, d) := Nat.mul_le_mul_left p ihj
          _ ≤ ∑ d ∈ (u * p ^ (j + 1)).properDivisors, d := mul_sumProperDivisors_le_raise hp hpu
    have hTk := hmul (k + 1)
    have hpk1 : 1 ≤ p ^ (k + 1) := one_le_pow₀ hp.pos
    have h2C : 2 * C ≤ p ^ (k + 1) * (2 * C) := Nat.le_mul_of_pos_left _ (pow_pos hp.pos _)
    have hs1 : p ^ (k + 2) * G + 2 * C ≤ (∑ d ∈ (u * p ^ (k + 1)).properDivisors, d) + 1 := by
      have hm1 := Nat.mul_le_mul_left (p ^ (k + 1)) h1
      have hpow : p ^ (k + 2) * G = p ^ (k + 1) * (p * G) := by rw [pow_succ]; ring
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at hm1
      rw [hpow]
      have hsub1 : p ^ (k + 1) + 2 * C ≤ p ^ (k + 1) * (2 * C) + 1 := by nlinarith
      omega
    have hs2 : u * p ^ (k + 1) + 2 * C ≤
        (∑ d ∈ (u * p ^ (k + 1)).properDivisors, d) + p ^ (k + 2) * (∑ d ∈ u.properDivisors, d) + 1 := by
      have hm2 := Nat.mul_le_mul_left (p ^ (k + 1)) h2
      have hpow : p ^ (k + 2) = p ^ (k + 1) * p := by rw [pow_succ]
      have hsub1 : p ^ (k + 1) + 2 * C ≤ p ^ (k + 1) * (2 * C) + 1 := by nlinarith
      rw [hpow]; nlinarith
    exact raise_step_full (a := k + 1) hu hp hpu hC hnd hds hgap hndm hdm hgapm hprev hs1 hs2

private theorem suffixPower_le_prodList {a : ℕ} {ys : List (ℕ × ℕ)}
    (ht : TailFits a ys) : a ^ ys.length ≤ prodList ys := by
  induction ys generalizing a with
  | nil => simp [prodList]
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨haq, hq, _, he, ht'⟩ := ht
    rw [List.length_cons, pow_succ', prodList]
    exact Nat.mul_le_mul (haq.trans (by simpa using Nat.pow_le_pow_right hq.pos he))
      (ih (tailFits_weaken (by omega) ht'))

private def oddFloors : ℕ → ℕ → List ℕ
  | _, 0 => []
  | a, k + 1 => a :: oddFloors (a + 2) k

private theorem oddFloors_length (a n : ℕ) : (oddFloors a n).length = n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ihn => simp [oddFloors, ihn]

private def sizeLiftOk (B C G : ℕ) : ℕ → ℕ → List ℕ → List ℕ → Bool
  | _, _, [], [] => true
  | base, total, lo :: floors, hi :: ceilings =>
      decide (B ≤ base * (hi + 1) ^ (floors.length + 1) ∧ hi * G + 2 * C ≤ total + 1) &&
        sizeLiftOk B C G (base * lo) (total * lo) floors ceilings
  | _, _, _, _ => false

private theorem cover_tail_lift {B C G base total a : ℕ} {u : ℕ} {ds : List ℕ}
    {ys : List (ℕ × ℕ)} {ceilings : List ℕ}
    (hu : 0 < u) (hC : 0 < C) (ha : 3 ≤ a)
    (hcop : ∀ q, q.Prime → q ∣ u → q < a)
    (ht : TailFits a ys) (hB : u * prodList ys < B)
    (hnd : ds.Nodup) (hds : ds.toFinset = u.properDivisors) (hgap : PrefixGapBound G ds)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C))
    (hb : base ≤ u) (hs : total ≤ ∑ d ∈ u.properDivisors, d)
    (hCT : 2 * C ≤ ∑ d ∈ u.properDivisors, d) (hratio : u ≤ 2 * ∑ d ∈ u.properDivisors, d)
    (hok : sizeLiftOk B C G base total (oddFloors a ys.length) ceilings = true) :
    Covered (u * prodList ys).properDivisors C ((∑ d ∈ (u * prodList ys).properDivisors, d) - C) := by
  induction ys generalizing u ds a base total ceilings with
  | nil => simpa [prodList] using hcover
  | cons y ys ih =>
    obtain ⟨p, e⟩ := y
    obtain ⟨hap, hp, hpodd, he, ht'⟩ := ht
    cases ceilings with
    | nil => simp [oddFloors, sizeLiftOk] at hok
    | cons hi ceilings =>
      simp only [List.length_cons, oddFloors, sizeLiftOk, Bool.and_eq_true, decide_eq_true_eq,
        oddFloors_length] at hok
      obtain ⟨⟨hBhi, hGhi⟩, hok'⟩ := hok
      have hhi : p ≤ hi := by
        by_contra! hgt
        have hpow := Nat.pow_le_pow_left (show hi + 1 ≤ p by omega) (ys.length + 1)
        have htailp : p ^ (ys.length + 1) ≤ prodList ((p, e) :: ys) :=
          suffixPower_le_prodList (a := p) (ys := (p, e) :: ys) ⟨le_rfl, hp, hpodd, he, ht'⟩
        have hh := Nat.mul_le_mul hb (hpow.trans htailp)
        exact hB.not_ge (hBhi.trans hh)
      have hpu : ¬ p ∣ u := fun h => by have := hcop p hp h; omega
      have h1 : p * G + 2 * C ≤ (∑ d ∈ u.properDivisors, d) + 1 := by
        have := Nat.mul_le_mul_right G hhi; omega
      have h2 : u + 2 * C ≤ (p + 1) * (∑ d ∈ u.properDivisors, d) + 1 := by
        have h4 : 4 * (∑ d ∈ u.properDivisors, d) ≤ (p + 1) * (∑ d ∈ u.properDivisors, d) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      obtain ⟨hcov', dn, hndn, hdn, hgapn⟩ :=
        cover_mul_primePow_full hu hp hpu he hC hnd hds hgap hcover h1 h2
      have hpe_ge_a : a ≤ p ^ e := hap.trans (by simpa using Nat.pow_le_pow_right hp.pos he)
      have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
      have hT_ge : (∑ d ∈ u.properDivisors, d) * p ^ e ≤ ∑ d ∈ (u * p ^ e).properDivisors, d := by
        have hsum : (∑ d ∈ (u * p ^ e).divisors, d) =
            (∑ d ∈ u.divisors, d) * ∑ j ∈ range (e + 1), p ^ j := sumDivisors_coprime_prime_power hp hpu e
        have hge : p ^ e ≤ ∑ j ∈ range (e + 1), p ^ j :=
          single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self e))
        rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ e),
          Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u)] at hsum
        have hmul : (∑ d ∈ u.properDivisors, d + u) * p ^ e ≤
            (∑ d ∈ u.properDivisors, d + u) * ∑ j ∈ range (e + 1), p ^ j :=
          Nat.mul_le_mul_left _ hge
        rw [← hsum, Nat.add_mul] at hmul
        omega
      have hratio' : u * p ^ e ≤ 2 * ∑ d ∈ (u * p ^ e).properDivisors, d := by
        calc u * p ^ e ≤ (2 * ∑ d ∈ u.properDivisors, d) * p ^ e := Nat.mul_le_mul_right _ hratio
          _ = 2 * ((∑ d ∈ u.properDivisors, d) * p ^ e) := by ring
          _ ≤ 2 * ∑ d ∈ (u * p ^ e).properDivisors, d := Nat.mul_le_mul_left 2 hT_ge
      have hCT' : 2 * C ≤ ∑ d ∈ (u * p ^ e).properDivisors, d := by
        calc 2 * C ≤ ∑ d ∈ u.properDivisors, d := hCT
          _ ≤ (∑ d ∈ u.properDivisors, d) * p ^ e := Nat.le_mul_of_pos_right _ hpe_pos
          _ ≤ _ := hT_ge
      have hcop' : ∀ q, q.Prime → q ∣ u * p ^ e → q < p + 2 := by
        intro q hq hqd
        rcases hq.dvd_mul.mp hqd with hqu | hqp
        · have := hcop q hq hqu; omega
        · have hqp' : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqp)
          omega
      have hok_shift : sizeLiftOk B C G (base * a) (total * a) (oddFloors (p + 2) ys.length) ceilings = true := by
        -- Notice oddFloors (p+2) only increases the floors relative to oddFloors (a+2),
        -- wait: sizeLiftOk is monotone in floors (larger floors only increase base and total)!
        -- Let's prove sizeLiftOk monotonicity cleanly!
        have hmono : ∀ {b1 b2 t1 t2 : ℕ} {fl1 fl2 cs : List ℕ},
            b1 ≤ b2 → t1 ≤ t2 → List.Forall₂ (· ≤ ·) fl1 fl2 →
            sizeLiftOk B C G b1 t1 fl1 cs = true → sizeLiftOk B C G b2 t2 fl2 cs = true := by
          intro b1 b2 t1 t2 fl1 fl2 cs hb' ht' hfl hok1
          induction hfl generalizing b1 b2 t1 t2 cs with
          | nil => cases cs <;> simpa [sizeLiftOk] using hok1
          | @cons x y xs ys hxy htail ihf =>
            cases cs with
            | nil => simp [sizeLiftOk] at hok1
            | cons c cs =>
              simp only [sizeLiftOk, Bool.and_eq_true, decide_eq_true_eq] at hok1 ⊢
              rw [← htail.length_eq]
              refine ⟨⟨hok1.1.1.trans (Nat.mul_le_mul_right _ hb'), hok1.1.2.trans (Nat.add_le_add_right ht' 1)⟩, ?_⟩
              exact ihf (Nat.mul_le_mul hb' hxy) (Nat.mul_le_mul ht' hxy) hok1.2
        have hfl_le : ∀ n k1 k2, k1 ≤ k2 → List.Forall₂ (· ≤ ·) (oddFloors k1 n) (oddFloors k2 n) := by
          intro n; induction n with
          | zero => intro _ _ _; exact .nil
          | succ n ihn => intro k1 k2 hk; exact .cons hk (ihn (k1 + 2) (k2 + 2) (by omega))
        exact hmono le_rfl le_rfl (hfl_le ys.length (a + 2) (p + 2) (by omega)) hok'
      have hprod_assoc : u * prodList ((p, e) :: ys) = (u * p ^ e) * prodList ys := by
        simp [prodList, mul_assoc]
      rw [hprod_assoc] at hB ⊢
      exact ih (Nat.mul_pos hu hpe_pos) (by omega) hcop' ht' hB hndn hdn hgapn hcov'
        (Nat.mul_le_mul hb hpe_ge_a) ((Nat.mul_le_mul hs hpe_ge_a).trans hT_ge) hCT' hratio' hok_shift

private def seed13125 : List ℕ := [1, 3, 5, 7, 15, 21, 25]
private def rest13125 : List ℕ := [35, 75, 105, 125, 175, 375, 525, 625, 875, 1875, 2625, 4375]
private def divs13125 : List ℕ := seed13125 ++ rest13125

private theorem divs13125_nodup : divs13125.Nodup := by decide

private theorem sum_divisors_prime_eq {p : ℕ} (hp : p.Prime) :
    ∑ d ∈ p.divisors, d = p + 1 := by
  have h : ∑ d ∈ (p ^ 1).divisors, d = ∑ i ∈ range (1 + 1), p ^ i := Nat.sum_divisors_prime_pow hp
  simp only [pow_one, Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, zero_add] at h
  omega

private theorem sum_divisors_13125 : ∑ d ∈ (13125 : ℕ).divisors, d = 24992 := by
  have h1 : (13125 : ℕ) = (3 * 5 ^ 4) * 7 := by decide
  have hc1 : Nat.Coprime (3 * 5 ^ 4) 7 := by decide
  have hc2 : Nat.Coprime 3 (5 ^ 4) := by decide
  have h3 : ∑ d ∈ (3 : ℕ).divisors, d = 4 := sum_divisors_prime_eq (by decide)
  have h7 : ∑ d ∈ (7 : ℕ).divisors, d = 8 := sum_divisors_prime_eq (by decide)
  have h5 : ∑ d ∈ (5 ^ 4 : ℕ).divisors, d = 781 := by
    rw [Nat.sum_divisors_prime_pow (by decide)]; decide
  rw [h1, hc1.sum_divisors_mul, hc2.sum_divisors_mul, h3, h5, h7]

private theorem sum_properDivisors_13125 : ∑ d ∈ (13125 : ℕ).properDivisors, d = 11867 := by
  have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := 13125)
  rw [sum_divisors_13125] at h
  omega

private theorem divs13125_toFinset : divs13125.toFinset = (13125 : ℕ).properDivisors := by
  have hsub : divs13125.toFinset ⊆ (13125 : ℕ).properDivisors := by
    intro d hd
    have hmem : ∀ x ∈ divs13125, 13125 % x = 0 ∧ x < 13125 := by decide +kernel
    have hx := hmem d (List.mem_toFinset.mp hd)
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hx.1, hx.2⟩
  have hsum_l : ∑ d ∈ divs13125.toFinset, d = 11867 := by
    rw [sum_toFinset_of_nodup divs13125_nodup]; decide
  have hsd := Finset.sum_sdiff (f := fun v : ℕ => v) hsub
  rw [hsum_l, sum_properDivisors_13125] at hsd
  have hzero : ∑ d ∈ (13125 : ℕ).properDivisors \ divs13125.toFinset, d = 0 := by
    have hadd : (∑ d ∈ (13125 : ℕ).properDivisors \ divs13125.toFinset, d) + 11867 = 0 + 11867 := by
      simpa using hsd
    exact Nat.add_right_cancel hadd
  have hempty : (13125 : ℕ).properDivisors \ divs13125.toFinset = ∅ := by
    rw [Finset.sum_eq_zero_iff] at hzero
    ext x
    simp only [notMem_empty, iff_false]
    intro hx
    have hpos := Nat.pos_of_mem_properDivisors (sdiff_subset hx)
    have := hzero x hx
    omega
  exact subset_antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp hempty)

private theorem divs13125_gap : PrefixGapBound 2 divs13125 := by
  simp [divs13125, seed13125, rest13125, PrefixGapBound]

private theorem baseCover_13125 : Covered (13125 : ℕ).properDivisors 18 (11867 - 18) := by
  have h1 : Covered seed13125.toFinset 18 59 :=
    cover_of_bitIntervalOk (by decide) (by decide)
  have h2 : Covered (seed13125 ++ rest13125).toFinset 18 (59 + rest13125.sum) :=
    cover_of_growIntervalOk divs13125_nodup h1 (by decide)
  have hsum : 59 + rest13125.sum = 11867 - 18 := by decide
  rw [hsum] at h2
  change Covered divs13125.toFinset 18 (11867 - 18) at h2
  rwa [divs13125_toFinset] at h2

private theorem mod4_of_odd_and_four_dvd {n S : ℕ} (hn : Odd n) (h4 : 4 ∣ S) (hlt : 2 * n < S) :
    (S - 2 * n) % 4 = 2 := by
  obtain ⟨u, rfl⟩ := hn
  obtain ⟨v, rfl⟩ := h4
  omega

private theorem excess_eq_2_or_14 {ys : List (ℕ × ℕ)}
    (ht : TailFits 21 ys) (hlen : ys.length = 7)
    (hB : 13125 * prodList ys < 10 ^ 21)
    (ha : (13125 * prodList ys).Abundant) (hno : ¬ (13125 * prodList ys).Pseudoperfect) :
    24992 * sigmaList ys = 2 * (13125 * prodList ys) + 2 ∨
      24992 * sigmaList ys = 2 * (13125 * prodList ys) + 14 := by
  let n := 13125 * prodList ys
  have hcop : ∀ q, q.Prime → q ∣ 13125 → q < 21 := by
    intro q hq hd
    have hfac : 13125 = 3 * 5 ^ 4 * 7 := by decide
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with h1 | h7
    · rcases hq.dvd_mul.mp h1 with h3 | h5
      · have := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h3; omega
      · have := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow h5); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h7; omega
  have hT0 : ∑ d ∈ (13125 : ℕ).properDivisors, d = 11867 := sum_properDivisors_13125
  have hcov : Covered n.properDivisors 18 ((∑ d ∈ n.properDivisors, d) - 18) := by
    apply cover_tail_lift (B := 10 ^ 21) (C := 18) (G := 2) (base := 13125) (total := 11867)
      (ceilings := [258, 392, 691, 1585, 6159, 89770, 260000000])
      (by decide) (by decide) (by decide) hcop ht hB divs13125_nodup divs13125_toFinset
      divs13125_gap (hT0.symm ▸ baseCover_13125) le_rfl (hT0.symm ▸ le_rfl)
      (by omega) (by omega)
    rw [hlen]; decide +kernel
  have hsig_n : ∑ d ∈ n.divisors, d = 24992 * sigmaList ys := by
    have hcp := tailFits_coprime_of_lt hcop ht
    rw [hcp.sum_divisors_mul, sum_divisors_prodList ht, sum_divisors_13125]
  have hn_pos : 0 < n := Nat.mul_pos (by decide) (prodList_pos ht)
  have hTn_eq : ∑ d ∈ n.properDivisors, d + n = 24992 * sigmaList ys := by
    rw [← Nat.sum_divisors_eq_sum_properDivisors_add_self, hsig_n]
  have hab_lt : 2 * n < 24992 * sigmaList ys := by
    have h1 : n < ∑ d ∈ n.properDivisors, d := ha
    omega
  let E := 24992 * sigmaList ys - 2 * n
  have hE_pos : 0 < E := by omega
  have hE_le : E ≤ (∑ d ∈ n.properDivisors, d) - 18 := by
    have hn18 : 18 ≤ n := by
      have hp1 : 1 ≤ prodList ys := prodList_pos ht
      calc 18 ≤ 13125 := by decide
        _ ≤ 13125 * prodList ys := Nat.le_mul_of_pos_right _ hp1
    omega
  have hnot_sub : ¬ ∃ t ⊆ n.properDivisors, ∑ d ∈ t, d = E := by
    rintro ⟨t, ht_sub, ht_sum⟩
    apply hno
    refine ⟨hn_pos, n.properDivisors \ t, sdiff_subset, ?_⟩
    have hsum_sdiff := Finset.sum_sdiff (f := fun v : ℕ => v) ht_sub
    omega
  have hE_lt18 : E < 18 := by
    by_contra! hge
    exact hnot_sub (hcov E hge hE_le)
  have hn_odd : Odd n := by
    have hodd_ys : ∀ {a : ℕ} {zs : List (ℕ × ℕ)}, TailFits a zs → Odd (prodList zs) := by
      intro a zs hzs
      induction zs generalizing a with
      | nil => simp [prodList]
      | cons z zs ihz =>
        obtain ⟨q, e⟩ := z
        exact hzs.2.2.1.pow.mul (ihz hzs.2.2.2.2)
    exact (by decide : Odd 13125).mul (hodd_ys ht)
  have hE_mod4 : E % 4 = 2 :=
    mod4_of_odd_and_four_dvd hn_odd (dvd_mul_of_dvd_left (by decide) _) hab_lt
  have hdiv_mem : ∀ d, d ∣ 13125 → d < 13125 → d ∈ n.properDivisors := by
    intro d hdvd hlt
    exact Nat.mem_properDivisors.mpr ⟨hdvd.trans (dvd_mul_right 13125 _),
      lt_of_lt_of_le hlt (Nat.le_mul_of_pos_right _ (prodList_pos ht))⟩
  have hE_ne6 : E ≠ 6 := by
    intro h6
    apply hnot_sub
    refine ⟨{1, 5}, ?_, by rw [h6]; decide⟩
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hdiv_mem 1 (by decide) (by decide)
    · exact hdiv_mem 5 (by decide) (by decide)
  have hE_ne10 : E ≠ 10 := by
    intro h10
    apply hnot_sub
    refine ⟨{3, 7}, ?_, by rw [h10]; decide⟩
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hdiv_mem 3 (by decide) (by decide)
    · exact hdiv_mem 7 (by decide) (by decide)
  have hE_eq : E = 2 ∨ E = 14 := by
    have hp1 : 0 < E := hE_pos
    have hp2 : E < 18 := hE_lt18
    have hp3 : E % 4 = 2 := hE_mod4
    have hp4 : E ≠ 6 := hE_ne6
    have hp5 : E ≠ 10 := hE_ne10
    clear hcov hsig_n hcop hT0 hnot_sub hdiv_mem hTn_eq hE_le hn_odd hB ha hno ht hlen
      hE_pos hE_lt18 hE_mod4 hE_ne6 hE_ne10 hab_lt hn_pos
    omega
  rcases hE_eq with h2 | h14
  · left
    have : 24992 * sigmaList ys - 2 * n = 2 := h2
    clear hcov hsig_n hcop hT0 hnot_sub hdiv_mem hTn_eq hE_le hn_odd hB ha hno ht hlen
      hE_pos hE_lt18 hE_mod4 hE_ne6 hE_ne10 hn_pos h2
    omega
  · right
    have : 24992 * sigmaList ys - 2 * n = 14 := h14
    clear hcov hsig_n hcop hT0 hnot_sub hdiv_mem hTn_eq hE_le hn_odd hB ha hno ht hlen
      hE_pos hE_lt18 hE_mod4 hE_ne6 hE_ne10 hn_pos h14
    omega

/- ## Part B: Certified Pure-Arithmetic Refutation of sigma(n) = 2n + 2 or 2n + 14 -/

def BOUND : ℕ := 10 ^ 21

def LSimple : ℕ → ℕ → ℕ
  | _, 0 => 1
  | nxt, rem + 1 => nxt * LSimple (nxt + 2) rem

def ratioNum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | nxt, rem + 1 => nxt * ratioNum (nxt + 2) rem

def ratioDen : ℕ → ℕ → ℕ
  | _, 0 => 1
  | nxt, rem + 1 => (nxt - 1) * ratioDen (nxt + 2) rem

private def smallPrimesComp : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23]
private def smallPrimesCoprime : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

def spOf (nxt : ℕ) : ℕ :=
  (smallPrimesCoprime.filter (· < nxt)).prod

def isCompSmall (c : ℕ) : Bool :=
  smallPrimesComp.any fun d => decide (d < c ∧ c % d = 0)

def canSkipOne (c m sig rem : ℕ) (allow14 : Bool) : Bool :=
  isCompSmall c || decide (sig % c = 0) ||
    ((decide (c % 3 = 2) || decide (c % 5 = 4) || (!allow14 && decide (c % 7 = 6))) &&
      decide (1 ≤ rem ∧ BOUND ≤ m * c * c * LSimple (c + 2) (rem - 1)))

def canSkipRangeAux : ℕ → ℕ → ℕ → ℕ → ℕ → Bool → Bool
  | 0, _, _, _, _, _ => false
  | fuel + 1, c, nxtTo, m, sig, allow14 =>
      if nxtTo ≤ c then true
      else canSkipOne c m sig fuel allow14 && false

-- Clean bounded loop for canSkipRange
def canSkipLoop : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → Bool
  | 0, c, nxtTo, _, _, _, _ => decide (nxtTo ≤ c)
  | fuel + 1, c, nxtTo, m, sig, rem, allow14 =>
      if nxtTo ≤ c then true
      else canSkipOne c m sig rem allow14 && canSkipLoop fuel (c + 2) nxtTo m sig rem allow14

def canSkipRange (nxt nxtTo m sig rem : ℕ) (allow14 : Bool) : Bool :=
  decide (nxt ≤ nxtTo ∧ nxt % 2 = 1 ∧ nxtTo % 2 = 1) &&
    canSkipLoop ((nxtTo - nxt) / 2 + 1) nxt nxtTo m sig rem allow14

def seAllowed (se : ℕ) (allow2 allow14 : Bool) : Bool × Bool :=
  if se % 3 = 0 || se % 5 = 0 then (false, false)
  else (allow2 && decide (se % 7 ≠ 0), allow14)

def checkApLoop : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | j + 1, tj, period, H, sp =>
      (decide (H < tj) || decide (1 < Nat.gcd tj sp)) &&
        checkApLoop j (tj + period) period H sp

def okOneCof (m S_eff L H g period sp E r kmax : ℕ) : Bool :=
  if E % g ≠ 0 then true
  else
    decide ((2 * m * r + E) % S_eff = 0) &&
    let t0 := L + (r % period + period - L % period) % period
    decide (H < t0 + kmax * period) &&
    checkApLoop kmax t0 period H sp

def checkLoopE (stepFn : ℕ → ℕ → ℕ → ℕ → Bool → Bool → List ℕ → Option (List ℕ))
    (m sig p rem : ℕ) (allow2 allow14 : Bool) : ℕ → ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, _, _, cur => some cur
  | s + 1, pe, se, cur =>
      let (n2e, n14e) := seAllowed se allow2 allow14
      let nextCur :=
        if n2e || n14e then
          stepFn (m * pe) (sig * se) (p + 2) (rem - 1) n2e n14e cur
        else some cur
      match nextCur with
      | none => none
      | some cur' => checkLoopE stepFn m sig p rem allow2 allow14 s (pe * p) (se * p + 1) cur'

def checkCert (fuel : ℕ) (m sig nxt rem : ℕ) (allow2 allow14 : Bool) (toks : List ℕ) :
    Option (List ℕ) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    if !allow2 && !allow14 then some toks
    else
      match toks with
      | [] => none
      | op :: rest =>
        match op with
        | 0 =>
          if BOUND ≤ m * LSimple nxt rem then some rest else none
        | 1 =>
          if sig * ratioNum nxt rem ≤ 2 * m * ratioDen nxt rem then some rest else none
        | 2 =>
          match rest with
          | e1Min :: r2 :: r14 :: kmax :: rest' =>
            let L := LSimple nxt rem
            let S_eff := sig * (2 ^ e1Min)
            let H := (BOUND - 1) / m
            let g := Nat.gcd S_eff (2 * m)
            let period := S_eff / g
            let sp := spOf nxt
            if e1Min ≤ rem &&
              (e1Min = 0 || BOUND ≤ m * L * nxt ^ (rem - e1Min + 1)) &&
              0 < period &&
              (!allow2 || okOneCof m S_eff L H g period sp 2 r2 kmax) &&
              (!allow14 || okOneCof m S_eff L H g period sp 14 r14 kmax)
            then some rest' else none
          | _ => none
        | 3 =>
          match rest with
          | nxtT :: rest' =>
            if 2 ≤ rem && nxtT % 2 = 1 && nxt ≤ nxtT && 2 ≤ nxtT &&
              sig < 2 * m && (2 * m - sig) * (nxtT - 2) ≤ sig
            then checkCert fuel m sig nxtT rem allow2 allow14 rest'
            else none
          | _ => none
        | 4 =>
          match rest with
          | nxtS :: rest' =>
            if canSkipRange nxt nxtS m sig rem allow14
            then checkCert fuel m sig nxtS rem allow2 allow14 rest'
            else none
          | _ => none
        | 5 =>
          match rest with
          | e1Flag :: eStop :: rest' =>
            if 1 ≤ rem && 2 ≤ eStop &&
              BOUND ≤ m * (nxt ^ eStop) * LSimple (nxt + 2) (rem - 1)
            then
              match checkCert fuel m sig (nxt + 2) rem allow2 allow14 rest' with
              | none => none
              | some rest1 =>
                let (n2_1, n14_1) := seAllowed (nxt + 1) allow2 allow14
                let rAfter1 : Option (List ℕ) :=
                  if e1Flag = 0 then
                    if !n2_1 && !n14_1 then some rest1 else none
                  else if e1Flag = 1 then
                    checkCert fuel (m * nxt) (sig * (nxt + 1)) (nxt + 2) (rem - 1) n2_1 n14_1 rest1
                  else none
                match rAfter1 with
                | none => none
                | some rest2 =>
                  checkLoopE (checkCert fuel) m sig nxt rem allow2 allow14
                    (eStop - 2) (nxt * nxt) (1 + nxt + nxt * nxt) rest2
            else none
          | _ => none
        | 6 =>
          if 1 ≤ rem && 2 * m ≤ sig then some rest else none
        | _ => none

/- ### Soundness lemmas for Part B -/

private theorem LSimple_le_prodList {nxt : ℕ} {ys : List (ℕ × ℕ)}
    (ht : TailFits nxt ys) : LSimple nxt ys.length ≤ prodList ys := by
  induction ys generalizing nxt with
  | nil => simp [LSimple, prodList]
  | cons y ys ih =>
    obtain ⟨p, e⟩ := y
    obtain ⟨hnp, hp, _, he, ht'⟩ := ht
    simp only [List.length_cons, LSimple, prodList]
    exact Nat.mul_le_mul (hnp.trans (by simpa using Nat.pow_le_pow_right hp.pos he))
      (ih (tailFits_weaken (by omega) ht'))

private theorem ratio_bound_prodList {nxt : ℕ} {ys : List (ℕ × ℕ)}
    (hnxt : 2 ≤ nxt) (ht : TailFits nxt ys) :
    sigmaList ys * ratioDen nxt ys.length ≤ prodList ys * ratioNum nxt ys.length := by
  induction ys generalizing nxt with
  | nil => simp [sigmaList, prodList, ratioDen, ratioNum]
  | cons y ys ih =>
    obtain ⟨p, e⟩ := y
    obtain ⟨hnp, hp, _, he, ht'⟩ := ht
    simp only [List.length_cons, sigmaList, prodList, ratioDen, ratioNum]
    have h1 : powerSum p e * (nxt - 1) ≤ p ^ e * nxt := by
      have hlt := powerSum_mul_pred_lt p e hp.one_lt
      have hcross : (nxt - 1) * p ≤ (p - 1) * nxt := by
        have h1' : (nxt - 1) * p + p = nxt * p := by
          rw [Nat.sub_mul, Nat.one_mul]; exact Nat.sub_add_cancel (by simpa using Nat.mul_le_mul_right p (show 1 ≤ nxt by omega))
        have h2' : (p - 1) * nxt + nxt = p * nxt := by
          rw [Nat.sub_mul, Nat.one_mul]; exact Nat.sub_add_cancel (by simpa using Nat.mul_le_mul_right nxt (show 1 ≤ p by omega))
        have hcomm : nxt * p = p * nxt := mul_comm nxt p
        omega
      have hmul : powerSum p e * (nxt - 1) * p ≤ p ^ e * nxt * p := by
        calc powerSum p e * (nxt - 1) * p
            = powerSum p e * ((nxt - 1) * p) := by ring
          _ ≤ powerSum p e * ((p - 1) * nxt) := Nat.mul_le_mul_left _ hcross
          _ = (powerSum p e * (p - 1)) * nxt := by ring
          _ ≤ (p ^ e * p) * nxt := Nat.mul_le_mul_right nxt hlt.le
          _ = p ^ e * nxt * p := by ring
      exact Nat.le_of_mul_le_mul_right hmul hp.pos
    have h2 := ih (nxt := nxt + 2) (by omega) (tailFits_weaken (by omega) ht')
    calc powerSum p e * sigmaList ys * ((nxt - 1) * ratioDen (nxt + 2) ys.length)
        = (powerSum p e * (nxt - 1)) * (sigmaList ys * ratioDen (nxt + 2) ys.length) := by ring
      _ ≤ (p ^ e * nxt) * (prodList ys * ratioNum (nxt + 2) ys.length) := Nat.mul_le_mul h1 h2
      _ = p ^ e * prodList ys * (nxt * ratioNum (nxt + 2) ys.length) := by ring

private theorem count_e2_mul_LSimple {nxt : ℕ} {ys : List (ℕ × ℕ)}
    (ht : TailFits nxt ys) :
    LSimple nxt ys.length * nxt ^ (ys.countP fun y => decide (2 ≤ y.2)) ≤ prodList ys := by
  induction ys generalizing nxt with
  | nil => simp [LSimple, prodList]
  | cons y ys ih =>
    obtain ⟨p, e⟩ := y
    obtain ⟨hnp, hp, _, he, ht'⟩ := ht
    have hih := ih (nxt := nxt + 2) (tailFits_weaken (by omega) ht')
    have hpow_mono : nxt ^ (ys.countP fun y => decide (2 ≤ y.2)) ≤
        (nxt + 2) ^ (ys.countP fun y => decide (2 ≤ y.2)) :=
      Nat.pow_le_pow_left (by omega) _
    have hih' : LSimple (nxt + 2) ys.length * nxt ^ (ys.countP fun y => decide (2 ≤ y.2)) ≤ prodList ys :=
      (Nat.mul_le_mul_left _ hpow_mono).trans hih
    simp only [List.length_cons, LSimple, prodList, List.countP_cons]
    by_cases h2 : 2 ≤ e
    · simp only [decide_eq_true h2, ↓reduceIte, pow_succ]
      have hp2 : nxt * nxt ≤ p ^ e := by
        calc nxt * nxt ≤ p * p := Nat.mul_le_mul hnp hnp
          _ = p ^ 2 := by ring
          _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos h2
      calc nxt * LSimple (nxt + 2) ys.length * (nxt ^ (ys.countP fun y => decide (2 ≤ y.2)) * nxt)
          = (nxt * nxt) * (LSimple (nxt + 2) ys.length * nxt ^ (ys.countP fun y => decide (2 ≤ y.2))) := by ring
        _ ≤ p ^ e * prodList ys := Nat.mul_le_mul hp2 hih'
    · simp only [decide_eq_false h2, Bool.false_eq_true, ↓reduceIte]
      have hp1 : nxt ≤ p ^ e := hnp.trans (by simpa using Nat.pow_le_pow_right hp.pos he)
      calc nxt * LSimple (nxt + 2) ys.length * nxt ^ (ys.countP fun y => decide (2 ≤ y.2))
          = nxt * (LSimple (nxt + 2) ys.length * nxt ^ (ys.countP fun y => decide (2 ≤ y.2))) := by ring
        _ ≤ p ^ e * prodList ys := Nat.mul_le_mul hp1 hih'

private theorem two_pow_e1_dvd_sigmaList {nxt : ℕ} {ys : List (ℕ × ℕ)}
    (ht : TailFits nxt ys) :
    2 ^ (ys.countP fun y => decide (y.2 = 1)) ∣ sigmaList ys := by
  induction ys generalizing nxt with
  | nil => simp [sigmaList]
  | cons y ys ih =>
    obtain ⟨p, e⟩ := y
    obtain ⟨_, _, hpodd, _, ht'⟩ := ht
    have hih := ih ht'
    simp only [sigmaList, List.countP_cons]
    by_cases he1 : e = 1
    · subst he1
      simp only [decide_true, ↓reduceIte, pow_succ']
      have h2 : 2 ∣ powerSum p 1 := by
        obtain ⟨k, rfl⟩ := hpodd
        refine ⟨k + 1, ?_⟩
        simp [powerSum]; omega
      exact mul_dvd_mul h2 hih
    · simp only [decide_eq_false he1, Bool.false_eq_true, ↓reduceIte]
      exact dvd_mul_of_dvd_right hih _

private theorem countP_e1_add_e2 {nxt : ℕ} {ys : List (ℕ × ℕ)} (ht : TailFits nxt ys) :
    (ys.countP fun y => decide (y.2 = 1)) + (ys.countP fun y => decide (2 ≤ y.2)) = ys.length := by
  induction ys generalizing nxt with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨p, e⟩ := y
    obtain ⟨_, _, _, he, ht'⟩ := ht
    have hih := ih ht'
    simp only [List.countP_cons, List.length_cons]
    by_cases he1 : e = 1
    · subst he1
      change (if decide (1 = 1) = true then (ys.countP fun y => decide (y.2 = 1)) + 1
          else ys.countP fun y => decide (y.2 = 1)) +
        (if decide (2 ≤ 1) = true then (ys.countP fun y => decide (2 ≤ y.2)) + 1
          else ys.countP fun y => decide (2 ≤ y.2)) = ys.length + 1
      simp only [decide_true, ↓reduceIte, show decide (2 ≤ 1) = false from rfl, Bool.false_eq_true]
      omega
    · have h2 : 2 ≤ e := by omega
      simp only [decide_eq_false he1, Bool.false_eq_true, ↓reduceIte, decide_eq_true h2]
      omega

private theorem spOf_coprime_prodList {nxt : ℕ} {ys : List (ℕ × ℕ)}
    (ht : TailFits nxt ys) : Nat.Coprime (prodList ys) (spOf nxt) := by
  apply Nat.Coprime.symm
  apply tailFits_coprime_of_lt _ ht
  intro q hq hqd
  unfold spOf at hqd
  have hl : ∀ L : List ℕ, q ∣ L.prod → ∃ r ∈ L, q ∣ r := by
    intro L hqL
    induction L with
    | nil => exact (hq.not_dvd_one hqL).elim
    | cons r rs ihr =>
      rw [List.prod_cons] at hqL
      rcases hq.dvd_mul.mp hqL with h1 | h2
      · exact ⟨r, by simp, h1⟩
      · obtain ⟨r', hr', hqr'⟩ := ihr h2
        exact ⟨r', List.mem_cons_of_mem _ hr', hqr'⟩
  obtain ⟨r, hr, hqr⟩ := hl _ hqd
  have hrlt : r < nxt := of_decide_eq_true (List.mem_filter.mp hr).2
  have hrpos : 0 < r := by
    have hr' := (List.mem_filter.mp hr).1
    have hall : ∀ x ∈ smallPrimesCoprime, 0 < x := by decide
    exact hall r hr'
  exact lt_of_le_of_lt (Nat.le_of_dvd hrpos hqr) hrlt

private theorem checkApLoop_sound {k t0 period H sp t : ℕ}
    (hok : checkApLoop k t0 period H sp = true) (hcop : Nat.Coprime t sp)
    (hH : t ≤ H) (hform : ∃ j < k, t = t0 + j * period) : False := by
  induction k generalizing t0 with
  | zero => obtain ⟨j, hj, _⟩ := hform; omega
  | succ k ih =>
    simp only [checkApLoop, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
    obtain ⟨j, hj, ht_eq⟩ := hform
    cases j with
    | zero =>
      subst ht_eq
      simp only [Nat.zero_mul, Nat.add_zero] at hH hcop
      rcases hok.1 with hlt | hgcd
      · omega
      · rw [hcop.gcd_eq_one] at hgcd; omega
    | succ j =>
      exact ih hok.2 ⟨j, by omega, by rw [ht_eq]; ring⟩

private theorem okOneCof_sound {m S_eff L H g period sp E r kmax t : ℕ}
    (hg : g = Nat.gcd S_eff (2 * m)) (hper : period = S_eff / g) (hper_pos : 0 < period)
    (hS_pos : 0 < S_eff) (hL : L ≤ t) (hH : t ≤ H)
    (hdvd : S_eff ∣ 2 * m * t + E) (hcop : Nat.Coprime t sp)
    (hok : okOneCof m S_eff L H g period sp E r kmax = true) : False := by
  unfold okOneCof at hok
  have hgE : g ∣ E := by
    have h1 : g ∣ S_eff := hg ▸ Nat.gcd_dvd_left S_eff (2 * m)
    have h2 : g ∣ 2 * m := hg ▸ Nat.gcd_dvd_right S_eff (2 * m)
    have h3 : g ∣ 2 * m * t + E := h1.trans hdvd
    exact (Nat.dvd_add_right (h2.mul_right t)).mp h3
  have hmod0 : ¬ (E % g ≠ 0) := by simp [Nat.dvd_iff_mod_eq_zero.mp hgE]
  rw [if_neg hmod0] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hr_dvd, hk_gt, hap⟩ := hok
  have hr_dvd' : S_eff ∣ 2 * m * r + E := Nat.dvd_of_mod_eq_zero hr_dvd
  -- Prove period ∣ (t - r) or (r - t), i.e., t % period = r % period
  have hmod_eq : t % period = r % period := by
    have hcop_gp : Nat.Coprime (2 * m / g) period := by
      rw [hper, hg]
      exact (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hS_pos)).symm
    have hg_pos : 0 < g := hg ▸ Nat.gcd_pos_of_pos_left _ hS_pos
    have hmul_g : g * period = S_eff := by rw [hper]; exact Nat.mul_div_cancel' (hg ▸ Nat.gcd_dvd_left _ _)
    have h2m_g : g * (2 * m / g) = 2 * m := Nat.mul_div_cancel' (hg ▸ Nat.gcd_dvd_right _ _)
    have hdiff_dvd : ∀ a b, S_eff ∣ 2 * m * a + E → S_eff ∣ 2 * m * b + E → b ≤ a → period ∣ a - b := by
      intro a b ha hb hba
      have hsub : S_eff ∣ (2 * m * a + E) - (2 * m * b + E) := Nat.dvd_sub ha hb
      have hsub' : S_eff ∣ 2 * m * (a - b) := by
        rwa [Nat.add_sub_add_right, ← Nat.mul_sub] at hsub
      rw [← hmul_g, ← h2m_g, mul_assoc] at hsub'
      have hp_dvd : period ∣ (2 * m / g) * (a - b) := (Nat.mul_dvd_mul_iff_left hg_pos).mp hsub'
      exact hcop_gp.symm.dvd_of_dvd_mul_left hp_dvd
    by_cases htr : r ≤ t
    · have h1 := hdiff_dvd t r hdvd hr_dvd' htr
      obtain ⟨q, hq⟩ := h1
      have : t = r + period * q := by omega
      rw [this, Nat.add_mul_mod_self_left]
    · have h1 := hdiff_dvd r t hr_dvd' hdvd (by omega)
      obtain ⟨q, hq⟩ := h1
      have : r = t + period * q := by omega
      rw [this, Nat.add_mul_mod_self_left]
  let t0 := L + (r % period + period - L % period) % period
  have hLlt : L % period < period := Nat.mod_lt L hper_pos
  have hrlt : r % period < period := Nat.mod_lt r hper_pos
  have ht0_le : t0 ≤ t := by
    have hLdiv := Nat.div_add_mod L period
    have htdiv := Nat.div_add_mod t period
    have hdiv_le : L / period ≤ t / period := Nat.div_le_div_right hL
    have hmul_sub : (t / period - L / period) * period + L / period * period = t / period * period := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hdiv_le]
    have hmul_comm1 : period * (L / period) = L / period * period := mul_comm _ _
    have hmul_comm2 : period * (t / period) = t / period * period := mul_comm _ _
    by_cases hcmp : L % period ≤ r % period
    · have hmod_eq1 : (r % period + period - L % period) % period = r % period - L % period := by
        rw [show r % period + period - L % period = (r % period - L % period) + period by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      dsimp only [t0]
      rw [hmod_eq1]
      omega
    · have hdiv_lt : L / period < t / period := by
        by_contra! hle
        have hdiv_eq : L / period = t / period := le_antisymm hdiv_le hle
        rw [hdiv_eq] at hLdiv
        omega
      have hmul_sub1 : (t / period - L / period - 1) * period + period = (t / period - L / period) * period := by
        conv_rhs => rw [show t / period - L / period = (t / period - L / period - 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
      have hmod_eq2 : (r % period + period - L % period) % period = r % period + period - L % period :=
        Nat.mod_eq_of_lt (by omega)
      dsimp only [t0]
      rw [hmod_eq2]
      omega
  have hper_dvd : period ∣ t - t0 := by
    have ht0_mod : t0 % period = r % period := by
      dsimp only [t0]
      rw [Nat.add_mod_mod]
      have hLdiv := Nat.div_add_mod L period
      have hadd : L + (r % period + period - L % period) = (L / period + 1) * period + r % period := by
        rw [Nat.add_mul, Nat.one_mul, mul_comm (L / period) period]; omega
      rw [hadd, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrlt]
    have h1 := Nat.div_add_mod t period
    have h2 := Nat.div_add_mod t0 period
    have hdiv_le : t0 / period ≤ t / period := Nat.div_le_div_right ht0_le
    refine ⟨t / period - t0 / period, ?_⟩
    have hmul_sub : period * (t / period - t0 / period) + period * (t0 / period) = period * (t / period) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hdiv_le]
    omega
  obtain ⟨j, hj⟩ := hper_dvd
  rw [mul_comm] at hj
  have hteq : t = t0 + j * period := by omega
  have hjlt : j < kmax := by
    by_contra! hge
    have : t0 + kmax * period ≤ t0 + j * period := Nat.add_le_add_left (Nat.mul_le_mul_right period hge) _
    omega
  exact checkApLoop_sound hap hcop hH ⟨j, hjlt, hteq⟩

private theorem isCompSmall_not_prime {c : ℕ} (h : isCompSmall c = true) : ¬ c.Prime := by
  intro hc
  simp only [isCompSmall, smallPrimesComp, List.any_cons, List.any_nil, Bool.or_false,
    Bool.or_eq_true, decide_eq_true_eq] at h
  have hdvd_imp : ∀ d, 1 < d → d < c → c % d = 0 → False := by
    intro d hd1 hdc hmod
    rcases (Nat.dvd_prime hc).mp (Nat.dvd_of_mod_eq_zero hmod) with h1 | h2 <;> omega
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    exact hdvd_imp _ (by decide) h1 h2

/- ### Main soundness theorem for checkCert -/

def ValidState (m sig nxt rem : ℕ) (allow2 allow14 : Bool) : Prop :=
  ∃ ys : List (ℕ × ℕ),
    TailFits nxt ys ∧
    ys.length = rem ∧
    m * prodList ys < BOUND ∧
    (∀ d ∈ (m * prodList ys).properDivisors, d.Deficient) ∧
    (∀ q, q.Prime → q ∣ m → q < nxt) ∧
    (∑ d ∈ m.divisors, d = sig) ∧
    0 < m ∧
    3 ∣ m ∧ 5 ∣ m ∧ 7 ∣ m ∧
    ((allow2 = true ∧ sig * sigmaList ys = 2 * (m * prodList ys) + 2) ∨
     (allow14 = true ∧ sig * sigmaList ys = 2 * (m * prodList ys) + 14))

private theorem validState_no_3_5_dvd_sigma {m sig : ℕ} {allow2 allow14 : Bool}
    {ys : List (ℕ × ℕ)}
    (h3 : 3 ∣ m) (h5 : 5 ∣ m)
    (hE : (allow2 = true ∧ sig * sigmaList ys = 2 * (m * prodList ys) + 2) ∨
          (allow14 = true ∧ sig * sigmaList ys = 2 * (m * prodList ys) + 14)) :
    ¬ 3 ∣ sig * sigmaList ys ∧ ¬ 5 ∣ sig * sigmaList ys := by
  constructor
  · intro h3s
    have h3m : 3 ∣ 2 * (m * prodList ys) := dvd_mul_of_dvd_right (h3.mul_right _) 2
    rcases hE with ⟨_, heq⟩ | ⟨_, heq⟩
    · rw [heq] at h3s; have := (Nat.dvd_add_right h3m).mp h3s; omega
    · rw [heq] at h3s; have := (Nat.dvd_add_right h3m).mp h3s; omega
  · intro h5s
    have h5m : 5 ∣ 2 * (m * prodList ys) := dvd_mul_of_dvd_right (h5.mul_right _) 2
    rcases hE with ⟨_, heq⟩ | ⟨_, heq⟩
    · rw [heq] at h5s; have := (Nat.dvd_add_right h5m).mp h5s; omega
    · rw [heq] at h5s; have := (Nat.dvd_add_right h5m).mp h5s; omega

private theorem validState_no_7_dvd_sigma_of_not14 {m sig : ℕ} {allow2 : Bool}
    {ys : List (ℕ × ℕ)} (h7 : 7 ∣ m)
    (hE : (allow2 = true ∧ sig * sigmaList ys = 2 * (m * prodList ys) + 2) ∨
          (false = true ∧ sig * sigmaList ys = 2 * (m * prodList ys) + 14)) :
    ¬ 7 ∣ sig * sigmaList ys := by
  intro h7s
  have h7m : 7 ∣ 2 * (m * prodList ys) := dvd_mul_of_dvd_right (h7.mul_right _) 2
  rcases hE with ⟨_, heq⟩ | ⟨hf, _⟩
  · rw [heq] at h7s; have := (Nat.dvd_add_right h7m).mp h7s; omega
  · exact Bool.noConfusion hf

private theorem canSkipOne_excludes {c m sig rem : ℕ} {allow2 allow14 : Bool}
    {ys : List (ℕ × ℕ)} {e : ℕ}
    (hc_ge : 13 ≤ c)
    (ht : TailFits c ((c, e) :: ys)) (hlen : ((c, e) :: ys).length = rem)
    (hB : m * prodList ((c, e) :: ys) < BOUND)
    (h3 : 3 ∣ m) (h5 : 5 ∣ m) (h7 : 7 ∣ m)
    (hE : (allow2 = true ∧ sig * sigmaList ((c, e) :: ys) = 2 * (m * prodList ((c, e) :: ys)) + 2) ∨
          (allow14 = true ∧ sig * sigmaList ((c, e) :: ys) = 2 * (m * prodList ((c, e) :: ys)) + 14))
    (hskip : canSkipOne c m sig rem allow14 = true) : False := by
  obtain ⟨_, hc_prime, _, he_pos, ht'⟩ := ht
  simp only [canSkipOne, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hskip
  rcases hskip with (hcomp | hsig_dvd) | ⟨hbad, hrem1, hsz⟩
  · exact isCompSmall_not_prime hcomp hc_prime
  · have hcsig : c ∣ sig * sigmaList ((c, e) :: ys) := dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hsig_dvd) _
    have hcm : c ∣ 2 * (m * prodList ((c, e) :: ys)) := by
      apply dvd_mul_of_dvd_right
      apply dvd_mul_of_dvd_right
      simp only [prodList]
      exact dvd_mul_of_dvd_left (dvd_pow_self c he_pos.ne') _
    rcases hE with ⟨_, heq⟩ | ⟨_, heq⟩
    · rw [heq] at hcsig
      have h2 := (Nat.dvd_add_right hcm).mp hcsig
      have := Nat.le_of_dvd (by decide) h2; omega
    · rw [heq] at hcsig
      have h14 := (Nat.dvd_add_right hcm).mp hcsig
      have hle14 := Nat.le_of_dvd (by decide) h14
      interval_cases c <;> first | (exfalso; revert hc_prime; decide) | simp_all
  · have ⟨hno3, hno5⟩ := validState_no_3_5_dvd_sigma h3 h5 hE
    have he_ge2 : 2 ≤ e := by
      by_contra! hlt
      have he1 : e = 1 := by omega
      subst he1
      have hp1_dvd : c + 1 ∣ sig * sigmaList ((c, 1) :: ys) := by
        simp only [sigmaList, powerSum]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by simp [add_comm]) _) _
      rcases hbad with (hc3 | hc5) | ⟨hnot14, hc7⟩
      · exact hno3 ((Nat.dvd_of_mod_eq_zero (by omega : (c + 1) % 3 = 0)).trans hp1_dvd)
      · exact hno5 ((Nat.dvd_of_mod_eq_zero (by omega : (c + 1) % 5 = 0)).trans hp1_dvd)
      · subst hnot14
        exact validState_no_7_dvd_sigma_of_not14 h7 hE
          ((Nat.dvd_of_mod_eq_zero (by omega : (c + 1) % 7 = 0)).trans hp1_dvd)
    have hL : LSimple (c + 2) (rem - 1) ≤ prodList ys := by
      have : ys.length = rem - 1 := by simp at hlen; omega
      rw [← this]; exact LSimple_le_prodList ht'
    have hc2 : c * c ≤ c ^ e := by
      calc c * c = c ^ 2 := by ring
        _ ≤ c ^ e := Nat.pow_le_pow_right hc_prime.pos he_ge2
    have hle : m * c * c * LSimple (c + 2) (rem - 1) ≤ m * prodList ((c, e) :: ys) := by
      simp only [prodList]
      calc m * c * c * LSimple (c + 2) (rem - 1)
          = m * ((c * c) * LSimple (c + 2) (rem - 1)) := by ring
        _ ≤ m * (c ^ e * prodList ys) := Nat.mul_le_mul_left m (Nat.mul_le_mul hc2 hL)
    omega

private theorem canSkipRange_sound {nxt nxtS m sig rem : ℕ} {allow2 allow14 : Bool}
    {ys : List (ℕ × ℕ)}
    (hnxt13 : 13 ≤ nxt)
    (ht : TailFits nxt ys) (hlen : ys.length = rem) (hB : m * prodList ys < BOUND)
    (h3 : 3 ∣ m) (h5 : 5 ∣ m) (h7 : 7 ∣ m)
    (hE : (allow2 = true ∧ sig * sigmaList ys = 2 * (m * prodList ys) + 2) ∨
          (allow14 = true ∧ sig * sigmaList ys = 2 * (m * prodList ys) + 14))
    (hok : canSkipRange nxt nxtS m sig rem allow14 = true) :
    TailFits nxtS ys := by
  simp only [canSkipRange, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hle, hodd1, hodd2⟩, hloop⟩ := hok
  cases ys with
  | nil => trivial
  | cons y ys =>
    obtain ⟨p, e⟩ := y
    obtain ⟨hnp, hp, hpodd, he, ht'⟩ := ht
    have hge : nxtS ≤ p := by
      by_contra! hlt
      -- Walk canSkipLoop from nxt up to nxtS; since nxt ≤ p < nxtS and both odd, p is hit!
      have hhit : ∀ k c, nxt ≤ c → c % 2 = 1 → c ≤ p → p < nxtS →
          (nxtS - c) / 2 < k →
          canSkipLoop k c nxtS m sig rem allow14 = true →
          canSkipOne p m sig rem allow14 = true := by
        intro k
        induction k with
        | zero => intro c _ _ _ _ hk _; omega
        | succ k ihk =>
          intro c hnc hcodd hcp hplt hk hlp
          have hnotle : ¬ (nxtS ≤ c) := by omega
          simp only [canSkipLoop, hnotle, ↓reduceIte, Bool.and_eq_true] at hlp
          by_cases hceq : c = p
          · subst hceq; exact hlp.1
          · have hpodd' : p % 2 = 1 := Nat.odd_iff.mp hpodd
            have hc2 : c + 2 ≤ p := by omega
            have hle2 : c + 2 ≤ nxtS := by omega
            have hsub2 : nxtS - (c + 2) + 2 = nxtS - c := by omega
            have hdiv : (nxtS - (c + 2)) / 2 < k := by
              have hq := Nat.add_div_right (nxtS - (c + 2)) (by decide : 0 < 2)
              rw [hsub2] at hq
              omega
            exact ihk (c + 2) (by omega) (by omega) hc2 hplt hdiv hlp.2
      have hskip_p := hhit ((nxtS - nxt) / 2 + 1) nxt le_rfl hodd1 hnp hlt (by omega) hloop
      exact canSkipOne_excludes (by omega) ⟨le_rfl, hp, hpodd, he, ht'⟩ hlen hB h3 h5 h7 hE hskip_p
    exact ⟨hge, hp, hpodd, he, ht'⟩

private theorem checkCert_sound (fuel : ℕ) :
    ∀ {m sig nxt rem : ℕ} {allow2 allow14 : Bool} {toks rest : List ℕ},
      13 ≤ nxt → Odd nxt →
      checkCert fuel m sig nxt rem allow2 allow14 toks = some rest →
      ¬ ValidState m sig nxt rem allow2 allow14 := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ h; simp [checkCert] at h
  | succ fuel ih =>
    intro m sig nxt rem allow2 allow14 toks rest hnxt13 hnxt_odd hchk hval
    obtain ⟨ys, ht, hlen, hB, hdef, hcopm, hsigm, hm_pos, h3, h5, h7, hE⟩ := hval
    unfold checkCert at hchk
    by_cases hbot : !allow2 && !allow14
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hbot
      rcases hE with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [hbot.1, hbot.2] at h
    · simp only [hbot, Bool.false_eq_true, ↓reduceIte] at hchk
      cases toks with
      | nil => simp at hchk
      | cons op r0 =>
        dsimp only at hchk
        have hcase : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6 ∨ 7 ≤ op := by omega
        rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | h7ge
        · simp only at hchk
          split at hchk
          · rename_i hcond
            have hL := LSimple_le_prodList ht
            rw [hlen] at hL
            have := Nat.mul_le_mul_left m hL
            omega
          · simp at hchk
        · simp only at hchk
          split at hchk
          · rename_i hcond
            have hgt : 2 * (m * prodList ys) < sig * sigmaList ys := by
              rcases hE with ⟨_, heq⟩ | ⟨_, heq⟩ <;> omega
            have hden_pos : ∀ k a, 2 ≤ a → 0 < ratioDen a k := by
              intro k; induction k with
              | zero => intro _ _; simp [ratioDen]
              | succ k ihk => intro a ha; exact Nat.mul_pos (by omega) (ihk (a + 2) (by omega))
            have hrb := ratio_bound_prodList (by omega) ht
            rw [hlen] at hrb
            have h1 : 2 * (m * prodList ys) * ratioDen nxt rem < (sig * sigmaList ys) * ratioDen nxt rem :=
              Nat.mul_lt_mul_of_pos_right hgt (hden_pos rem nxt (by omega))
            have h2 : (sig * sigmaList ys) * ratioDen nxt rem ≤ (sig * ratioNum nxt rem) * prodList ys := by
              calc sig * sigmaList ys * ratioDen nxt rem
                  = sig * (sigmaList ys * ratioDen nxt rem) := by ring
                _ ≤ sig * (prodList ys * ratioNum nxt rem) := Nat.mul_le_mul_left sig hrb
                _ = sig * ratioNum nxt rem * prodList ys := by ring
            have h3' : (sig * ratioNum nxt rem) * prodList ys ≤ (2 * m * ratioDen nxt rem) * prodList ys :=
              Nat.mul_le_mul_right _ hcond
            have h4 : (2 * m * ratioDen nxt rem) * prodList ys = 2 * (m * prodList ys) * ratioDen nxt rem := by ring
            omega
          · simp at hchk
        · simp only at hchk
          cases r0 with
          | nil => simp at hchk
          | cons e1Min r1 =>
          cases r1 with
          | nil => simp at hchk
          | cons r2 r2' =>
          cases r2' with
          | nil => simp at hchk
          | cons r14 r3 =>
          cases r3 with
          | nil => simp at hchk
          | cons kmax rest' =>
            simp only at hchk
            split at hchk
            · rename_i hcond
              simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
              obtain ⟨⟨⟨⟨he1_le, he1_bnd⟩, hper_pos⟩, hok2⟩, hok14⟩ := hcond
              have hL : LSimple nxt rem ≤ prodList ys := hlen ▸ LSimple_le_prodList ht
              have hH : prodList ys ≤ (BOUND - 1) / m := by
                exact Nat.le_div_iff_mul_le hm_pos |>.mpr (by rw [mul_comm]; omega)
              have he1_cnt : e1Min ≤ ys.countP fun y => decide (y.2 = 1) := by
                rcases he1_bnd with rfl | hsz
                · exact Nat.zero_le _
                · have hce2 := count_e2_mul_LSimple ht
                  rw [hlen] at hce2
                  have hsum := countP_e1_add_e2 ht
                  rw [hlen] at hsum
                  by_contra! hlt
                  have he2_ge : rem - e1Min + 1 ≤ ys.countP fun y => decide (2 ≤ y.2) := by omega
                  have hpow := Nat.pow_le_pow_right (by omega : 0 < nxt) he2_ge
                  have hmul := Nat.mul_le_mul_left m ((Nat.mul_le_mul_left _ hpow).trans hce2)
                  rw [← mul_assoc] at hmul
                  omega
              have h2dvd : 2 ^ e1Min ∣ sigmaList ys :=
                (Nat.pow_dvd_pow 2 he1_cnt).trans (two_pow_e1_dvd_sigmaList ht)
              have hS_pos : 0 < sig * 2 ^ e1Min := by
                have hsig_pos : 0 < sig := by
                  rw [← hsigm]
                  exact Finset.sum_pos (fun d hd => Nat.pos_of_mem_divisors hd)
                    ⟨1, Nat.one_mem_divisors.mpr hm_pos.ne'⟩
                exact Nat.mul_pos hsig_pos (pow_pos (by decide) _)
              have hcop := spOf_coprime_prodList ht
              rcases hE with ⟨ha2, heq⟩ | ⟨ha14, heq⟩
              · have hok2' : okOneCof m (sig * 2 ^ e1Min) (LSimple nxt rem) ((BOUND - 1) / m)
                    (Nat.gcd (sig * 2 ^ e1Min) (2 * m)) (sig * 2 ^ e1Min / Nat.gcd (sig * 2 ^ e1Min) (2 * m))
                    (spOf nxt) 2 r2 kmax = true := by
                  rcases hok2 with hf | hok2'; · simp [ha2] at hf
                  · exact hok2'
                exact okOneCof_sound rfl rfl hper_pos hS_pos hL hH
                  (by rw [mul_assoc, ← heq]; exact mul_dvd_mul_left sig h2dvd) hcop hok2'
              · have hok14' : okOneCof m (sig * 2 ^ e1Min) (LSimple nxt rem) ((BOUND - 1) / m)
                    (Nat.gcd (sig * 2 ^ e1Min) (2 * m)) (sig * 2 ^ e1Min / Nat.gcd (sig * 2 ^ e1Min) (2 * m))
                    (spOf nxt) 14 r14 kmax = true := by
                  rcases hok14 with hf | hok14'; · simp [ha14] at hf
                  · exact hok14'
                exact okOneCof_sound rfl rfl hper_pos hS_pos hL hH
                  (by rw [mul_assoc, ← heq]; exact mul_dvd_mul_left sig h2dvd) hcop hok14'
            · simp at hchk
        · simp only at hchk
          cases r0 with
          | nil => simp at hchk
          | cons nxtT rest' =>
            simp only at hchk
            split at hchk
            · rename_i hcond
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
              obtain ⟨⟨⟨⟨⟨hrem2, hoddT⟩, hleT⟩, hge2⟩, hsig_lt⟩, hthr⟩ := hcond
              have htT : TailFits nxtT ys := by
                cases ys with
                | nil => simp at hlen; omega
                | cons y ys' =>
                  obtain ⟨p, e⟩ := y
                  obtain ⟨hnp, hp, hpodd, he, ht'⟩ := ht
                  have hge : nxtT ≤ p := by
                    by_contra! hlt
                    have hple : p ≤ nxtT - 2 := by
                      have hpodd' := Nat.odd_iff.mp hpodd; omega
                    have hmp_dvd : m * p ∣ m * prodList ((p, e) :: ys') := by
                      apply mul_dvd_mul_left
                      simp only [prodList]
                      exact dvd_mul_of_dvd_left (dvd_pow_self p he.ne') _
                    have hmp_lt : m * p < m * prodList ((p, e) :: ys') := by
                      apply Nat.mul_lt_mul_of_pos_left _ hm_pos
                      simp only [prodList]
                      cases ys' with
                      | nil => simp at hlen; omega
                      | cons y2 ys2 =>
                        obtain ⟨q, e2⟩ := y2
                        have hq1 : 1 < q ^ e2 := one_lt_pow₀ ht'.2.1.one_lt ht'.2.2.2.1.ne'
                        have hp2_gt1 : 1 < prodList ((q, e2) :: ys2) := by
                          simp only [prodList]
                          exact lt_of_lt_of_le hq1 (Nat.le_mul_of_pos_right _ (prodList_pos ht'.2.2.2.2))
                        calc p = p * 1 := (mul_one p).symm
                          _ < p * prodList ((q, e2) :: ys2) := Nat.mul_lt_mul_of_pos_left hp2_gt1 hp.pos
                          _ ≤ p ^ e * prodList ((q, e2) :: ys2) :=
                              Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_right hp.pos he)
                    have hdef_mp := hdef (m * p) (Nat.mem_properDivisors.mpr ⟨hmp_dvd, hmp_lt⟩)
                    have hcop_mp : Nat.Coprime m p :=
                      (hp.coprime_iff_not_dvd.mpr fun h => by have := hcopm p hp h; omega).symm
                    have hsig_mp : ∑ d ∈ (m * p).divisors, d = sig * (p + 1) := by
                      rw [hcop_mp.sum_divisors_mul, hsigm, sum_divisors_prime_eq hp]
                    have hlt_mp : ∑ d ∈ (m * p).divisors, d < 2 * (m * p) := by
                      have h1 : ∑ d ∈ (m * p).properDivisors, d < m * p := hdef_mp
                      rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
                      omega
                    rw [hsig_mp, Nat.mul_add, Nat.mul_one] at hlt_mp
                    have hthr_p : (2 * m - sig) * p ≤ sig :=
                      (Nat.mul_le_mul_left _ hple).trans hthr
                    rw [Nat.sub_mul] at hthr_p
                    have : sig * p ≤ 2 * m * p := Nat.mul_le_mul_right p (by omega)
                    have h2mp : 2 * m * p = 2 * (m * p) := by ring
                    omega
                  exact ⟨hge, hp, hpodd, he, ht'⟩
              have hcopm' : ∀ q, q.Prime → q ∣ m → q < nxtT := fun q hq hd =>
                lt_of_lt_of_le (hcopm q hq hd) hleT
              exact ih (by omega) (Nat.odd_iff.mpr hoddT) hchk
                ⟨ys, htT, hlen, hB, hdef, hcopm', hsigm, hm_pos, h3, h5, h7, hE⟩
            · simp at hchk
        · simp only at hchk
          cases r0 with
          | nil => simp at hchk
          | cons nxtS rest' =>
            simp only at hchk
            split at hchk
            · rename_i hskip
              have hskip' := hskip
              simp only [canSkipRange, Bool.and_eq_true, decide_eq_true_eq] at hskip'
              have htS := canSkipRange_sound hnxt13 ht hlen hB h3 h5 h7 hE hskip
              have hcopm' : ∀ q, q.Prime → q ∣ m → q < nxtS := fun q hq hd =>
                lt_of_lt_of_le (hcopm q hq hd) hskip'.1.1
              exact ih (by omega) (Nat.odd_iff.mpr hskip'.1.2.2) hchk
                ⟨ys, htS, hlen, hB, hdef, hcopm', hsigm, hm_pos, h3, h5, h7, hE⟩
            · simp at hchk
        · simp only at hchk
          cases r0 with
          | nil => simp at hchk
          | cons e1Flag r1 =>
          cases r1 with
          | nil => simp at hchk
          | cons eStop rest' =>
            simp only at hchk
            split at hchk
            · rename_i hcond
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
              obtain ⟨⟨hrem1, heStop2⟩, hBstop⟩ := hcond
              cases hnoP : checkCert fuel m sig (nxt + 2) rem allow2 allow14 rest' with
              | none => simp [hnoP] at hchk
              | some rest1 =>
                rw [hnoP] at hchk
                cases ys with
                | nil => simp at hlen; omega
                | cons y ys' =>
                  obtain ⟨p, e⟩ := y
                  obtain ⟨hnp, hp, hpodd, he, ht'⟩ := ht
                  by_cases hpeq : p = nxt
                  · subst hpeq
                    have hcop_mp : Nat.Coprime m p :=
                      (hp.coprime_iff_not_dvd.mpr fun h => by have := hcopm p hp h; omega).symm
                    have hcop_m' : ∀ q, q.Prime → q ∣ m * p ^ e → q < p + 2 := by
                      intro q hq hqd
                      rcases hq.dvd_mul.mp hqd with hqm | hqp
                      · have := hcopm q hq hqm; omega
                      · have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqp); omega
                    have hsig_m' : ∑ d ∈ (m * p ^ e).divisors, d = sig * powerSum p e := by
                      rw [(hcop_mp.pow_right e).sum_divisors_mul, hsigm, powerSum_eq_sigma_primePow hp]
                    have hprod_eq : m * prodList ((p, e) :: ys') = (m * p ^ e) * prodList ys' := by
                      simp [prodList, mul_assoc]
                    have hsig_eq : sig * sigmaList ((p, e) :: ys') = (sig * powerSum p e) * sigmaList ys' := by
                      simp [sigmaList, mul_assoc]
                    have hlen' : ys'.length = rem - 1 := by simp at hlen; omega
                    have hE_se : ∀ (n2 n14 : Bool), seAllowed (powerSum p e) allow2 allow14 = (n2, n14) →
                        (n2 = true ∧ (sig * powerSum p e) * sigmaList ys' = 2 * ((m * p ^ e) * prodList ys') + 2) ∨
                        (n14 = true ∧ (sig * powerSum p e) * sigmaList ys' = 2 * ((m * p ^ e) * prodList ys') + 14) := by
                      intro n2 n14 hse
                      have ⟨hno3, hno5⟩ := validState_no_3_5_dvd_sigma h3 h5 hE
                      have h3ne : powerSum p e % 3 ≠ 0 := fun h0 =>
                        hno3 (by rw [hsig_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _)
                      have h5ne : powerSum p e % 5 ≠ 0 := fun h0 =>
                        hno5 (by rw [hsig_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _)
                      unfold seAllowed at hse
                      have hcond35 : (powerSum p e % 3 = 0 || powerSum p e % 5 = 0) = false := by
                        simp [h3ne, h5ne]
                      rw [hcond35] at hse
                      simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hse
                      obtain ⟨rfl, rfl⟩ := hse
                      rw [← hsig_eq, ← hprod_eq]
                      rcases hE with ⟨ha2, heq⟩ | ⟨ha14, heq⟩
                      · left
                        have h7ne : powerSum p e % 7 ≠ 0 := by
                          intro h0
                          have h7s : 7 ∣ sig * sigmaList ((p, e) :: ys') := by
                            rw [hsig_eq]
                            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _
                          have h7m : 7 ∣ 2 * (m * prodList ((p, e) :: ys')) :=
                            dvd_mul_of_dvd_right (h7.mul_right _) 2
                          rw [heq] at h7s
                          have := (Nat.dvd_add_right h7m).mp h7s; omega
                        exact ⟨by simp [ha2, h7ne], heq⟩
                      · right; exact ⟨ha14, heq⟩
                    have hmk_val : ∀ (n2 n14 : Bool), seAllowed (powerSum p e) allow2 allow14 = (n2, n14) →
                        ValidState (m * p ^ e) (sig * powerSum p e) (p + 2) (rem - 1) n2 n14 := by
                      intro n2 n14 hse
                      exact ⟨ys', ht', hlen', hprod_eq ▸ hB, hprod_eq ▸ hdef, hcop_m', hsig_m',
                        Nat.mul_pos hm_pos (pow_pos hp.pos e),
                        h3.mul_right _, h5.mul_right _, h7.mul_right _, hE_se n2 n14 hse⟩
                    by_cases he1 : e = 1
                    · subst he1
                      have hp1_eq : powerSum p 1 = p + 1 := by simp [powerSum]
                      have hval1 := hmk_val (seAllowed (p + 1) allow2 allow14).1 (seAllowed (p + 1) allow2 allow14).2
                        (by rw [hp1_eq])
                      dsimp only at hchk
                      by_cases hf0 : e1Flag = 0
                      · rw [hf0] at hchk
                        simp only [↓reduceIte] at hchk
                        have hor1 : (seAllowed (p + 1) allow2 allow14).1 = true ∨
                            (seAllowed (p + 1) allow2 allow14).2 = true := by
                          rcases hval1.choose_spec.2.2.2.2.2.2.2.2.2.2 with ⟨h, _⟩ | ⟨h, _⟩
                          · exact Or.inl h
                          · exact Or.inr h
                        have hbf : (!((seAllowed (p + 1) allow2 allow14).1) && !((seAllowed (p + 1) allow2 allow14).2)) = false := by
                          rcases hor1 with h | h <;> simp [h]
                        rw [hbf] at hchk
                        simp at hchk
                      · by_cases hf1 : e1Flag = 1
                        · rw [hf1] at hchk
                          simp only [hf0, ↓reduceIte] at hchk
                          cases h1res : checkCert fuel (m * p) (sig * (p + 1)) (p + 2) (rem - 1)
                              (seAllowed (p + 1) allow2 allow14).1 (seAllowed (p + 1) allow2 allow14).2 rest1 with
                          | none => simp [h1res] at hchk
                          | some _ =>
                            have hval1' : ValidState (m * p) (sig * (p + 1)) (p + 2) (rem - 1)
                                (seAllowed (p + 1) allow2 allow14).1 (seAllowed (p + 1) allow2 allow14).2 := by
                              simpa [pow_one, hp1_eq] using hval1
                            exact ih (by omega) (by obtain ⟨k, rfl⟩ := hnxt_odd; exact ⟨k + 1, by omega⟩) h1res hval1'
                        · simp [hf0, hf1] at hchk
                    · have he_ge2 : 2 ≤ e := by omega
                      have he_lt : e < eStop := by
                        by_contra! hge
                        have hL := LSimple_le_prodList ht'
                        rw [hlen'] at hL
                        have hpe : p ^ eStop ≤ p ^ e := Nat.pow_le_pow_right hp.pos hge
                        have hle : m * p ^ eStop * LSimple (p + 2) (rem - 1) ≤ m * prodList ((p, e) :: ys') := by
                          simp only [prodList]
                          calc m * p ^ eStop * LSimple (p + 2) (rem - 1)
                              = m * (p ^ eStop * LSimple (p + 2) (rem - 1)) := by ring
                            _ ≤ m * (p ^ e * prodList ys') := Nat.mul_le_mul_left m (Nat.mul_le_mul hpe hL)
                        omega
                      dsimp only at hchk
                      generalize hr1 : (if e1Flag = 0 then
                        if !(seAllowed (p + 1) allow2 allow14).1 && !(seAllowed (p + 1) allow2 allow14).2 then some rest1 else none
                        else if e1Flag = 1 then
                          checkCert fuel (m * p) (sig * (p + 1)) (p + 2) (rem - 1)
                            (seAllowed (p + 1) allow2 allow14).1 (seAllowed (p + 1) allow2 allow14).2 rest1
                        else none) = rAfter1 at hchk
                      cases rAfter1 with
                      | none => simp at hchk
                      | some rest2 =>
                        simp only at hchk
                        have hloop_sound : ∀ steps (k : ℕ) cur out,
                            k ≤ e → e < k + steps →
                            checkLoopE (checkCert fuel) m sig p rem allow2 allow14 steps (p ^ k) (powerSum p k) cur = some out →
                            False := by
                          intro steps
                          induction steps with
                          | zero => intro _ _ _ _ h1 h2; omega
                          | succ s ihs =>
                            intro k cur out hke hek hlp
                            unfold checkLoopE at hlp
                            dsimp only at hlp
                            by_cases hkeq : k = e
                            · subst hkeq
                              rcases hse_eq : seAllowed (powerSum p k) allow2 allow14 with ⟨n2k, n14k⟩
                              have hval_e := hmk_val n2k n14k hse_eq
                              have hor : (n2k || n14k) = true := by
                                rcases hval_e.choose_spec.2.2.2.2.2.2.2.2.2.2 with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
                              rw [hse_eq] at hlp
                              simp only [hor, ↓reduceIte] at hlp
                              cases hc : checkCert fuel (m * p ^ k) (sig * powerSum p k) (p + 2) (rem - 1)
                                  n2k n14k cur with
                              | none => simp [hc] at hlp
                              | some _ =>
                                exact ih (by omega) (by obtain ⟨u, rfl⟩ := hnxt_odd; exact ⟨u + 1, by omega⟩) hc hval_e
                            · split at hlp
                              · simp at hlp
                              · rename_i cur' _
                                have hpow1 : p ^ k * p = p ^ (k + 1) := by rw [pow_succ]
                                have hps1 : powerSum p k * p + 1 = powerSum p (k + 1) := rfl
                                rw [hpow1, hps1] at hlp
                                exact ihs (k + 1) cur' out (by omega) (by omega) hlp
                        have hps2 : 1 + p + p * p = powerSum p 2 := by simp [powerSum]; ring
                        have hp2 : p * p = p ^ 2 := by ring
                        rw [hps2, hp2] at hchk
                        exact hloop_sound (eStop - 2) 2 rest2 rest he_ge2 (by omega) hchk
                  · have hge2 : nxt + 2 ≤ p := by
                      have h1 := Nat.odd_iff.mp hnxt_odd
                      have h2 := Nat.odd_iff.mp hpodd
                      omega
                    have hcopm' : ∀ q, q.Prime → q ∣ m → q < nxt + 2 := fun q hq hd =>
                      lt_of_lt_of_le (hcopm q hq hd) (by omega)
                    exact ih (by omega) (by obtain ⟨k, rfl⟩ := hnxt_odd; exact ⟨k + 1, by omega⟩) hnoP
                      ⟨(p, e) :: ys', ⟨hge2, hp, hpodd, he, ht'⟩, hlen, hB, hdef, hcopm', hsigm, hm_pos, h3, h5, h7, hE⟩
            · simp at hchk
        · simp only at hchk
          split at hchk
          · rename_i hcond
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            obtain ⟨hrem1, h2m⟩ := hcond
            have hprod_gt1 : 1 < prodList ys := by
              cases ys with
              | nil => simp at hlen; omega
              | cons y ys' =>
                obtain ⟨p, e⟩ := y
                have hp1 : 1 < p ^ e := one_lt_pow₀ ht.2.1.one_lt ht.2.2.2.1.ne'
                simp only [prodList]
                exact lt_of_lt_of_le hp1 (Nat.le_mul_of_pos_right _ (prodList_pos ht.2.2.2.2))
            have hm_mem : m ∈ (m * prodList ys).properDivisors :=
              Nat.mem_properDivisors.mpr ⟨dvd_mul_right m _, by simpa using Nat.mul_lt_mul_of_pos_left hprod_gt1 hm_pos⟩
            have hdef_m := hdef m hm_mem
            have hlt_m : ∑ d ∈ m.divisors, d < 2 * m := by
              have h1 : ∑ d ∈ m.properDivisors, d < m := hdef_m
              rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
              omega
            rw [hsigm] at hlt_m
            omega
          · simp at hchk
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h7ge
          simp at hchk

/- ## Certificate data (chunked into <= 800-token lists) and kernel check -/
private def certChunk0 : List ℕ := [4,23,5,0,6,4,29,5,0,6,5,1,5,4,37,5,1,5,4,41,5,0,5,5,1,5,4,47,5,0,4,4,53,5,0,4,4,59,5,0,4,5,1,4,4,67,5,1,4,4,73,5,1,3,4,79,5,0,3,4,83,5,0,3,4,89,5,0,3,4,97,5,1,3,4,101,5,0,3,5,1,3,4,107,5,0,3,5,0,3,4,113,5,0,3,4,127,5,1,2,4,151,1,4,151,1,4,127,5,1,2,4,151,0,2,5,98667780525,31275938747,0,4,151,0,4,107,5,0,3,5,0,3,4,113,5,0,3,4,127,5,1,3,4,151,1,4,151,5,1,2,4,157,1,2,4,309129521229,141130144283,0,2,5,384537476277,12955826419,0,2,5,0,42645830059,1,5,1,2,4,127,5,1,2,4,151,0,2,5,373742496597,506818293587,0,2,5,180516208797,406678168651,0,4,101,5,0,3,5,1,3,4,107,5,0,3,5,0,3,4,113,5,0,3,4,127,5,1,3,4,151,1,4,131,5,0,3,4,151,5,1,2,4,157,5,1,2,1,4,163,1,2,4,0,2522792445,1,2,4,0,5411352850979,0,2,5,0,57943716837,1,4,151,0,4,107,5,0,3,5,0,3,4,113,5,0,3,4,127,5,1,3,4,131,5,0,3,4,151,5,1,2,4,157,5,1,2,4,163,5,1,2,4,181,1,4,181,1,2,4,0,12214630735,1,2,4,0,34504073605,1,2,4,0,145577523099,0,2,3,0,15608840461,3,2,4,0,364672182739,0,2,4,0,2040409032075,0,2,5,0,30293756237,1,4,97,5,1,2,4,103,5,1,2,4,127,5,1,2,4,151,0,2,5,50874890461,356124233227,1,2,5,133141273445,265686998979,0,2,5,0,27700649877,2,4,97,5,1,2,4,103,5,1,2,4,127,5,1,2,4,151,0,2,5,289416346501,241397653667,0,2,5,153279649869,203005622811,0,4,103,5,1,2,4,127,5,1,2,4,151,2,5,0,36708558333,0,2,4,0,771486584707,0,2,4,0,97757658107,0,4,79,5,0,3,4,83,5,0,3,4,89,5,0,3,4,97,5,1,3,4,101,5,0,3,5,1,3,4,107,5,0,3,5,0,3,4,113,5,0,3,4,127,5,1,3,4,131,5,0,3,4,151,5,1,2,4,157,5,1,2,4,163,5,1,2,1,4,181,1,4,163,5,1,2,4,181,1,2,4,324289945405,353155213995,0,4,157,5,1,2,4,163,5,1,2,4,181,1,2,4,65384091391,88872298745,0,2,4,216366231233,93271377735,0,2,5,474863287235,253789006421,0,4,131,5,0,3,4,137,5,0,3,4,151,5,1,2,4,157,5,1,2,4,163,5,1,2,4,181,1,2,4,2692969239,18850784673,1,2,4,276250058921,138433897631,0,2,4,249024922915,16034522101,1,2,4,0,0,0,2,4,76264766141,533853362987,0,2,5,80197233723,180165863837,1,2,5,0,5873256293,1,4,107,5,0,3,5,0,3,4,113,5,0,3,4,127,5,1,3,4,131,5,0,3,4,137,5,0,3,5,0,3,4,151,5,1,2,4,157,5,1,2,4,163,5,1,2,4,181,5,1,2,4,193,1,2,4,0,18860692975,1,2,4,27066425007,189464975049,1,2,4,172308081425,233693457783,0,2,4,50983486107,123000869437,1,2,4,0,0,0,2,4,14938564266053,24743345752547,0,4,131,5,0,3,4,137,5,0,3,5,0,3,4,149,5,0,3,2,4,129435942931,118233383045,0,2,3,0,0,0,2,3,0,0,0,2,3,1106166558500155,931295692129437,0,2,4,10008591663373,10590637176667,0,2,4,0,503774569043,0,2,5,144423583699,96351455941,1,4,101,5,0,3,5,1,3,4,107,5,0,3,5,0,3,4,113,5,0,3,4,127,5,1,3,4,131,5,0,3,4,137,5,0,3,5,0,3,4,151,5,1,2,4,157,5,1,2,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,1,4,211,1,4]
private def certChunk1 : List ℕ := [193,5,1,2,4,211,1,2,3,0,0,0,4,181,5,1,2,4,193,5,1,2,4,211,1,2,3,0,0,0,2,3,0,11093614755,0,2,4,0,26867094145,2,4,157,5,1,2,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,1,2,3,0,556735290633,0,2,3,0,0,0,2,3,0,1040565495455,0,2,3,0,1540819488665,0,2,3,0,1063267616935,0,2,4,0,0,0,2,4,0,978556228213,0,4,131,5,0,3,4,137,5,0,3,5,0,3,4,149,5,0,3,5,1,2,4,157,5,1,2,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,1,2,3,0,1347685551357,0,2,3,0,2130761136177,0,2,3,0,0,0,2,3,0,1934181692343,0,2,3,0,2132645195073,0,2,3,0,809628058879,0,2,3,0,561040645141,0,2,3,0,294863415251451,0,2,3,0,0,0,2,3,0,79346775504651,0,2,4,0,371282004669,0,2,4,0,72082368901,0,4,107,5,0,3,5,0,3,4,113,5,0,3,4,127,5,1,3,4,131,5,0,3,4,137,5,0,3,5,0,3,4,149,5,0,3,5,1,3,4,157,5,1,3,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,1,2,3,0,644668505483,0,2,3,0,108504278149,0,2,3,0,1841090318297,0,2,3,0,0,0,2,3,0,648545482831,0,2,3,0,113818865513,0,2,2,0,803187469527,0,2,2,0,799365467997,0,2,3,0,0,0,2,3,0,0,0,2,3,0,132750789767363,0,2,2,0,136244445861,0,3,149,2,3,0,129879406350651,0,3,161,2,3,0,11319166709555,0,2,4,0,1101044071653,0,4,97,5,1,2,4,103,5,1,2,4,127,5,1,2,4,151,5,1,2,4,157,5,1,2,4,163,2,5,129669540491,196537624013,0,2,4,13115563922247,16901235996401,0,2,4,614676225069,4302733575483,0,2,4,3747153206261,11058890376115,0,2,4,1407447071293,9852129499051,0,2,4,0,1404773987565,0,4,97,5,1,2,4,103,5,1,2,4,127,5,1,2,4,151,2,5,189610484003,89264877557,0,2,4,3954346940765,1269580362123,0,2,4,9595405209573,2791393922883,0,2,4,0,1038975502357,0,4,73,5,1,3,4,79,5,0,3,4,83,5,0,3,4,89,5,0,3,4,97,5,1,3,4,101,5,0,3,5,1,3,4,107,5,0,3,5,0,3,4,113,5,0,3,4,127,5,1,3,4,131,5,0,3,4,137,5,0,3,4,151,5,1,2,4,157,5,1,2,4,163,5,1,2,4,181,1,4,181,1,4,163,5,1,2,4,181,1,2,4,237498732087,253329400705,0,4,157,5,1,2,4,163,5,1,2,4,181,1,2,4,241885749885,337550995819,0,4,163,5,1,2,4,181,5,1,2,4,193,1,2,3,0,3656782129185,0,2,3,5719876457313,13265062447015,0,2,5,0,44232314695,0,2,5,310145180361,290139935615,0,4,131,5,0,3,4,137,5,0,3,5,0,3,4,151,5,1,2,4,157,5,1,2,4,163,5,1,2,4,181,5,1,2,4,193,1,2,4,0,17185593989,1,4,181,5,1,2,4,193,5,1,2,1,2,3,12980341556997,7811036639523,0,2,3,0,86989464247,0,2,4,229654188155,232787391325,0,2,4,95987400425,142877947999,0,2,4,0,1738708393273,0,2,4,20414393249975,22524667827457,0,4,127,2,5,103987060785,27298492759,0,4,151,2,5,0,40137816751,0,4,107,5,0,3,5,0,3,4,113,5,0,3,4,127,5,1,3,4,131,5,0,3,4,137,5,0,3,5,0,3,4,151,5,1,2,4,157,5,1,2,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,1,2,4,170016255879,92890614961,0,4,193,5,1,2,4,211,1,2,3,0,1423569233293,0,2,4,193379076493,194216674011,0,2,4,53088408499,148215171557,1,2,4,146121253713,163168761655,0,2]
private def certChunk2 : List ℕ := [4,0,201508281889,0,2,4,11091964026191,4289571433769,0,2,3,90100287417,87746213391,0,2,4,5803156433831,4190326534545,0,2,4,0,1326689500793,0,2,5,101646406393,151220999375,1,4,101,5,0,3,5,1,3,4,107,5,0,3,5,0,3,4,113,5,0,3,4,127,5,1,3,4,131,5,0,3,4,137,5,0,3,5,0,3,4,151,5,1,2,4,157,5,1,2,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,1,4,211,1,4,193,5,1,2,4,211,5,1,2,4,223,1,2,3,0,2821027090905,0,2,3,0,0,0,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,1,2,3,0,1866047047087,0,2,3,0,0,0,2,3,0,2064616059241,0,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,1,2,3,0,2163192248157,0,2,3,0,1232359572497,0,2,3,0,0,0,2,3,0,1257838148311,0,2,3,0,1382718486305,0,4,157,5,1,2,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,1,2,3,0,2844356093023,0,2,3,0,2814431835547,0,2,3,0,0,0,2,3,0,1860709357917,0,2,3,0,2106832614731,0,2,3,0,1653128565621,0,2,4,0,1489015750823,0,2,4,0,2131096049631,0,4,131,5,0,3,4,137,5,0,3,5,0,3,4,149,5,0,3,5,1,3,4,157,5,1,2,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,1,2,3,0,183225498425,0,2,3,0,293283546999,0,2,3,0,2381660547859,0,2,3,0,0,0,2,3,0,537535487141,0,2,3,0,1857066005059,0,2,3,0,555151262845,0,2,2,0,241447088319,0,2,3,0,11346187108721,0,2,3,0,199954364902361,0,2,3,0,129915727239329,0,2,4,0,982581292215,0,2,4,0,1085709520143,0,4,107,5,0,3,5,0,3,4,113,5,0,3,4,127,5,1,3,4,131,5,0,3,4,137,5,0,3,5,0,3,4,149,5,0,3,5,1,3,4,157,5,1,3,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,1,2,3,0,1385243152863,0,2,3,0,2284847975457,0,2,3,0,1027239043599,0,2,3,0,37543237131,0,2,3,0,0,0,2,3,0,278028052077,0,2,3,0,838709247163,0,2,2,0,183475324933,0,2,2,0,162318237335,0,2,3,0,0,0,3,143,2,3,0,89179374998977,0,3,149,2,3,0,55753064522185,0,3,153,2,2,0,357277650031,0,3,183,2,3,0,69526469066545,0,3,201,2,3,0,36786921297177,0,2,4,0,1122166670127,0,4,97,5,1,2,4,103,5,1,2,4,127,5,1,2,4,151,2,5,161840709409,43737604583,0,2,4,8752187465823,5500967363225,0,2,4,225745289015,1580217023105,0,2,4,0,202560722759,0,2,5,77995452137,166758350943,1,4,79,5,0,3,4,83,5,0,3,4,89,5,0,3,4,97,5,1,3,4,101,5,0,3,5,1,3,4,107,5,0,3,5,0,3,4,113,5,0,3,4,127,5,1,3,4,131,5,0,3,4,137,5,0,3,5,0,3,4,149,5,0,3,5,1,3,4,157,5,1,2,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,1,2,4,0,11560156705,2,2,4,91579891379,1193662181,0,2,4,63422633673,53600190335,1,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,1,2,3,0,59112259667,0,2,3,0,2762031327037,0,2,3,0,346453150577,0,2,3,0,334580818915,0,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2]
private def certChunk3 : List ℕ := [4,271,5,1,2,1,2,3,19306211462125,506104386427,0,2,3,2167967206931,15175770448517,0,2,3,0,159265783403,0,2,3,6374355761841,9641172097751,0,2,3,12194893301155,5340812806005,0,2,3,0,1006621054081,0,2,4,122399444701,61994530827,1,4,157,5,1,3,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,1,2,3,15104459857187,20705559120885,0,2,3,18567889747249,5189367688279,0,2,3,6051977381071,5356270281129,0,2,3,0,2350914278919,0,2,3,3437235518021,7850720663523,0,2,3,8761506729887,1996093812057,0,2,3,0,1165264741461,0,2,3,5500192667797,882081893395,0,2,3,1366184965803,9563294760621,0,2,4,0,2568215987511,0,2,4,0,0,0,2,4,12410302692993,17279694755207,0,2,3,59973496311,33480540609,2,2,4,2208828788905,2500499266719,0,2,4,0,1408831750967,0,4,107,5,0,3,5,0,3,4,113,5,0,3,4,127,5,1,3,4,131,5,0,3,4,137,5,0,3,5,0,3,4,149,5,0,3,5,1,3,4,157,5,1,3,4,163,5,1,3,4,167,5,0,3,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,1,2,3,480269940703,3361889584921,0,2,3,16296958843725,9865133326107,0,2,3,9962399851527,4027835759665,0,2,3,0,942712519283,0,2,3,3131146341789,7060265197387,0,2,3,3787099658259,11965834733701,0,2,3,10663539719297,3494945269639,0,2,3,5326624155007,11965399189113,0,2,3,0,148269422647,0,2,3,6347775840213,70417510099,0,2,3,4173280104783,8914331973929,0,2,3,0,608139845349,0,3,199,0,3,205,2,3,1130320496421,7912243474947,0,3,215,2,3,6595726519323,4840403367101,0,3,227,2,3,4971658730185,2993450580863,0,3,233,0,3,271,0,3,297,0,3,315,2,3,4517188529137,4834500309911,0,3,467,0,3,611,0,2,4,7569332026673,1157218489431,0,4,101,5,0,3,5,1,3,4,107,5,0,3,5,0,3,4,113,5,0,3,4,127,5,1,3,4,131,5,0,3,4,137,5,0,3,5,0,3,4,149,5,0,3,5,1,3,4,157,5,1,3,4,163,5,1,3,4,167,5,0,3,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,1,2,3,0,1811123514307,0,2,3,0,409388527953,0,2,3,0,2223646986607,0,2,3,0,943785985277,0,2,3,0,1922322210583,0,2,3,0,1822482095717,0,2,3,0,94613707341,0,2,3,0,835037149283,0,2,3,0,627591875825,0,2,3,0,408993318159,0,2,3,0,1550433441217,0,2,3,0,516742239493,0,2,3,0,0,0,3,203,2,3,0,986889772291,0,3,227,0,3,233,2,3,0,1123091119957,0,3,245,2,3,0,1051088220139,0,3,261,2,3,0,566294768313,0,3,271,0,3,323,0,3,361,0,3,387,2,3,0,456378514785,0,3,647,0,3,959,0,3,1297,0,3,2069,0,3,107,2,4,4824305039385,1531373381807,0,3,117,2,4,837407883681,5861855185767,0,4,67,5,1,4,4,73,5,1,4,4,79,5,0,3,4,83,5,0,3,4,89,5,0,3,4,97,5,1,3,4,101,5,0,3,5,1,3,4,107,5,0,3,5,0,3,4,113,5,0,3,4,127,5,1,3,4,131,5,0,3,4,137,5,0,3,5,0,3,4,151,5,1,2,4,157,5,1,2,4,163,5,1,2,4,181,1,4,181,5,1,2,4,193,1,4,193,1,4,163,5,1,2,4,181,5,1,2,4,193,1,2,4,0,44798434825,0,2,4,68067730249,155268130559,0,4,157,5,1,2,4,163,5,1,2,4,181,5,1]
private def certChunk4 : List ℕ := [2,4,193,1,2,4,0,11288069187,1,2,4,95894814211,53247128085,0,2,4,183520356541,93830077739,0,2,5,0,53186544185,0,2,5,43873646519,307115525633,0,4,131,5,0,3,4,137,5,0,3,5,0,3,4,151,5,1,2,4,157,5,1,2,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,1,2,4,113865962833,181425206583,0,2,4,0,245144059,1,2,4,145647438267,238879556637,0,2,4,213266381573,239377915171,0,2,4,98924269463,210115489057,0,2,4,0,2585099221319,0,2,4,21987062288585,16716103939455,0,2,5,301866874447,196691158057,0,4,151,2,5,0,15838381777,1,4,107,5,0,3,5,0,3,4,113,5,0,3,4,127,5,1,3,4,131,5,0,3,4,137,5,0,3,5,0,3,4,151,5,1,2,4,157,5,1,2,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,1,2,4,151613357251,241370360149,0,4,211,5,1,2,4,223,1,2,3,23737489676931,7097338460565,0,2,4,0,16473430323,2,2,4,54528720627,170274322597,1,2,4,1005126605,7035886235,1,4,157,5,1,2,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,1,2,3,0,2145054757335,0,2,3,8095256346293,15124021966579,0,2,3,10246317308911,14700887270281,0,2,3,0,960391439301,0,2,3,15766353748997,13953891105827,0,2,3,13956253484859,4810405786269,0,2,4,0,810578050143,0,2,4,19834352758833,5076970533207,0,4,131,5,0,3,4,137,5,0,3,5,0,3,4,149,5,0,3,5,1,3,4,157,5,1,2,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,1,2,3,856216095543,5993512668801,0,2,3,0,672875434415,0,2,3,6181821784509,8289365158955,0,2,3,6928510757255,479925707441,0,2,3,0,1608507641165,0,2,3,12080053716877,3372514850011,0,2,3,4538962417075,5700212398053,0,2,2,2883379181905,1371832783159,0,2,3,0,0,0,2,3,0,10260740928545,0,2,3,997062881470287,1272197555737385,0,2,4,9860798651865,2591189176559,0,2,4,0,432917059591,0,2,5,6958907271,48712350897,1,4,101,5,0,3,5,1,3,4,107,5,0,3,5,0,3,4,113,5,0,3,4,127,5,1,3,4,131,5,0,3,4,137,5,0,3,5,0,3,4,149,5,0,3,5,1,2,4,157,5,1,2,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,1,2,4,0,15070124563,2,4,211,5,1,2,4,223,5,1,2,4,241,1,2,3,0,0,0,2,3,0,0,0,2,4,0,2633524645,3,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,1,2,3,0,2108817229853,0,2,3,0,1159360849873,0,2,3,0,0,0,2,3,0,105041423639,0,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,1,2,3,0,2351264734541,0,2,3,0,2005686196515,0,2,3,0,1087669198447,0,2,3,0,0,0,2,3,0,816803165865,0,2,3,0,587718832991,0,4,157,5,1,2,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,1,2,3,0,2890258073519,0,2,3,0,1832058011937,0,2,3,0,2428821022181,0,2,3,0,0,0,2,3,0,262738450211,0,2,3,0,481582456373,0,2,3,0,703792175371,0,2,4,0,739860549233,0,2,4,0,2242785521881,0,2,4,0,2800955418017,0,4,131,5,0,3,4,137,5,0,3,5,0,3,4,149,5,0,3,5,1,3,4,157,5,1,2,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,1,2,3,0,2275061799751,0,2,3,0,2086445455881,0,2,3,0,739423476845,0,2,3,0,0,0,2,3,0,454647064539,0]
private def certChunk5 : List ℕ := [2,3,0,364621057341,0,2,3,0,1380010990595,0,2,2,0,561597785281,0,2,3,0,67993333522703,0,2,3,0,114678976658087,0,3,141,2,3,0,42037512716767,0,2,4,0,245690794185,0,2,4,0,1499022974065,0,4,107,5,0,3,5,0,3,4,113,5,0,3,4,127,5,1,3,4,131,5,0,3,4,137,5,0,3,5,0,3,4,149,5,0,3,5,1,3,4,157,5,1,3,4,163,5,1,3,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,1,2,3,0,361074871357,0,2,3,0,322829647731,0,2,3,0,746560689057,0,2,3,0,1800489094751,0,2,3,0,1447904689009,0,2,3,0,771694599541,0,2,3,0,0,0,2,3,0,1578666742291,0,2,3,0,612059344581,0,2,2,0,535550446715,0,3,159,2,2,0,305225626345,0,3,161,2,3,0,0,0,3,179,2,3,0,75393917744319,0,3,191,2,3,0,55212545584311,0,3,197,2,3,0,1048469487889,0,3,247,0,3,283,0,2,4,0,1298731975249,0,2,5,82708516703,181741167513,1,4,97,5,1,2,4,103,5,1,2,4,127,5,1,2,4,151,5,1,2,4,157,2,5,105688097687,48316434721,0,2,4,8821907568897,9199334051591,0,2,4,1929682293993,2443772072543,0,2,4,1076879640913,7538157486391,0,2,4,0,645660711105,0,4,79,5,0,3,4,83,5,0,3,4,89,5,0,3,4,97,5,1,3,4,101,5,0,3,5,1,3,4,107,5,0,3,5,0,3,4,113,5,0,3,4,127,5,1,3,4,131,5,0,3,4,137,5,0,3,5,0,3,4,149,5,0,3,5,1,3,4,157,5,1,3,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,1,2,4,86914199655,164423115473,0,4,241,5,1,2,4,271,1,2,3,0,2160890982991,0,2,4,190880577741,169350344091,0,2,4,100716427191,171142684161,0,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,1,2,3,0,3182420801255,0,2,3,0,2596039706921,0,2,3,0,2562077064915,0,2,3,0,2399852082989,0,2,3,0,903530027331,0,2,3,0,1686691342095,0,2,3,0,57970574237,0,2,4,113085292445,39405825355,1,2,4,125318060451,7619986293,1,4,157,5,1,3,4,163,2,4,8666406561,60664845927,1,2,2,4678083968213,5209050610131,0,2,4,0,2695366953033,0,2,4,0,0,0,2,4,13555490154495,15573535972345,0,4,131,5,0,3,4,137,5,0,3,5,0,3,4,149,5,0,3,5,1,3,4,157,5,1,3,4,163,5,1,3,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,1,2,3,11437466665145,689581245711,0,2,3,18471547071995,12355275260381,0,2,3,17793212404945,13947354206647,0,2,3,0,1188764357189,0,2,3,3515948878891,7938681607469,0,2,3,15063615520165,7521019244419,0,2,3,5499154649575,6557144038737,0,2,3,12711690361881,3738386367663,0,2,3,0,1528085754913,0,2,3,12104515444915,10055531308261,0,2,3,1118982282441,7832875977087,0,2,3,0,1165852545059,0,3,189,2,3,6960139928035,580741303605,0,3,199,2,3,858039819485,6006278736395,0,3,209,2,3,5294038307039,1364042757657,0,3,215,0,3,245,0,3,267,0,2,4,9800409181655,9514574576865,0,2,4,0,249171399241,0,4,107,5,0,3,5,0,3,4,113,5,0,3,4,127,5,1,3,4,131,5,0,3,4,137,5,0,3,5,0,3,4,149,5,0,3,5,1,3,4,157,5,1,3,4,163,5,1,3,4,167,5,0,3,4,173,5,0,3,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223]
private def certChunk6 : List ℕ := [5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,1,2,3,3672351967733,6721891182003,0,2,3,17790985135629,17498250480219,0,2,3,6995446129567,13860973590873,0,2,3,9189877640609,15961413312359,0,2,3,7909035216179,7854115101797,0,2,3,11346256577913,4534904161871,0,2,3,0,1246316936461,0,2,3,136607703779,956253926453,0,2,3,1529924996973,10709474978811,0,2,3,782645497343,5478518481401,0,2,3,9207963619329,6738828660743,0,2,3,0,1246910540105,0,2,3,3105804217515,1515858720941,0,3,227,2,3,3605047831601,6727761540439,0,3,247,2,3,0,940131526043,0,3,265,0,3,281,0,3,289,2,3,5912006409563,2270101335421,0,3,309,2,3,2645214244709,3443321473987,0,3,335,2,3,219382703031,1535678921217,0,3,351,0,3,443,0,3,521,0,3,575,2,3,4596651914895,1648607477225,0,3,1441,0,3,5177,0,3,109,2,4,1721641308495,2600481649961,0,3,111,4,113,5,0,3,4,127,5,1,3,4,131,5,0,3,4,137,5,0,3,5,0,3,4,149,5,0,3,5,1,3,4,157,5,1,3,4,163,5,1,3,4,167,5,0,3,4,173,5,0,3,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,1,2,3,0,1399010785201,0,2,3,0,2301578264845,0,2,3,0,2331314427173,0,2,3,0,1250145870781,0,2,3,0,1052205359,0,2,3,0,1506970965009,0,2,3,0,1715282459523,0,2,3,0,120753187433,0,2,3,0,432959555099,0,2,3,0,330544610867,0,2,3,0,259213463325,0,2,3,0,747509814671,0,2,3,0,335821564017,0,2,3,0,599272428735,0,3,235,2,3,0,188195491707,0,3,263,2,3,0,0,0,3,289,2,3,0,421459051133,0,3,313,0,3,335,0,3,349,2,3,0,704519265579,0,3,379,2,3,0,370632502165,0,3,419,2,3,0,776836819911,0,3,445,0,3,603,0,3,755,0,3,875,2,3,0,345232014623,0,3,10073,0,3,127,2,4,6258683908711,7068080790737,0,3,141,2,4,4072300275935,2920592715289,0,4,73,5,1,4,4,79,5,0,3,4,83,5,0,3,4,89,5,0,3,4,97,5,1,3,4,101,5,0,3,5,1,3,4,107,5,0,3,5,0,3,4,113,5,0,3,4,127,5,1,3,4,131,5,0,3,4,137,5,0,3,5,0,3,4,149,5,0,3,5,1,3,4,157,5,1,3,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,1,2,4,175231003467,80231984909,0,2,4,16433085109,115031595763,1,2,4,0,12165364381,3,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,1,2,3,24236592684581,17402728682243,0,2,3,1707828316939,11954798218573,0,2,3,2639146000553,18474022003871,0,2,3,4328320594263,8675399285089,0,2,3,0,2538531893455,0,2,4,86190008485,112744696963,1,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,1,2,3,0,954933109839,0,2,3,0,459529701133,0,2,3,0,359413960245,0,2,3,0,2894048150011,0,2,3,0,1981599294457,0,2,3,0,121225776647,0,2,3,0,977977985865,0,2,3,0,333526098605,0,2,3,0,793871422295,0,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4]
private def certChunk7 : List ℕ := [277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,1,2,3,16324643028645,22480776754819,0,2,3,10450345481487,8041119855465,0,2,3,0,1399271880987,0,2,3,5137541913205,16332635453747,0,2,3,9962477781435,12091035593757,0,2,3,4204017978681,10627411205263,0,2,3,12961543365831,7095271498097,0,2,3,0,1265524853695,0,2,3,11851572499693,9693516599931,0,2,3,10934863875607,9497380930209,0,2,3,0,711409022845,0,4,163,2,4,119644226665,38411779807,1,4,157,5,1,3,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,1,2,3,5394647117683,16109339462693,0,2,3,5104575350857,14463213255167,0,2,3,4886446350459,14089438733149,0,2,3,0,2060174416503,0,2,3,16212250672217,4322925192815,0,2,3,7678362404759,320250557729,0,2,3,5661721300333,4781943905787,0,2,3,3176124591251,6729700341765,0,2,3,0,38129651947,0,2,3,13148454812209,10551437711191,0,2,3,1665095523363,11655668663541,0,2,3,0,1024552881153,0,3,189,2,3,9137929981761,927819590343,0,3,197,2,3,5157001814783,5733296043257,0,2,4,0,1392511667035,0,2,4,0,1777821630931,0,2,4,2502641437053,2941698525803,0,4,131,5,0,3,4,137,5,0,3,5,0,3,4,149,5,0,3,5,1,3,4,157,5,1,3,4,163,5,1,3,4,167,5,0,3,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,1,2,3,18706746060367,9888962266153,0,2,3,15504665924885,9269203948435,0,2,3,14903091861675,13150315195565,0,2,3,13772884497777,6857289586199,0,2,3,7860618842355,4205757445797,0,2,3,0,927392484175,0,2,3,11276137654273,2327469185031,0,2,3,7926350953839,10492215602697,0,2,3,12941990735669,2551564126835,0,2,3,6840992291531,8721038343053,0,2,3,0,1169312954083,0,2,3,1781748742553,1035364569903,0,3,199,2,3,5147318277339,4633764745725,0,3,215,2,3,0,1267178594281,0,3,239,0,3,245,2,3,907109340457,6349765383199,0,3,261,2,3,4889910552343,134534107553,0,3,279,2,3,1653720274973,3376017172683,0,3,289,0,3,349,0,3,395,0,2,4,3441589531397,2372187804963,0,3,117,2,4,0,872020461915,0,3,119,4,127,5,1,3,4,131,5,0,3,4,137,5,0,3,5,0,3,4,149,5,0,3,5,1,3,4,157,5,1,3,4,163,5,1,3,4,167,5,0,3,4,173,5,0,3,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,1,2,3,1535990769981,10751935389867,0,2,3,2829693488187,19807854417309,0,2,3,0,823235755477,0,2,3,12456162351511,13204097332001,0,2,3,7592895203935,814417660057,0,2,3,3170810600103,5802368137873,0,2,3,6311935733853,11922926441099,0,2,3,9999844434787,10737547950005,0,2,3,625654021913,4379578153391,0,2,3,9178277455595,9194486534253,0,2,3,0,905826729895,0,2,3,11291191097385,4347980646687,0,2,3,891304232647,6239129628529,0,2,3,1444143030141,10109001210987,0,2,3,3951210609283,6443607595413,0,3,257,2,3,0,761930578523,0,3,275,2,3,7075629681025,3067096466055,0,3,313,2,3,6473705801491,2798542532997,0,3,349,2,3,0,800696511569,0,3,389,0,3,423,0,3,443,2,3,3314217710481,1633998350583,0,3,495,2,3,3557017531055,4122579739337,0,3,565,2,3,1446939716773,3466057906307,0,3,611,0,3,955,0,3,1409,0,3,1889,0,3,125,2,4,7689769917805,1720131804667,0,3,129,4,131,5,0,3,4,137,5,0,3,5,0,3,4,149,5,0,3,5,1,3,4,157,5]
private def certChunk8 : List ℕ := [1,3,4,163,5,1,3,4,167,5,0,3,4,173,5,0,3,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,1,2,3,0,0,0,2,3,0,1223700949997,0,2,3,0,898157141515,0,2,3,0,2113351813523,0,2,3,0,2274865628071,0,2,3,0,1089604357103,0,2,3,0,437920652215,0,2,3,0,940047798541,0,2,3,0,1233068410547,0,2,3,0,475768263177,0,2,3,0,927814735291,0,2,3,0,9015930321,0,2,3,0,315272725017,0,2,3,0,875349463,0,2,3,0,639020867117,0,3,275,2,3,0,503798217683,0,3,303,2,3,0,1085193802685,0,3,329,2,3,0,1110557125105,0,3,383,2,3,0,0,0,3,441,2,3,0,206520936439,0,3,505,0,3,565,0,3,603,2,3,0,934130326273,0,3,701,2,3,0,769287358271,0,3,849,2,3,0,892074978517,0,3,959,0,3,2211,0,3,8645,0,3,149,2,4,709706167477,4967943172339,0,3,169,2,4,5288458070045,1752693786827,0,3,227,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,5,1,2,4,541,5,1,2,4,547,5,1,2,4,571,5,1,2,4,577,5,1,2,4,601,5,1,2,4,607,5,1,2,4,613,5,1,2,4,631,5,1,2,4,643,2,4,60440877885,48825147051,2,2,3,11697580775659,3038748487277,0,2,3,15463549545465,12496408126415,0,2,3,17758588686307,10534777368373,0,2,3,0,2544765419683,0,2,3,4657070457341,14572588457451,0,2,3,1500099360999,10500695526993,0,2,3,16315130381087,11658399176153,0,2,3,4715615818657,16105188981095,0,2,3,12469399534807,5572145482209,0,2,3,0,0,0,2,3,6121278292275,13906097522789,0,2,3,4563741472725,3377600784083,0,3,471,2,3,0,61193077019,0,3,487,2,3,11381767221177,703299939855,0,3,523,2,3,1264500796529,8851505575703,0,3,571,2,3,8179219751337,10596667157407,0,3,587,2,3,10320896110611,3382249115781,0,3,683,2,3,6658767454253,4444633055547,0,3,709,2,3,5149569194135,4983321512993,0,3,807,2,3,5749423951397,1073316520707,0,3,851,2,3,0,305135021225,0,3,1109,0,3,1213,0,3,1341,0,3,3471,0,4,67,5,1,2,4,73,5,1,2,4,97,0,2,5,919569089407,6436983625849,0,2,5,687904497661,4815331483627,0,5,1,3,4,67,5,1,3,4,73,5,1,3,4,97,5,1,2,4,103,5,1,2,4,127,5,1,2,4,151,5,1,2,4,157,5,1,2,4,163,0,2,5,205936561703,99238411025,0,2,5,58196540365,192151876251,0,4,151,2,5,88281719957,74248486931,0,4,127,5,1,2,4,151,5,1,2,4,157,5,1,2,4,163,5,1,2,4,181,0,2,4,6407760652671,8628742865529,0,2,4,9259211801665,6647390039495,0,2,4,1291908452779,9043359169453,0,2,4,5464486978979,553242527605,0,4,103,5,1,2,4,127,5,1,2,4,151,5,1,2,4,157,5,1,2,4,163,5,1,2,4,181,5,1,2,0,2,4,0,153996935033,0,2,4,0,1178583490831,0,2,4,0,104810513585,0,2,4,0,518962082939,0,2,4,0,495908889843,0,2,4,0,107988302571,0,4,97,5,1,2,4,103,5,1,2,4,127,5,1,2,4,151,5,1,2,4,157,5,1,2,4,163,5,1,2,4,181,2,5,96637791379,47784181765,1,2,4,557277113169,3900939792183,0,2,4,7554123266799,3213114594441,0,2,4,6681583126373,6954659218371,0,2,4,4683687057901,5962114135419,0,3,115,2,4,2670286546677,2346316521651,0,3,123]
private def certChunk9 : List ℕ := [2,4,0,328875487781,0,4,73,5,1,3,4,79,5,0,3,4,97,5,1,2,4,103,5,1,2,4,127,5,1,2,4,151,2,5,73338019129,31944238223,3,2,4,6144582256199,6038874205169,0,3,133,2,4,4151223120223,4024623266201,0,3,145,2,4,0,520463493871,0,3,279,0,4,67,5,1,3,4,73,5,1,3,4,79,5,0,3,4,97,5,1,2,4,103,5,1,2,4,127,5,1,2,4,151,5,1,2,4,157,5,1,2,4,163,5,1,2,4,181,5,1,2,4,193,2,5,20803284295,57834291441,1,2,4,0,375240322253,0,2,4,5018086554381,6331912731995,0,2,4,3685580356147,4993140919141,0,2,4,4291319124689,3351469491127,0,2,4,949249499961,1026269787791,0,3,165,2,4,2922798552097,2199540550887,0,3,183,2,4,0,466690866833,0,3,465,0,3,1059,0,4,59,5,0,3,5,1,3,4,67,5,1,3,4,73,5,1,3,4,97,5,1,2,4,103,5,1,2,4,127,5,1,2,4,151,5,1,2,4,157,5,1,2,4,163,5,1,2,4,181,0,4,181,0,4,163,5,1,2,4,181,0,2,4,0,1860939703963,0,4,157,5,1,2,4,163,5,1,2,2,5,0,6363187323,1,2,4,0,881550827081,0,2,4,0,912232224247,0,4,151,5,1,2,4,157,5,1,2,4,163,2,5,0,3959904499,4,2,4,0,1279138669263,0,2,4,0,562612804101,0,4,127,5,1,2,4,151,5,1,2,4,157,5,1,2,4,163,5,1,2,4,181,5,1,2,2,5,0,2253135595,2,2,4,0,400333718815,0,2,4,0,240330536217,0,2,4,0,290683314983,0,2,4,0,955332475597,0,2,4,0,646759832469,0,4,103,5,1,2,4,127,5,1,2,4,151,5,1,2,4,157,5,1,2,4,163,5,1,2,4,181,5,1,2,2,5,0,2287969197,3,2,4,0,1289221703193,0,2,4,0,251048639343,0,2,4,0,1048448750161,0,2,4,0,922932942427,0,2,4,0,441599240659,0,2,4,0,105057911499,0,4,79,5,0,3,4,97,5,1,2,4,103,5,1,2,4,127,5,1,2,4,151,5,1,2,4,157,5,1,2,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,0,2,4,0,1043628907109,0,2,4,0,62507742641,0,2,4,0,804620327575,0,2,4,0,26428064041,0,2,4,0,495228791459,0,2,4,0,751961196379,0,3,147,2,4,0,293144096147,0,3,161,2,4,0,41527637061,0,4,73,5,1,3,4,79,5,0,3,4,97,5,1,2,4,103,5,1,2,4,127,5,1,2,4,151,5,1,2,4,157,5,1,2,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,0,2,4,0,451379303343,0,2,4,0,116085937043,0,2,4,0,278189128005,0,2,4,0,92817558011,0,2,4,0,629367738217,0,3,135,2,4,0,494353797521,0,3,179,2,4,0,568945107001,0,3,201,2,4,0,426083094863,0,3,607,0,3,73,5,1,3,4,79,5,0,3,4,83,5,0,3,4,97,5,1,2,4,103,5,1,2,4,127,5,1,2,4,151,5,1,2,4,157,5,1,2,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,0,2,4,0,632052675025,0,2,4,0,470541395949,0,2,4,0,218491022139,0,2,4,0,294268463493,0,2,4,0,632588648215,0,3,169,2,4,0,524103753967,0,3,241,2,4,0,515882305095,0,3,283,0,3,593,0,3,4937,0,3,77,2,5,0,10151840533,0,4,53,5,0,3,4,59,5,0,3,4,67,5,1,3,4,73,5,1,3,4,79,5,0,3,4,97,5,1,2,4,103,5,1,2,4,127,5,1,2,4,151,5,1,2,4,157,5,1,2,4,163,5,1,2,4,181,0,2,5,130636292945,26383124279,1,2,5,111726589679,69102355593,1,4,157,5,1,2,4,163,5,1,2,4,181,2,5,68697558885,69337848771,0,2,4,5473381677143,4566976539233,0,2,4,3176586832745]
private def certChunk10 : List ℕ := [561401155551,0,4,151,5,1,2,4,157,5,1,2,4,163,5,1,2,4,181,2,5,57859166701,58449902971,0,2,4,8405069904943,1998950049097,0,2,4,2025304526225,5050939399927,0,2,4,6802376265243,3718493758141,0,4,127,5,1,2,4,151,5,1,2,4,157,5,1,2,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,2,5,16314023669,20337010867,0,2,4,7752140527413,8742323606131,0,2,4,0,51450780871,0,2,4,5943296275335,3120000452785,0,2,4,182445644857,1277119513999,0,2,4,263043592787,1841305149509,0,2,4,250671224459,1754698571213,0,4,103,5,1,2,4,127,5,1,2,4,151,5,1,2,4,157,5,1,2,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,0,2,4,0,0,0,2,4,0,925751907761,0,2,4,0,363435015831,0,2,4,0,302076670249,0,2,4,0,273663954595,0,2,4,0,791388388187,0,3,131,2,4,0,512091627923,0,4,79,5,0,3,4,83,5,0,3,4,97,5,1,2,4,103,5,1,2,4,127,5,1,2,4,151,5,1,2,4,157,5,1,2,4,163,5,1,2,4,181,2,5,11842115067,16108983773,3,2,4,3870372477641,5186857827199,0,2,4,2253777869175,5224285256257,0,2,4,4608742411837,1806862189483,0,3,163,2,4,2679940074629,1662410168227,0,3,231,2,4,767827718477,1901931301147,0,3,267,0,3,531,0,3,79,5,0,3,4,83,5,0,3,4,97,5,1,2,4,103,5,1,2,4,127,5,1,2,4,151,5,1,2,4,157,5,1,2,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,0,2,4,1654926245419,5079183680301,0,2,4,4114331820209,4988469773527,0,2,4,0,223389990683,0,2,4,357619992283,2503339945981,0,2,4,114467978725,801275851075,0,3,161,2,4,1211090672439,3813457321601,0,3,203,2,4,1940588927503,1800937518697,0,3,319,0,3,393,0,3,1473,0,3,95,2,5,1227706739979,2202363541325,0,3,117,0,4,47,5,0,4,4,53,5,0,4,4,59,5,0,4,5,1,4,4,67,5,1,4,4,73,5,1,4,4,79,5,0,3,4,83,5,0,3,4,89,5,0,3,4,97,5,1,3,4,101,5,0,3,5,1,3,4,107,5,0,3,5,0,3,4,113,5,0,3,4,127,5,1,3,4,131,5,0,3,4,137,5,0,3,5,0,3,4,151,5,1,2,4,157,5,1,2,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,1,4,241,1,4,223,5,1,2,4,241,1,2,4,0,49633285291,0,4,211,5,1,2,4,223,5,1,2,4,241,1,2,4,0,27847042097,1,2,4,130415883747,189290019125,0,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,1,2,4,0,27117672653,1,2,4,0,9919489857,1,2,4,0,27651894355,1,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,1,2,4,341074079107,292662722197,0,2,4,0,27414603099,1,2,4,247714724481,204700604807,0,2,4,105328855571,177519576709,0,2,4,0,32165875025,1,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,1,2,4,144335702333,1242534059,0,2,4,0,24180475749,1,2,4,139864524735,95040247353,0,2,4,73155711149,242438694075,0,2,4,0,5140830447,2,2,4,216320668079,146528885705,0,4,157,5,1,2,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,1,2,4,292553350399,106299755257,0,2,4,0,18735541175,1,4,223,5,1,2,4,241,5,1,2,4,271,1,2,3,607169771429,4250188400003,0,2,3,0,2261848636173,0,2,4,156603052239,58575918505,1,2,4,0,27663382885,2,2,4,127459705253,15033125763,1,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1]
private def certChunk11 : List ℕ := [2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,1,2,3,8478473140609,29348521710215,0,2,3,587978740719,4115851185033,0,2,3,21145168678581,4350424508147,0,2,3,20751144090443,17437740211981,0,2,3,0,2687136594787,0,2,3,18957409677081,20727087139247,0,2,3,6595333426523,5180338822525,0,2,3,0,1133740313961,0,2,3,11879123362473,13856263467679,0,2,5,0,11953534783,0,2,5,276121499473,107294061367,0,4,131,5,0,3,4,137,5,0,3,5,0,3,4,149,5,0,3,5,1,3,4,157,5,1,2,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,1,2,4,249539981591,111770441633,0,2,4,0,8107523727,2,2,4,186589867613,112527148171,0,2,4,52997712231,152532312529,1,2,4,0,8022924269,3,2,4,99835207213,144834990907,0,2,4,68205422355,121609458053,1,2,3,55479135345,46037923607,1,2,4,0,453827902105,0,2,4,0,2368355488065,0,2,4,14311949232175,2820634761545,0,2,5,71934110201,50202285519,1,4,151,2,5,0,27473553383,2,4,107,5,0,3,5,0,3,4,113,5,0,3,4,127,5,1,3,4,131,5,0,3,4,137,5,0,3,5,0,3,4,149,5,0,3,5,1,3,4,157,5,1,3,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,1,2,4,210583432493,174915894331,0,2,4,244051908483,182298256533,0,2,4,97600943441,185497122103,0,2,4,121663212719,187419908297,0,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,1,2,3,0,3307329877333,0,2,3,0,3156024788767,0,2,3,0,1371345970557,0,2,3,0,82346501157,0,2,3,0,3052947686667,0,2,3,0,2006176980649,0,2,3,0,2602130674519,0,2,4,109692943589,185969666627,0,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,1,2,3,644316312015,4510214184105,0,2,3,26934997812253,11762968239307,0,2,3,10171112243319,15465302606657,0,2,3,0,845510094243,0,2,3,4103231314797,3518757421051,0,2,3,11241168889155,4674024735957,0,2,3,16000705087633,15449296108535,0,2,3,12126420842863,20455355568649,0,2,3,0,602072905639,0,2,3,10683460198693,18341770356739,0,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,1,2,3,0,3872975570021,0,2,3,0,2889987012287,0,2,3,0,3694725222813,0,2,3,0,654247910711,0,2,3,0,2340904570671,0,2,3,0,1338773266529,0,2,3,0,1839250197947,0,2,3,0,1784528144453,0,2,3,0,782713179307,0,2,3,0,1420902674967,0,2,3,0,2125433413941,0,2,4,114469365045,51061703795,1,4,163,2,4,90359493131,54295141965,1,4,157,5,1,3,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,1,2,3,18734248046013,20443292123179,0,2,3,9617848410517,15314298006291,0,2,3,9769783473399,17212238754497,0,2,3,16336659164745,20348076114943,0,2,3,17400805364651,6380953274797,0,2,3,21154373153761,17080548715303,0,2,3,0,2581884104853,0,2,3,15286838998235,8271094870525,0,2,3,564205359605,3949437517235,0,2,3,13325087297111,17623769818209,0,2,3,3606375972777,8417659764127,0,2,3,0,1022560217137,0,2,3,10673681670627,1010852818229,0,3,213,2,3,12838604991321,8933890060143,0,3,231,2,3,0,1438857898067,0,3,267,2,3,10516809758227,5197253048965,0,3,285,2,3,1507420165293]
private def certChunk12 : List ℕ := [10551941157051,0,2,4,0,0,0,2,4,0,277406880617,0,2,4,1896178646919,13273250528433,0,2,3,21423812545,32858574407,2,3,133,2,4,10313003112095,1470529986137,0,3,141,2,4,0,617331625089,0,5,1,2,4,127,5,1,2,4,151,5,1,2,4,157,5,1,2,4,163,5,1,2,4,181,0,2,4,11401240797707,5486028447309,0,2,4,13122045050549,5930072712947,0,2,4,12343314524711,3741904955153,0,2,4,4644420354687,9307771474297,0,3,155,2,4,1080349349463,7562445446241,0,4,101,5,0,3,5,1,3,4,107,5,0,3,5,0,3,4,113,5,0,3,4,127,5,1,3,4,131,5,0,3,4,137,5,0,3,5,0,3,4,149,5,0,3,5,1,3,4,157,5,1,3,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,1,2,4,0,31378792565,1,2,4,0,4408240349,1,2,4,0,9220286675,2,2,4,0,18717368513,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,1,2,3,0,779145602447,0,2,3,0,137832315741,0,2,3,0,407336885815,0,2,3,0,2963661887429,0,2,3,0,3206782404269,0,2,3,0,1087576806915,0,2,3,0,2979463847121,0,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,1,2,3,0,522637274433,0,2,3,0,657965542931,0,2,3,0,857982293017,0,2,3,0,2839876756779,0,2,3,0,2438099902915,0,2,3,0,357474325133,0,2,3,0,574385566303,0,2,3,0,2107819256737,0,2,4,0,1782216981,3,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,1,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,1,2,3,0,915024042055,0,2,3,0,811555440701,0,2,3,0,1294325265283,0,2,3,0,1003567888761,0,2,3,0,762435265035,0,2,3,0,632257935553,0,2,3,0,110368065673,0,2,3,0,887985619047,0,2,3,0,816496083805,0,2,3,0,275440809635,0,2,3,0,1672541167597,0,2,3,0,1843725030113,0,2,3,0,0,0,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,1,2,3,0,935247535161,0,2,3,0,2323045140785,0,2,3,0,2882878596459,0,2,3,0,104130546901,0,2,3,0,198771790607,0,2,3,0,775691589773,0,2,3,0,59303539719,0,2,3,0,2509401868415,0,2,3,0,2088403560977,0,2,3,0,1355104820043,0,2,3,0,2421819751093,0,2,3,0,746103893819,0,2,3,0,1603936404199,0,3,219,2,3,0,0,0,3,237,2,3,0,990317720305,0,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1]
private def certChunk13 : List ℕ := [2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,1,2,3,0,2658204648455,0,2,3,0,2554410935567,0,2,3,0,1056283994965,0,2,3,0,2109714170475,0,2,3,0,2991529275057,0,2,3,0,0,0,2,3,0,2873478052793,0,2,3,0,2614659642689,0,2,3,0,1363934239791,0,2,3,0,212639460725,0,2,3,0,970975239307,0,2,3,0,522987025797,0,2,3,0,720947864793,0,3,231,2,3,0,0,0,3,251,2,3,0,1083845389135,0,3,295,2,3,0,906271052905,0,4,157,5,1,3,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,1,2,3,0,2787247344789,0,2,3,0,140234352749,0,2,3,0,3037219113669,0,2,3,0,2134683601159,0,2,3,0,746478880313,0,2,3,0,208069260923,0,2,3,0,433196351057,0,2,3,0,1631597690067,0,2,3,0,63961767083,0,2,3,0,660345300261,0,2,3,0,719590521959,0,2,3,0,1145356661145,0,2,3,0,1670307152663,0,3,221,2,3,0,1473759411507,0,3,245,2,3,0,0,0,3,267,2,3,0,216052361093,0,3,319,2,3,0,361880675939,0,3,343,2,3,0,1403305875549,0,2,4,0,1375478017863,0,2,4,0,862875038623,0,2,4,0,929567816343,0,4,131,5,0,3,4,137,5,0,3,5,0,3,4,149,5,0,3,5,1,3,4,157,5,1,3,4,163,5,1,3,4,167,5,0,3,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,1,2,3,0,1516467506727,0,2,3,0,3292879876607,0,2,3,0,2004611320617,0,2,3,0,1448003367553,0,2,3,0,860154847901,0,2,3,0,1409551614517,0,2,3,0,1311705943117,0,2,3,0,2500973403231,0,2,3,0,1809267868897,0,2,3,0,1062599956211,0,2,3,0,863416523449,0,2,3,0,1297153156363,0,2,3,0,403241101475,0,2,3,0,468090547629,0,2,3,0,1966604779199,0,3,259,2,3,0,1737296305985,0,3,283,2,3,0,692145169647,0,3,305,2,3,0,884671601771,0,3,351,2,3,0,0,0,3,399,2,3,0,607052855053,0,3,497,0,3,525,2,3,0,778251479323,0,3,599,2,3,0,678061519781,0,3,705,2,3,0,138106833527,0,3,777,0,3,1439,0,3,2789,0,3,143,2,4,0,1554480245807,0,3,155,2,4,0,698640338247,0,3,161,4,163,5,1,3,4,167,5,0,3,4,173,5,0,3,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,5,1,2,4,541,5,1,2,4,547,5,1,2,4,571,5,1,2,4,577,5,1,2,4,601,5,1,2,4,607,5,1]
private def certChunk14 : List ℕ := [2,4,613,5,1,2,2,4,0,3368756185,2,2,3,0,1145684150885,0,2,3,0,853398369479,0,2,3,0,0,0,2,3,0,1130057272217,0,2,3,0,2871397883131,0,2,3,0,2951954869203,0,2,3,0,1061305269229,0,2,3,0,1597346833451,0,2,3,0,2226932216895,0,2,3,0,1075218788823,0,2,3,0,478273575313,0,2,3,0,1658778789545,0,2,3,0,2118220127013,0,2,3,0,1743701650045,0,2,3,0,892874999893,0,2,3,0,1754233655,0,2,3,0,551164172297,0,2,3,0,1691300322539,0,3,333,2,3,0,1569219729313,0,3,339,2,3,0,909971054275,0,3,375,2,3,0,604510122523,0,3,385,2,3,0,877662429365,0,3,397,2,3,0,1705412836503,0,3,485,2,3,0,1469612986729,0,3,579,2,3,0,226665912903,0,3,679,2,3,0,939725323555,0,3,967,2,3,0,0,0,3,1445,0,3,2467,0,3,5091,0,3,11621,0,3,169,2,4,0,173739517031,0,2,5,28381168745,57719699167,2,2,5,80027407473,69449740055,2,3,81,4,83,5,0,3,4,89,5,0,3,4,97,5,1,3,4,101,5,0,3,5,1,3,4,107,5,0,3,5,0,3,4,113,5,0,3,4,127,5,1,3,4,131,5,0,3,4,137,5,0,3,5,0,3,4,149,5,0,3,5,1,3,4,157,5,1,3,4,163,5,1,3,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,1,2,4,147961740461,61848725691,1,2,4,169697623679,229623707001,0,2,4,112882219713,130070039367,0,2,4,201952824979,116894475781,0,2,4,183034594713,54773958447,1,2,4,0,9880634285,3,2,4,34826766915,58905749461,1,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,1,2,3,0,3267187738571,0,2,3,35022631993929,16043226689535,0,2,3,17105361162881,11695053599111,0,2,3,11539471008569,13091396761231,0,2,3,31201996840515,18616839033813,0,2,3,23042140607997,8370543741419,0,2,3,2673865157383,18717056101681,0,2,3,9833068931957,12005122379827,0,2,3,0,1892893675065,0,2,3,7165122765815,24457314327489,0,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,1,2,3,0,3034504399081,0,2,3,35467567689011,24102708870245,0,2,3,6710137575195,11734088835517,0,2,3,12595446529667,21944050595221,0,2,3,7201717685137,17831195398391,0,2,3,7489731569455,22503338381897,0,2,3,23471899611709,17335430053803,0,2,3,2637657472727,18463602309089,0,2,3,0,2780899686275,0,2,3,11660632685453,6192728269019,0,2,3,10013385716515,20868317980149,0,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,2,4,20712720673,144989044711,0,2,3,1592771966845,11149403767915,0,2,3,2603114706543,18221802945801,0,2,3,7349277738705,24820689059767,0,2,3,22167983097795,24417705694805,0,2,3,12289190563625,11823007570463,0,2,3,0,151341174397,0,2,3,10045890567795,3209206297893,0,2,3,83679019741,585753138187,0,2,3,6352832164559,1618953020329,0,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,1,2,3,0,771967448623,0,2,3,0,4124003417415,0,2,3,0,4515330200737,0,2,3,0,2417823081273,0,2,3,0,4070841931637,0,2,3,0,3524230433869]
private def certChunk15 : List ℕ := [0,2,3,0,2770167855013,0,2,3,0,3097110797479,0,2,3,0,2126932077209,0,2,3,0,2970120241563,0,2,3,0,2330351883185,0,2,3,0,508436648179,0,2,3,0,840107559371,0,2,3,0,961711445509,0,2,3,0,626865894407,0,3,257,2,3,0,757972367865,0,2,4,125187667211,48252334925,1,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,2,4,11778366289,82448564023,1,2,3,13815132123865,17394314306543,0,2,3,0,594295230957,0,2,3,730127566851,5110892967957,0,2,3,10973345212493,6594856819227,0,2,3,15091749084575,2587666812761,0,3,313,2,3,3056219504737,6112159339175,0,3,349,2,3,0,648255263913,0,3,383,2,3,6449945001163,4988640233869,0,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,5,1,2,4,541,5,1,2,4,547,5,1,2,4,571,1,2,3,0,176639803465,0,2,3,0,1307119880951,0,2,3,0,4298390295505,0,2,3,0,772071725773,0,2,3,0,998970903061,0,2,3,0,1026530816419,0,2,3,0,404872824683,0,2,3,0,160073983263,0,2,3,0,2763104824743,0,2,3,0,3086099511727,0,2,3,0,2553098227765,0,2,3,0,2107464160651,0,2,3,0,479473537553,0,2,3,0,1378102995667,0,2,3,0,442527476249,0,3,289,2,3,0,1509000314529,0,3,295,2,3,0,1078885256399,0,3,301,2,3,0,235247615573,0,3,349,2,3,0,1269824678827,0,3,395,2,3,0,420075723877,0,3,439,2,3,0,35341008697,0,3,545,2,3,0,42320392123,0,4,167,5,0,3,4,181,2,4,64156388283,22044217885,2,3,2545,0,3,163,5,1,3,4,167,5,0,3,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,5,1,2,4,541,5,1,2,4,547,5,1,2,4,571,5,1,2,4,577,5,1,2,4,601,5,1,2,4,607,5,1,2,4,613,5,1,2,2,4,35451848965,42449592099,0,2,3,12652100067873,25410701823719,0,2,3,23901611329307,10969132806589,0,2,3,0,0,0,2,3,8921674763717,3000565006435,0,2,3,16539091238335,27522611236921,0,2,3,19288041907895,22285377195777,0,2,3,21033970449929,7866998080063,0,2,3,13212332231471,11640978812489,0,2,3,10694843779123,24669848893797,0,2,3,7520610111723,4918773429869,0,2,3,6028784151389,18647310409611,0,2,3,0,2159375585043,0,2,3,203843038177,1426901267239,0,2,3,8011251157849,15141801324399,0,2,3,9933623236433,11832767796023,0,2,3,1485772991179,10400410938253,0,2,3,13005217767285,4122633718835,0,2,3,9985905478895,1604505934473,0,3,337,2,3,0,0,0,3,343,2,3,0,265153354321,0,3,379,2,3,2834680787039,5237117612697,0,3,391,2,3,3248839365681,8444797689175,0,3,403,2,3,4523167718571,3685158340781,0,3,495,2,3,1637744875861,11464214131027,0,3,591,2,3,0,426838001213,0,3,697,2,3,10234650949575,6225711138417,0,3,1003,0,3,1525,0,3,6251,0,3,20165,0,3,169,2,3,18779347351,32504705825,3,3,173,2,4,0,1465990736047,0,3,193,0,3,207,0,3,215,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421]
private def certChunk16 : List ℕ := [5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,2,4,51607445359,27944410121,1,2,3,12108431790177,7431634416295,0,2,3,5023067370359,16079605344321,0,2,3,0,1352154578393,0,3,435,2,3,15443709569155,2614077594517,0,3,465,2,3,6255946252267,10627506880365,0,3,501,2,3,14147397401811,5538969889221,0,3,513,2,3,2510165623297,2239004823047,0,3,585,2,3,7665735886015,11413399290169,0,3,605,2,3,3510711789549,10742712670075,0,3,675,2,3,1095927279079,7671490953553,0,3,705,2,3,0,564379887059,0,3,875,2,3,972722426941,6809056988587,0,3,937,0,3,1013,0,3,1883,0,3,5061,0,3,277,0,3,321,0,3,351,2,4,55795300551,52051463537,3,3,391,0,3,443,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,5,1,2,4,541,5,1,2,4,547,5,1,2,4,571,5,1,2,4,577,5,1,2,4,601,5,1,2,4,607,5,1,2,4,613,5,1,2,4,631,5,1,2,4,643,5,1,2,4,661,5,1,2,4,673,5,1,2,4,691,5,1,2,4,727,0,3,1231,0,3,1293,0,3,1339,0,3,1419,0,3,1481,0,3,1591,0,3,1633,0,3,1679,0,3,1899,0,3,1967,0,3,2315,0,3,2429,0,3,2871,0,3,4825,0,3,9897,0,3,13745,0,3,823,0,3,2529,0,3,89,5,0,3,4,97,5,1,3,4,101,5,0,3,5,1,3,4,107,5,0,3,5,0,3,4,113,5,0,3,4,127,5,1,3,4,131,5,0,3,4,137,5,0,3,5,0,3,4,149,5,0,3,5,1,3,4,157,5,1,3,4,163,5,1,3,4,167,5,0,3,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,1,4,457,1,2,4,40591362935,31695548481,1,2,4,11573755199,81016286393,0,2,4,127328444039,220109157809,0,2,4,16744788221,117213517547,0,2,4,124233710275,60858063701,1,2,4,6088536889,42619758223,1,2,4,43416753995,116079805197,1,2,4,0,8547001223,2,2,4,39437164105,106168931327,1,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,1,2,3,1084810270017,7593671890119,0,2,3,36244765389737,22221020588447,0,2,3,5719683941615,1954637300361,0,2,3,0,3079992732385,0,2,3,6951014147419,13567384135037,0,2,3,17925327450627,26195018251797,0,2,3,25664792612907,24161209766189,0,2,3,15042745588297,13500533700607,0,2,3,14680351486583,18447363473729,0,2,3,16437651622549,4639055710739,0,2,3,25109347864287,19108982761497,0,2,3,0,2195710927147,0,2,3,22247305293157,14041861733827,0,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,2,4,120614954013,30741101771,0,2,3,17971656810705,28662106662327,0,2,3,12654835849993,27729295441215,0,2,3,21173376144691,28457074578533,0,2,3,11274852311821,23927068423515,0,2,3,9294160754487,11038503813761,0,2,3,17900863426053,23122458796579,0,2,3,0,2831937390089,0,2,3,11923875986215,14151515201041,0,2,3,11466101459177,12411507949151,0,2,4,120180094435,117428361525,0,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,5,1,2,4,541]
private def certChunk17 : List ℕ := [5,1,2,4,547,5,1,2,4,571,2,4,0,3922725051,0,2,3,0,534217215113,0,2,3,0,1473533034167,0,2,3,0,6412792337,0,2,3,0,3668600983565,0,2,3,0,2935617904981,0,2,3,0,838139287651,0,2,3,0,666775306283,0,2,3,0,3086071829215,0,2,3,0,1665904561511,0,2,3,0,1135689329519,0,2,3,0,2400355757941,0,2,3,0,302204569163,0,2,3,0,1323632222289,0,2,3,0,2614241066387,0,2,3,0,1238549916249,0,3,303,2,3,0,2241059369185,0,3,311,2,3,0,2506736744079,0,3,319,2,3,0,211007694229,0,3,373,2,3,0,1909755995243,0,2,4,101715014305,77904077415,1,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,5,1,2,4,541,5,1,2,4,547,5,1,2,4,571,5,1,2,4,577,5,1,2,4,601,2,4,16399287411,114795011877,0,2,3,30684537909683,13556814765029,0,2,3,8986878528297,29717148618271,0,2,3,3582804652401,25079632566807,0,2,3,15376872856527,13287467066025,0,2,3,3293213823033,23052496761231,0,2,3,25534194274197,8838571175187,0,2,3,19860545097757,4402972143819,0,2,3,22805231374939,180551499901,0,2,3,0,1543521500597,0,2,3,22233593618999,8712751951745,0,2,3,14353127857663,8094143746553,0,2,3,20311400876359,11968955744497,0,2,3,3881635529533,5817797662379,0,2,3,6362960066691,5314991917973,0,2,3,9085448853625,5804021214031,0,3,339,2,3,8021760970507,1491622218061,0,3,347,2,3,0,932195724871,0,3,383,2,3,13180417800073,9865684157631,0,3,395,2,3,3430100427111,7879412255185,0,3,407,2,3,10782660779613,12346091934859,0,3,501,2,3,3823057304483,12719054520693,0,3,601,2,3,0,377815346299,0,3,709,2,3,9997638896097,8475673068839,0,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,2,4,0,14060584817,4,2,3,0,1997381990631,0,2,3,0,1604820957887,0,2,3,0,3554446992489,0,2,3,0,1844208462273,0,2,3,0,1665468630237,0,2,3,0,767324476021,0,2,3,0,210113129101,0,2,3,0,163624705311,0,3,353,2,3,0,1167702135841,0,3,361,2,3,0,1042638588083,0,3,385,2,3,0,386694031353,0,3,393,2,3,0,2219169449163,0,3,441,2,3,0,1997043029603,0,3,457,2,3,0,771208479725,0,3,473,2,3,0,935093729151,0,3,605,2,3,0,203801708161,0,3,757,2,3,0,210696829359,0,3,937,0,3,1593,0,3,189,0,3,193,2,4,14991552177,6834669271,2,3,203,2,4,76010209167,59486739689,2,3,213,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,2,4,60695985733,61161124835,1,2,3,1593693147379,11155852031653,0,2,3,1399789135787,9798523950509,0,2,3,5871037544093,20274820922955,0,2,3,0,1050534608851,0,3,429,2,3,2278952003617,15952664025319,0,3,457,2,3,13692443547033,5374049474351,0,3,493,2,3,12695667728273,3852280372471,0,3,505,2,3,15606776723851,8863263085261,0,3,575,2,3,4728959815861,2369158198515,0,3,593,2,3,6315949561007,14023652577481,0,3,661,2,3,13119055659373,6179502033403,0,3,689,2,3,0,454837691025,0,3,849,2,3,8299053356063,6446443400409,0,3,909,0,3,979,0,3,1773,0,3,4337,0,3,219,0,3,251,0,3]
private def certChunk18 : List ℕ := [275,0,3,289,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,5,1,2,4,541,5,1,2,4,547,5,1,2,4,571,2,4,29170445261,51051737755,2,3,611,2,3,12223087092047,1640133912873,0,3,619,2,3,16329425756529,10552695974423,0,3,645,2,3,11769980962951,2143784106929,0,3,709,2,3,2832703723051,1145677814573,0,3,767,0,3,783,0,3,865,0,3,917,0,3,1057,0,3,1275,0,3,1349,0,3,2003,0,3,2243,0,3,3669,0,3,4753,0,3,415,0,3,523,0,3,609,4,613,5,1,2,4,631,5,1,2,4,643,5,1,2,4,661,5,1,2,4,673,5,1,2,4,691,2,4,49348727765,34372668115,1,3,6293,0,3,7577,0,3,11149,0,3,16621,0,3,72949,0,3,737,0,3,953,0,3,133787,0,3,101,5,0,3,5,1,3,4,107,5,0,3,5,0,3,4,113,5,0,3,4,127,5,1,3,4,131,5,0,3,4,137,5,0,3,5,0,3,4,149,5,0,3,5,1,3,4,157,5,1,3,4,163,5,1,3,4,167,5,0,3,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,0,2,4,0,0,0,2,4,246701861539,208448694901,0,2,4,32598955237,228192686659,0,2,4,0,23209744139,1,2,4,87793993225,154218908223,0,2,4,53349955649,156370377159,1,2,4,168654822137,160638241999,0,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,2,4,39514288003,75883465877,0,2,3,0,0,0,2,3,1389494724621,9726463072347,0,2,3,14790304902379,11603954350701,0,2,3,0,87322390053,0,2,3,6470699602951,2943705140273,0,2,3,30801747855695,15899267596585,0,2,3,31833320298007,35163267701409,0,4,367,5,1,2,4,373,5,1,2,4,397,2,4,29799244989,24240927019,1,2,3,20623980324137,6471228916767,0,2,3,15624441466515,7607799342597,0,2,4,173883515719,130697197297,0,2,4,82102991925,60930209139,1,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,5,1,2,4,541,2,4,0,8029750777,0,2,3,0,3420268584587,0,2,3,0,0,0,2,3,0,3177748231607,0,2,3,0,4416674405041,0,2,3,0,4324055446217,0,2,3,0,2443898018501,0,2,3,0,2691020045597,0,2,3,0,3686945209845,0,2,3,0,1636054371095,0,2,3,0,3542433992745,0,2,3,0,2168681819979,0,2,3,0,1781451254465,0,2,4,141286285367,59599102337,1,2,4,129358269145,147366566895,0,2,4,61948955747,136931268277,1,2,4,119925582237,47521383243,1,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,5,1,2,4,541,2,4,0,17110344389,2,2,3,0,1707049468015,0,2,3,0,0,0,2,3,0,1262917065515,0,2,3,0,1030488061725,0,2,3,0,165546525525,0,2,3,0,2053638558369,0,2,3,0,692824042521,0,2,3,0]
private def certChunk19 : List ℕ := [3182218551825,0,3,375,2,3,0,1717681888523,0,3,413,2,3,0,199343066421,0,3,423,2,3,0,1774045360687,0,3,455,2,3,0,1686029076973,0,3,469,2,3,0,1090309602343,0,3,539,2,3,0,924115175839,0,3,561,2,3,0,1770563839729,0,3,587,2,3,0,1523422213867,0,3,803,2,3,0,681486122773,0,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,5,1,2,4,541,5,1,2,4,547,5,1,2,4,571,2,4,31432919007,104400246553,0,2,3,3342340606229,23396384243603,0,2,3,168694362411,1180860536877,0,2,3,9575256558077,6436578182635,0,2,3,0,0,0,2,3,25644745428209,18555998395031,0,2,3,23307774513255,4278545347281,0,2,3,0,939435949545,0,2,3,0,0,0,2,3,13685508830747,3756933364413,0,3,407,2,3,12411264288131,387470517909,0,3,415,2,3,20468519069841,15623907597303,0,3,461,2,3,15754963520047,12577237051209,0,3,473,2,3,13848818477885,968674553515,0,3,515,2,3,4802262706647,15461899666657,0,3,533,2,3,0,2123867725443,0,3,623,2,3,10548607624333,8162307440603,0,3,655,2,3,2287253518883,16010774632181,0,3,691,2,3,2582807940145,2353950217559,0,3,1009,0,3,1521,0,3,213,2,4,42576954125,86413620571,2,3,231,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,5,1,2,4,541,5,1,2,4,547,5,1,2,4,571,5,1,2,4,577,5,1,2,4,601,5,1,2,4,607,5,1,2,4,613,5,1,2,2,4,0,3452310287,1,2,3,0,1776825437795,0,2,3,0,23858838865,0,2,3,0,0,0,2,3,0,1044022055247,0,2,3,0,608301523261,0,2,3,0,794949385253,0,2,3,0,816374129179,0,2,3,0,3505331595661,0,2,3,0,0,0,2,3,0,410829413057,0,3,463,2,3,0,2042483681815,0,3,489,2,3,0,1779878457535,0,3,507,2,3,0,114029317027,0,3,545,2,3,0,2156065716747,0,3,599,2,3,0,781906554355,0,3,615,2,3,0,2531000281185,0,3,721,2,3,0,244580939359,0,3,751,2,3,0,95764721357,0,3,863,0,3,911,0,3,1215,0,3,1339,0,3,1499,0,3,4769,0,3,259,0,3,267,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,5,1,2,4,541,5,1,2,4,547,5,1,2,4,571,5,1,2,4,577,5,1,2,4,601,2,4,54970684367,26995722921,1,2,3,4602960138767,6369738333801,0,2,3,22589373835133,4629816824939,0,2,3,16227302085733,15554170064579,0,2,3,11031192365531,4495686059261,0,3,545,2,3,468390884301,3278736190107,0,3,591,2,3,0,0,0,3,631,2,3,16704621202945,13170618802695,0,3,643,2,3,5874445022423,153121911265,0,3,697,2,3,0,759662329465,0,3,729,2,3,1524176125283,10669232876981,0,3,815,0,3,939,0,3,979,0,3,1281,0,3,1375,0,3,1805,0,3,2033,0,3,4617,0,3,7125,0,3,16473,0,3,285,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2]
private def certChunk20 : List ℕ := [4,463,5,1,2,4,487,5,1,2,4,523,5,1,2,4,541,5,1,2,4,547,5,1,2,4,571,5,1,2,4,577,2,4,77471079921,25234272663,1,2,3,22073576444355,6634935090261,0,3,595,2,3,3378225417947,35021162493,0,3,601,2,3,13130460410597,21851147514947,0,3,625,2,3,21566531565939,15495139824165,0,3,685,2,3,0,0,0,3,739,0,3,755,0,3,831,0,3,879,0,3,1005,0,3,1201,0,3,1267,0,3,1825,0,3,2023,0,3,3115,0,3,3863,0,3,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,5,1,2,4,541,5,1,2,4,547,5,1,2,4,571,5,1,2,4,577,5,1,2,4,601,5,1,2,4,607,5,1,2,4,613,5,1,2,4,631,5,1,2,4,643,2,4,12959995451,7815306141,1,2,3,7997889779549,3589482062731,0,2,3,17916624739359,23609448219865,0,3,621,2,3,23843921154469,15689344564099,0,3,627,2,3,0,0,0,3,655,2,3,13541213045115,22910149347933,0,3,663,2,3,4355639081985,6778740237319,0,3,699,2,3,20208906543369,5167081449279,0,3,709,0,3,741,0,3,829,0,3,907,0,3,931,0,3,1051,0,3,1127,0,3,1345,0,3,1719,0,3,1857,0,3,3373,0,3,4117,0,3,14349,0,3,134105,0,3,321,0,3,395,0,3,455,0,3,497,4,523,5,1,2,4,541,5,1,2,4,547,5,1,2,4,571,5,1,2,4,577,5,1,2,4,601,5,1,2,4,607,5,1,2,4,613,5,1,2,4,631,2,4,31522798771,11216234725,1,3,2585,0,3,2697,0,3,2821,0,3,3505,0,3,3743,0,3,5249,0,3,5873,0,3,9365,0,3,1029,0,3,2123,0,3,5045,0,6,3,105,0,3,111,4,127,5,1,2,4,151,5,1,2,4,157,5,1,2,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,0,3,233,0,3,259,0,3,285,0,3,343,0,3,373,0,3,411,0,3,843,0,3,141,4,151,5,1,2,4,157,5,1,2,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,2,5,0,1198054951,0,3,385,0,3,425,0,3,523,0,3,637,0,3,1039,0,3,1371,0,3,2091,0,3,217,4,223,5,1,2,4,241,0,3,6675,0,2,6,1786794825315,1310504783029,0,5,1,4,4,47,5,0,4,4,53,5,0,3,4,59,5,0,3,5,1,3,4,67,5,1,3,4,73,5,1,3,4,79,5,0,3,4,83,5,0,3,4,97,5,1,2,4,103,5,1,2,4,127,5,1,2,4,151,5,1,2,4,157,5,1,2,4,163,5,1,2,4,181,5,1,2,4,193,0,4,193,0,4,181,5,1,2,4,193,0,2,4,0,0,0,4,163,5,1,2,4,181,5,1,2,4,193,0,2,4,0,596376788565,0,2,4,0,0,0,2,5,44983313077,708559603,2,4,151,5,1,2,4,157,5,1,2,4,163,5,1,2,4,181,5,1,2,4,193,2,5,81694279101,42723731499,1,2,4,0,1139389346143,0,2,4,0,0,0,2,4,5865956048801,6226891046247,0,2,4,147133948619,1029937640333,0,4,127,5,1,2,4,151,5,1,2,4,157,5,1,2,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,0,2,4,590265317253,4131857220771,0,2,4,0,655643068471,0,2,4,0,0,0,2,4,3119399489737,4853830796671,0,2,4,3585484472963,3315616829845,0,3,145,2,4,3804922978875,3705224556445,0,4,103,5,1,2,4,127,5,1,2,4,151,5,1,2,4,157,5,1,2,4,163,5,1,2,4]
private def certChunk21 : List ℕ := [181,5,1,2,4,193,5,1,2,4,211,2,5,0,9001419125,1,2,4,0,0,0,2,4,0,614017976769,0,2,4,0,0,0,2,4,0,34339547321,0,2,4,0,341172884435,0,3,159,2,4,0,274100249611,0,3,223,2,4,0,108718716355,0,2,5,2557299494091,3488335218573,0,3,93,4,97,5,1,2,4,103,5,1,2,4,127,5,1,2,4,151,5,1,2,4,157,5,1,2,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,2,5,12106746027,33762742445,0,2,4,1039077581257,1869188215935,0,2,4,2652840685675,3733401194221,0,3,189,2,4,0,221307068185,0,3,213,2,4,0,0,0,3,223,2,4,2373290985447,501941299025,0,3,237,2,4,3681767376653,2523448873307,0,3,335,0,3,859,0,3,1755,0,3,105,4,127,5,1,2,4,151,5,1,2,4,157,5,1,2,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,0,2,4,0,408583552857,0,2,4,142384608219,996692257533,0,3,225,2,4,616159306945,4313115148615,0,3,243,2,4,0,48087964619,0,3,287,0,3,307,0,3,333,0,3,565,0,3,123,4,127,5,1,2,4,151,5,1,2,4,157,5,1,2,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,0,3,271,0,3,291,0,3,333,0,3,377,0,3,487,0,3,549,0,3,637,0,3,3045,0,3,137,0,3,187,0,3,341,0,3,693,0,3,45,4,47,5,0,5,4,53,5,0,4,4,59,5,0,4,5,1,4,4,67,5,1,4,4,73,5,1,4,4,79,5,0,3,4,83,5,0,3,4,89,5,0,3,4,97,5,1,3,4,101,5,0,3,5,1,3,4,107,5,0,3,5,0,3,4,113,5,0,3,4,127,5,1,3,4,131,5,0,3,4,137,5,0,3,5,0,3,4,149,5,0,3,5,1,2,4,157,5,1,2,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,1,4,271,1,4,241,5,1,2,4,271,5,1,2,4,277,1,2,4,0,57409643505,0,2,4,0,45669211663,0,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,1,2,4,120497333529,395711067055,0,2,4,409248874787,236105156597,0,2,4,317703955677,274999546379,0,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,1,2,3,0,1528363203935,0,2,3,0,1230632802097,0,2,3,0,955855154603,0,2,3,0,2184382285909,0,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,1,2,4,395194795733,254789930963,0,2,4,211580276571,251805823869,0,2,4,110903319833,375414770607,0,2,4,282535230695,194293502545,0,2,4,0,19145647327,1,2,4,207124998733,199983884315,0,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,1,4,307,1,2,4,0,19036128105,1,2,4,0,36068174739,1,2,4,0,28494312045,1,2,4,0,9107776003,1,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,1,2,3,0,4223315156039,0,2,3,0,256122707957,0,2,3,0,2643716801629,0,2,3,0,2072814503251,0,2,3,0,1618182435393,0,2,3,0,1173029732287,0,2,3,0,3715217333265,0,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2]
private def certChunk22 : List ℕ := [4,331,5,1,2,4,337,5,1,2,1,2,3,0,4949953881549,0,2,3,0,1460903338871,0,2,3,0,3456371071685,0,2,3,0,1820272554927,0,2,3,0,1086055963495,0,2,3,0,494904695977,0,2,3,0,952293633363,0,2,3,0,2600382455981,0,2,3,0,2534806245315,0,2,3,0,1361483601807,0,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,1,2,4,295419189095,298612687825,0,2,4,192988731561,311756160159,0,2,4,71879805267,164246323525,0,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,1,2,3,18191302970133,32657985252755,0,2,3,0,5348040362585,0,2,3,19287565794775,6560209801441,0,2,3,34593639338809,32590541616783,0,2,3,1811580661379,12681064629653,0,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,1,2,3,0,1660240295647,0,2,3,0,2487426573821,0,2,3,0,5346045300311,0,2,3,0,2380005556559,0,2,3,0,3766623517761,0,2,3,0,2885290659419,0,2,3,0,3803656652709,0,2,4,126687933327,94358800617,0,2,4,227970144541,145445670859,0,2,4,0,29455764927,2,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,1,2,4,0,32762250871,1,2,4,81785077849,231577473647,0,2,4,37152076695,260064536865,1,2,4,249637605741,114897828347,0,2,4,269396043923,142768647173,0,2,4,0,7938747627,2,2,4,3987926577,27915486039,1,2,4,176448473123,70736040181,0,2,4,0,20936132609,2,2,4,36328907585,57434171079,1,4,157,5,1,2,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,1,4,313,5,1,2,4,331,1,2,3,0,6534440065061,0,2,4,135648103347,293593092581,0,2,4,154445443485,117989604171,0,2,4,26188673295,183320713065,1,2,4,95508802801,109623736983,0,2,4,0,33864137145,1,2,4,214708707579,34016765661,1,2,4,45281343009,92932315879,1,2,4,0,26511530731,2,2,4,145704195755,72968494765,1,2,4,111272716821,49056245395,1,2,5,0,19396790921,0,4,151,5,1,2,4,157,2,5,0,0,0,2,4,0,0,0,2,5,154938282943,33490033209,0,4,131,5,0,3,4,137,5,0,3,5,0,3,4,149,5,0,3,5,1,3,4,157,5,1,2,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,1,2,4,293685401337,83590717647,0,2,4,200308745403,110696218909,0,2,4,96266613009,63143384951,0,2,4,0,16906070917,1,2,4,101750001387,159876425837,0,2,4,79589093093,16419932227,1,2,4,35303334823,247123343761,1,2,4,43951065689,72315193455,1,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,2,4,0,17168966753,1,2,3,0,526591536657,0,2,3,0,3135049896323,0,2,3,0,3707069940841,0,2,3,0,4493549267995,0,2,3,0,3534173963315,0,2,3,0,3513435468061,0,2,3,0,2995012772751,0,2,3,0,793944840817,0,2,4,102179784051,96755672613,0,2,4,50588841737,165459083583,1,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2]
private def certChunk23 : List ℕ := [4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,1,2,3,0,2565053852883,0,2,3,0,733045486055,0,2,3,0,3359266646063,0,2,3,0,4071751951863,0,2,3,0,3007673468365,0,2,3,0,3752376975859,0,2,3,0,3687708477385,0,2,3,0,1107073240827,0,2,3,0,1139334369681,0,2,3,0,2127979361241,0,2,3,0,289860114455,0,2,3,0,67129199341,0,2,3,0,1080893583123,0,2,3,0,884339612797,0,3,229,2,3,0,113300268465,0,3,255,2,3,0,965074900643,0,2,4,140980171427,29932315253,1,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,2,4,6701227037,46908589259,1,2,3,776433918759,5435037431313,0,2,3,3353214394601,2114703844959,0,2,3,5940904392723,20689493477509,0,2,3,15666280107501,16703765537147,0,3,265,2,3,0,1721401974165,0,3,285,2,3,15706157570383,12219658105129,0,3,325,2,3,8909532812893,2749282180235,0,3,365,2,3,0,406888390527,0,3,469,2,3,10665271032895,11659078985145,0,4,157,5,1,3,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,2,4,18637365407,130461557849,0,2,3,14763022517999,3415998312585,0,2,3,5242023091581,12156326661739,0,2,3,17470952712343,6259316825121,0,2,3,0,844000304195,0,2,3,9798903274189,5621734357915,0,2,3,5608090157027,18709889761077,0,2,3,8310619916145,17967766434839,0,3,259,2,3,14284475644559,10561268292073,0,3,285,2,3,0,45659662791,0,3,307,2,3,4996486406533,3637928848035,0,3,353,2,3,10544212121951,2117617594777,0,3,403,2,3,0,584643833749,0,3,531,2,3,7614116205525,4814416612051,0,3,607,2,3,7068092279659,2766068527085,0,2,4,0,1728847717623,0,2,4,0,0,0,3,145,2,4,485377938625,3397645570375,0,2,5,136506921879,172512704801,1,4,151,5,1,2,4,157,5,1,2,4,163,5,1,2,4,181,0,2,4,0,598927786211,0,2,4,0,520509322717,0,3,155,2,4,0,1646024113119,0,4,107,5,0,3,5,0,3,4,113,5,0,3,4,127,5,1,3,4,131,5,0,3,4,137,5,0,3,5,0,3,4,149,5,0,3,5,1,3,4,157,5,1,3,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,1,2,4,12402381133,86816667931,0,2,4,84325524319,8730425241,0,2,4,114992700897,3739775271,0,2,4,105728643571,215442849189,0,2,4,54771878841,135296971279,1,2,4,0,2540374093,1,2,4,183444558755,162103069045,0,2,4,115523261101,149680169659,0,2,4,153477227967,214660581433,0,2,4,168864323649,34756716999,1,2,4,0,19073459081,3,2,4,44797661035,146072447981,1,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,1,2,3,35836917428199,26444011196241,0,2,3,26219434707391,5721345868857,0,2,3,18734552833385,25832648371679,0,2,3,0,1808318331719,0,2,3,31711950025181,27920368704779,0,2,3,16800126687093,26087633224755,0,2,3,283329939341,1983309575387,0,2,3,16912040676383,5563925206233,0,2,3,6497447060769,19576367522791,0,2,3,17077746748339,17760642011621,0,2,3,16989772304633,22663208056527,0,2,3,0,382984756877,0,2,3,10001362979171,4708626235829,0,2,3,1092074160365,7644519122555,0,2,3,13554118346367,11489867033977,0,3,289,2,3,7707953108865,16859847025799,0,3,319,2,3,0,2370834812105,0,3]
private def certChunk24 : List ℕ := [347,2,3,14657894264619,5113753520685,0,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,5,1,2,4,541,5,1,2,4,547,5,1,2,1,2,3,0,4196155206761,0,2,3,0,2226246407895,0,2,3,0,2471656057073,0,2,3,0,3892141679469,0,2,3,0,4737452741557,0,2,3,0,3098919323395,0,2,3,0,715658493387,0,2,3,0,1344125218303,0,2,3,0,954478387079,0,2,3,0,3456862332047,0,2,3,0,735819218389,0,2,3,0,1108138631147,0,2,3,0,2107067567921,0,2,3,0,196765087283,0,2,3,0,913354203193,0,2,3,0,2737109425601,0,2,3,0,2534815525807,0,3,279,2,3,0,166235033589,0,3,321,2,3,0,1748599781899,0,3,359,2,3,0,834360991749,0,3,393,2,3,0,1406605269337,0,3,477,2,3,0,6797373467,0,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,2,4,13954665499,97682658493,1,2,3,21161474243499,16732022219181,0,2,3,16089613626993,5072475948311,0,2,3,6041645415411,1602104288165,0,2,3,0,1936060117583,0,3,319,2,3,12474008998145,13714282936071,0,3,327,2,3,16786573739119,9432860253961,0,3,337,2,3,3169363471413,4562104006003,0,3,397,2,3,12073426476491,6115592851597,0,3,457,2,3,0,1787885359587,0,3,517,2,3,819332561561,5735327930927,0,3,669,2,3,3365230897115,10986956658429,0,3,867,2,3,0,169500193001,0,4,163,5,1,3,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,2,4,26164023461,58304926851,1,2,3,22813673818489,10632891302479,0,2,3,23200830274673,22331699586839,0,2,3,21482632944939,12551496551469,0,2,3,11882782926101,19883959133075,0,2,3,10919902031823,14267382009513,0,2,3,0,0,0,3,315,2,3,0,2708922179441,0,3,345,2,3,7656556155199,412673964217,0,3,355,2,3,17120293786961,15722796537143,0,3,365,2,3,7451993991947,1227917094221,0,3,437,2,3,4368585829109,368037358771,0,3,511,2,3,0,502433582301,0,3,587,2,3,8711933607335,8050002603921,0,3,793,2,3,214244951269,1499714658883,0,3,1087,0,3,3179,0,3,163,5,1,3,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,5,1,2,4,541,5,1,2,4,547,5,1,2,4,571,5,1,2,4,577,5,1,2,4,601,0,2,3,3231537057207,22620759400449,0,2,3,30248769857013,5645747915187,0,2,3,27687888641693,29274994218571,0,2,3,31866210633123,27777045292917,0,2,3,6019600098757,10670383695971,0,2,3,4745662089713,3914660021655,0,2,3,10839578677209,20149558046447,0,2,3,22787927830847,21998298405049,0,2,3,0,1386989665681,0,2,3,2517888850923,17625221956461,0,2,3,4195433954323,5467669046405,0,2,3,20697874798011,10130281338909,0,2,3,18049736262777,15853987290959,0,2,3,10699468016711,14004382160369,0,2,3,14890901408005,4551355252515,0,3,335,2,3,1812688007215,12688816050505,0,3,343,2,3,0,1549772568251,0,3,377,2,3,1026626919125,7186388433875,0,3,389,2,3,7376133876571,1550255124349,0,3,401,2,3,10722820292889]
private def certChunk25 : List ℕ := [9724060960687,0,3,491,2,3,5348823224551,8376992675409,0,3,587,2,3,0,351935373535,0,3,689,2,3,11589629718093,4742310282267,0,3,989,0,3,1493,0,3,15837,0,3,165,2,4,0,0,0,3,183,0,3,195,0,3,203,2,4,9647993423,67535953961,2,3,257,0,3,295,0,5,1,2,4,127,5,1,2,4,151,5,1,2,4,157,5,1,2,4,163,5,1,2,4,181,0,2,4,1325595543717,9279168806019,0,3,163,2,4,1210725241499,8475076690493,0,3,171,2,4,10706075849289,3553229234175,0,3,215,0,3,353,0,4,101,5,0,3,5,1,3,4,107,5,0,3,5,0,3,4,113,5,0,3,4,127,5,1,3,4,131,5,0,3,4,137,5,0,3,5,0,3,4,149,5,0,3,5,1,3,4,157,5,1,3,4,163,5,1,3,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,1,2,4,0,35122740837,1,2,4,0,22995014397,1,2,4,0,10653992175,1,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,1,2,3,0,1219289429053,0,2,3,0,6687564555989,0,2,3,0,2757106535405,0,2,3,0,1072680161855,0,2,4,0,16368153667,2,2,4,0,15923637417,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,1,2,3,0,840014517835,0,2,3,0,1144563938431,0,2,3,0,5038508098055,0,2,3,0,1396810912527,0,2,3,0,1874547860821,0,2,3,0,3266108397675,0,2,3,0,3863142736049,0,2,3,0,911178455731,0,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,1,2,3,0,3587004898523,0,2,3,0,4884191441891,0,2,3,0,538355797687,0,2,3,0,3476569339519,0,2,3,0,406464589255,0,2,3,0,3748328692925,0,2,3,0,258149936899,0,2,3,0,4819663746041,0,2,3,0,2000568299915,0,2,3,0,4197714028353,0,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,1,2,3,0,5262436412435,0,2,3,0,589111437813,0,2,3,0,840498353773,0,2,3,0,5380898894937,0,2,3,0,1458727320593,0,2,3,0,3170201560137,0,2,3,0,3147985274611,0,2,3,0,3718478569805,0,2,3,0,1607906788855,0,2,3,0,2544764969541,0,2,3,0,542918851119,0,2,3,0,4462867943,0,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,2,4,0,15702921551,2,2,3,0,3490374926495,0,2,3,0,2346648727949,0,2,3,0,1266382704327,0,2,3,0,3320015923061,0,2,3,0,620090058717,0,2,3,0,3222633232851,0,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,2,4,0,7450924209,2,2,3,0,1033920016669,0,2,3,0,4287086406837,0,2,3,0,1069391889101,0,2,3,0,3413414994911,0,2,3,0,212439018849,0,2,3,0,1971469478003,0,2,3,0,300933422905,0,2,3,0,3213066662539,0,2,3,0,3492829364771,0,2,3,0,1976474475565,0,2,3]
private def certChunk26 : List ℕ := [0,3233554789951,0,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,1,2,3,0,3494499397033,0,2,3,0,4174184093265,0,2,3,0,148489687047,0,2,3,0,5077581405487,0,2,3,0,2626807514195,0,2,3,0,4262757287227,0,2,3,0,364552934307,0,2,3,0,2740385754609,0,2,3,0,1449364589775,0,2,3,0,910939899165,0,2,3,0,2508284535671,0,2,3,0,1687619555205,0,2,3,0,1062414740589,0,2,3,0,2394049561667,0,2,3,0,1386578742673,0,3,281,2,3,0,1674554979439,0,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,2,4,0,50423355,3,2,3,0,27446543087,0,2,3,0,426353129973,0,2,3,0,2481190190027,0,2,3,0,1746673047761,0,2,3,0,1050320779027,0,2,3,0,2815172224729,0,2,3,0,1929144791393,0,2,3,0,1181207518735,0,2,3,0,1289653207061,0,3,303,2,3,0,1995965684203,0,3,335,2,3,0,367568521765,0,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,5,1,2,4,541,5,1,2,4,547,5,1,2,4,571,1,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,3,287,2,3,0,0,0,3,293,2,3,0,0,0,3,301,2,3,0,0,0,3,349,2,3,0,0,0,3,393,2,3,0,0,0,3,437,2,3,0,0,0,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,5,1,2,4,541,5,1,2,4,547,5,1,2,4,571,2,4,0,9078143421,0,2,3,0,4376476553887,0,2,3,0,3504138669089,0,2,3,0,3945619028055,0,2,3,0,1334370990779,0,2,3,0,189675383475,0,2,3,0,3285941557845,0,2,3,0,1581882630093,0,2,3,0,361627397177,0,2,3,0,967319121137,0,2,3,0,2587641607721,0,2,3,0,1662649190803,0,2,3,0,410578681517,0,2,3,0,320643326999,0,2,3,0,1988522465445,0,2,3,0,259825809743,0,3,319,2,3,0,495831217671,0,3,325,2,3,0,335348940809,0,3,335,2,3,0,1237269692531,0,3,395,2,3,0,2076067134861,0,3,455,2,3,0,1490392730851,0,3,513,2,3,0,1354594771247,0,3,663,2,3,0,0,0,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2]
private def certChunk27 : List ℕ := [4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,5,1,2,4,541,5,1,2,4,547,5,1,2,4,571,5,1,2,4,577,5,1,2,4,601,0,2,3,0,1958510575403,0,2,3,0,504322534929,0,2,3,0,330069316505,0,2,3,0,2700247755687,0,2,3,0,871004562849,0,2,3,0,3254191405405,0,2,3,0,209107211045,0,2,3,0,3519993839123,0,2,3,0,3455814080091,0,2,3,0,2043358680655,0,2,3,0,1407874231639,0,2,3,0,2871441006559,0,2,3,0,665730896709,0,2,3,0,2544866344571,0,2,3,0,614078625761,0,3,347,2,3,0,870313434691,0,3,355,2,3,0,2636838311529,0,3,393,2,3,0,601364560241,0,3,407,2,3,0,2099398970623,0,3,419,2,3,0,1797579127653,0,3,519,2,3,0,562705936027,0,3,627,2,3,0,458561308277,0,3,747,2,3,0,796152722825,0,3,1111,0,3,1787,0,3,171,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,5,1,2,4,541,5,1,2,4,547,5,1,2,4,571,5,1,2,4,577,2,4,0,11889969365,1,2,3,0,334871644207,0,2,3,0,4151858193575,0,2,3,0,1938686747673,0,2,3,0,3733324879007,0,2,3,0,3028764538851,0,2,3,0,3032151400475,0,2,3,0,3355085579437,0,2,3,0,2380593268325,0,2,3,0,1824397849457,0,2,3,0,705874407017,0,2,3,0,2186320428513,0,2,3,0,1874179024891,0,3,349,2,3,0,2508391249477,0,3,355,2,3,0,2413118177887,0,3,379,2,3,0,0,0,3,387,2,3,0,1093730866647,0,3,433,2,3,0,642048107727,0,3,449,2,3,0,1970570870977,0,3,465,2,3,0,634013992923,0,3,591,2,3,0,645364946469,0,3,735,2,3,0,1499388731595,0,3,903,0,3,1497,0,3,3063,0,3,179,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,2,4,0,7348426119,4,2,3,0,885848210273,0,2,3,0,575450617545,0,2,3,0,2715080320207,0,2,3,0,274045141175,0,2,3,0,2899552295611,0,2,3,0,579446631523,0,2,3,0,2381471809419,0,2,3,0,470819492201,0,3,381,2,3,0,1567129998167,0,3,389,2,3,0,741925679925,0,3,419,2,3,0,763414293695,0,3,429,2,3,0,2285767959133,0,3,487,2,3,0,1517783158789,0,3,505,2,3,0,252755102507,0,3,527,2,3,0,439058666505,0,3,693,2,3,0,565830270455,0,3,901,0,3,1167,0,3,2399,0,3,13311,0,3,183,0,3,207,0,3,221,0,3,231,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,5,1,2,4,541,5,1,2,4]
private def certChunk28 : List ℕ := [547,5,1,2,4,571,5,1,2,4,577,5,1,2,4,601,5,1,2,4,607,5,1,2,2,4,0,4040252639,1,2,3,0,3479686591873,0,2,3,0,715318280695,0,2,3,0,3063605974815,0,2,3,0,619494302125,0,2,3,0,1176334700565,0,2,3,0,2338086021675,0,2,3,0,540358150397,0,2,3,0,1493028068937,0,2,3,0,1148977874929,0,3,465,2,3,0,524642024807,0,3,491,2,3,0,1157490989967,0,3,509,2,3,0,1355155281203,0,3,547,2,3,0,578280865563,0,3,601,2,3,0,1021014468227,0,3,617,2,3,0,1719895704465,0,3,725,2,3,0,112687935279,0,3,755,2,3,0,1768584276541,0,3,869,0,3,917,0,3,1227,0,3,1355,0,3,1517,0,3,4963,0,3,303,0,3,359,0,3,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,5,1,2,4,541,5,1,2,4,547,5,1,2,4,571,5,1,2,4,577,5,1,2,4,601,5,1,2,4,607,5,1,2,4,613,5,1,2,4,631,5,1,2,4,643,5,1,2,4,661,5,1,2,4,673,0,3,989,0,3,1031,0,3,1065,0,3,1119,0,3,1141,0,3,1161,0,3,1263,0,3,1293,0,3,1435,0,3,1477,0,3,1631,0,3,2117,0,3,2733,0,3,2961,0,3,4615,0,3,6619,0,3,127671,0,3,447,0,4,97,5,1,2,4,103,5,1,2,4,127,5,1,2,4,151,5,1,2,4,157,5,1,2,4,163,5,1,2,4,181,2,5,80601250855,77295818001,0,3,199,0,3,209,0,3,221,0,3,303,0,3,675,0,3,1127,0,3,97,5,1,2,4,103,5,1,2,4,127,5,1,2,4,151,5,1,2,4,157,5,1,2,4,163,5,1,2,4,181,5,1,2,4,193,2,5,31812780191,10778094681,0,3,209,0,3,239,0,3,253,0,3,269,0,3,403,0,3,1515,0,3,15185,0,3,113,5,0,3,4,127,5,1,3,4,131,5,0,3,4,137,5,0,3,5,0,3,4,149,5,0,3,5,1,3,4,157,5,1,3,4,163,5,1,3,4,167,5,0,3,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,0,2,4,0,0,0,2,4,0,0,0,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,4,433,2,4,0,0,0,4,421,5,1,2,4,433,5,1,2,4,457,2,4,0,0,0,2,3,0,0,0,2,3,0,0,0,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,2,4,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,2,4,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,2,4,0]
private def certChunk29 : List ℕ := [0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,2,4,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,3,351,2,3,0,0,0,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,2,4,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,3,373,2,3,0,0,0,3,381,2,3,0,0,0,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,5,1,2,4,541,5,1,2,2,4,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,3,381,2,3,0,0,0,3,389,2,3,0,0,0,3,419,2,3,0,0,0,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,5,1,2,4,541,2,4,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,3,381,2,3,0,0,0,3,387,2,3,0,0,0,3,427,2,3,0,0,0,3,437,2,3,0,0,0,3,473,2,3,0,0,0,3,487,2,3,0,0,0,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,5,1,2,4,541,2,4,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,3,391,2,3,0,0,0,3,399,2,3,0,0,0,3,441,2,3,0,0,0,3,451,2,3,0,0,0,3,489,2,3,0,0,0,3,505,2,3,0,0,0,3,587,2,3,0,0,0,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,5,1,2,4,541,2,4,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0]
private def certChunk30 : List ℕ := [2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,3,405,2,3,0,0,0,3,411,2,3,0,0,0,3,457,2,3,0,0,0,3,469,2,3,0,0,0,3,509,2,3,0,0,0,3,527,2,3,0,0,0,3,615,2,3,0,0,0,3,645,2,3,0,0,0,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,5,1,2,4,541,5,1,2,4,547,5,1,2,4,571,2,4,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,3,431,2,3,0,0,0,3,459,2,3,0,0,0,3,497,2,3,0,0,0,3,507,2,3,0,0,0,3,577,2,3,0,0,0,3,597,2,3,0,0,0,3,665,2,3,0,0,0,3,693,2,3,0,0,0,3,857,0,3,917,0,3,989,0,3,229,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,5,1,2,4,541,5,1,2,4,547,5,1,2,4,571,5,1,2,4,577,5,1,2,4,601,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,3,461,2,3,0,0,0,3,487,2,3,0,0,0,3,503,2,3,0,0,0,3,543,2,3,0,0,0,3,595,2,3,0,0,0,3,609,2,3,0,0,0,3,715,2,3,0,0,0,3,743,0,3,853,0,3,901,0,3,1199,0,3,1319,0,3,1473,0,3,4521,0,3,243,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,5,1,2,4,541,5,1,2,4,547,5,1,2,4,571,5,1,2,4,577,5,1,2,4,601,2,4,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,3,513,2,3,0,0,0,3,521,2,3,0,0,0,3,555,2,3,0,0,0,3,577,2,3,0,0,0,3,629,2,3,0,0,0,3,699,2,3,0,0,0,3,721,0,3,873,0,3,917,0,3,1089,0,3,1169,0,3,1723,0,3,1983,0,3,2353,0,3,273,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,5,1,2,4,541,5,1,2,4,547,5,1,2,4,571,5,1,2,4,577,5,1,2,4,601,2,4,0,0,0,2,3,0]
private def certChunk31 : List ℕ := [0,0,2,3,0,0,0,2,3,0,0,0,3,549,2,3,0,0,0,3,569,2,3,0,0,0,3,619,2,3,0,0,0,3,663,2,3,0,0,0,3,675,2,3,0,0,0,3,735,0,3,773,0,3,869,0,3,1009,0,3,1057,0,3,1419,0,3,1535,0,3,2091,0,3,2403,0,3,7093,0,3,15447,0,3,301,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,5,1,2,4,541,5,1,2,4,547,5,1,2,4,571,5,1,2,4,577,5,1,2,4,601,5,1,2,4,607,5,1,2,4,613,5,1,2,4,631,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,3,627,2,3,0,0,0,3,635,2,3,0,0,0,3,667,0,3,677,0,3,707,0,3,785,0,3,855,0,3,877,0,3,981,0,3,1049,0,3,1233,0,3,1541,0,3,1651,0,3,2751,0,3,3225,0,3,7307,0,3,13401,0,3,353,0,3,369,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,5,1,2,4,541,5,1,2,4,547,5,1,2,4,571,5,1,2,4,577,5,1,2,4,601,5,1,2,4,607,5,1,2,4,613,5,1,2,4,631,2,4,0,0,0,3,917,0,3,931,0,3,947,0,3,1013,0,3,1031,0,3,1119,0,3,1145,0,3,1235,0,3,1495,0,3,1777,0,3,1873,0,3,2421,0,3,2877,0,3,4893,0,3,23413,0,3,403,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,5,1,2,4,541,5,1,2,4,547,5,1,2,4,571,5,1,2,4,577,5,1,2,4,601,5,1,2,4,607,5,1,2,4,613,5,1,2,4,631,5,1,2,4,643,2,4,0,0,0,3,1107,0,3,1167,0,3,1189,0,3,1213,0,3,1325,0,3,1357,0,3,1515,0,3,1563,0,3,1733,0,3,2295,0,3,3035,0,3,3319,0,3,5547,0,3,8725,0,3,447,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,5,1,2,4,541,5,1,2,4,547,5,1,2,4,571,5,1,2,4,577,5,1,2,4,601,5,1,2,4,607,5,1,2,4,613,5,1,2,4,631,5,1,2,4,643,5,1,2,2,4,0,0,0,3,1467,0,3,1535,0,3,1651,0,3,1697,0,3,1745,0,3,1985,0,3,2059,0,3,2445,0,3,2571,0,3,3073,0,3,5425,0,3,12799,0,3,20065,0,3,477,0,3,663,0,3,853,0,3,1007,0,6,3,131,5,0,3,4,137,5,0,3,5,0,3,4,149,5,0,3,5,1,3,4,157,5,1,3,4,163,5,1,3,4,167,5,0,3,4,173,5,0,3,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,0,2,4,73085539323,7363382237,0,2,4,10396616179,72776313253,0,2,4,101275407637,235690537875,0,2,4,0,375857115,1]
private def certChunk32 : List ℕ := [2,4,171224847865,108474878415,0,2,4,17837932721,124865529047,0,2,4,13298545641,93089819487,0,2,4,108435958995,188687088069,0,2,4,62408983405,87617878011,1,2,4,141756560983,134682451041,0,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,2,4,102147227493,66137504707,0,2,3,28046514889427,37995690816453,0,2,3,1131228658827,7918600611789,0,2,3,29071911755453,17757735921451,0,3,469,2,3,0,1474773523891,0,3,485,2,3,22070699510465,17578455059271,0,3,521,2,3,29125259641657,10182230800015,0,3,569,2,3,29347464050737,23417737242967,0,3,583,2,3,15448177261163,18589994719469,0,3,679,0,3,705,0,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,5,1,2,4,541,5,1,2,4,547,5,1,2,4,571,0,2,3,0,3332420799875,0,2,3,0,3701828384317,0,2,3,0,5021290418011,0,2,3,0,1860110573231,0,2,3,0,802161695175,0,2,3,0,2931139503137,0,3,485,2,3,0,3206161655481,0,3,499,2,3,0,4585870998773,0,3,539,2,3,0,26527909325,0,3,589,2,3,0,458495870245,0,3,605,2,3,0,1265201547559,0,3,709,0,3,737,0,3,845,0,2,4,54389554247,87278413297,1,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,5,1,2,4,541,5,1,2,4,547,5,1,2,4,571,5,1,2,4,577,0,2,3,32384550794187,21308927134349,0,2,3,32862827817251,33274331824117,0,2,3,38652104114845,37031412986443,0,2,3,27936059805691,7404421271517,0,3,507,2,3,34111697167567,28515721281961,0,3,537,2,3,24063617506535,1840988998225,0,3,545,2,3,13384268612609,27909893422087,0,3,583,2,3,0,976437066031,0,3,607,2,3,5233093612117,6326901510227,0,3,663,0,3,743,0,3,769,0,3,943,0,3,993,0,3,1201,0,3,1297,0,3,2017,0,2,4,15840832435,110885827045,1,3,287,2,4,109434976845,15891363867,1,3,317,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,2,4,0,11613881589,5,3,1005,0,3,1035,0,3,1183,0,3,1283,0,3,1571,0,3,2105,0,3,2317,0,3,5273,0,3,7353,0,3,345,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,5,1,2,4,541,5,1,2,4,547,5,1,2,4,571,5,1,2,4,577,5,1,2,4,601,2,4,12421971311,86953799177,0,3,857,0,3,871,0,3,933,0,3,951,0,3,1013,0,3,1181,0,3,1349,0,3,1403,0,3,1689,0,3,1901,0,3,2611,0,3,4517,0,3,5629,0,3,407,2,4,85068809405,94346080555,1,3,473,4,487,5,1,2,4,523,5,1,2,4,541,5,1,2,4,547,5,1,2,4,571,5,1,2,4,577,5,1,2,4,601,2,4,0,9958808991,2,3,2593,0,3,2721,0,3,3439,0,3,3697,0,3,4831,0,3,15165,0,3,547,0,3,617,0,3,663,0,3,783,0,3,975,0,3,1121,0,3,3321,0,6,3,163,5,1,3,4,167,5,0,3,4,173,5,0,3,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4]
private def certChunk33 : List ℕ := [277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,0,2,4,0,0,0,2,4,174159638925,126283291355,0,2,4,133940449131,74620980205,0,2,4,0,17833925541,2,2,4,103444674695,127764415409,0,2,4,137472362959,24918600873,0,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,5,1,2,4,541,2,4,36872704663,81936525857,0,3,627,0,3,689,0,3,743,0,3,759,0,3,835,0,3,885,0,3,1013,0,2,4,109293206189,71667997371,1,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,2,4,29649020179,48328506245,1,3,1423,0,3,1849,0,3,2011,0,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,5,1,2,4,541,2,4,79283739433,85821156895,0,3,797,0,3,899,0,3,993,0,3,1021,0,3,1165,0,3,1263,0,3,1541,0,3,2051,0,3,2253,0,3,4953,0,3,335,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,5,1,2,4,541,2,4,78795586843,107840746429,1,3,925,0,3,1063,0,3,1199,0,3,1241,0,3,1461,0,3,1615,0,3,2101,0,3,3183,0,3,3697,0,3,34859,0,3,341,2,4,0,19414871959,5,3,377,2,4,1304333625,9130335375,0,3,389,2,4,74707429559,130096960769,1,3,401,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,5,1,2,4,541,5,1,2,4,547,5,1,2,4,571,2,4,31898594253,95164773019,0,3,1489,0,3,1535,0,3,1701,0,3,2239,0,3,2935,0,3,3201,0,3,5225,0,3,7955,0,3,491,4,523,2,4,71430657587,44038962021,0,3,587,2,4,0,7598851979,2,3,689,0,3,987,0,3,1489,0,3,2601,0,3,5695,0,3,15333,0,3,169,0,3,187,4,193,5,1,2,4,211,5,1,2,4,223,0,3,1603,0,3,5423,0,3,295,0,3,1059,0,3,1069,0,3,47,2,6,108584794019,760093558133,0,3,59,5,0,4,5,1,4,4,67,5,1,4,4,73,5,1,4,4,79,5,0,4,4,83,5,0,3,4,89,5,0,3,4,97,5,1,3,4,101,5,0,3,5,1,3,4,107,5,0,3,5,0,3,4,113,5,0,3,4,127,5,1,3,4,131,5,0,3,4,137,5,0,3,5,0,3,4,149,5,0,3,5,1,3,4,157,5,1,2,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,0,4,367,1,4,337,5,1,2,4,367,1,2,4,464546713655,380016669057,0,4,331,5,1,2,4,337,5,1,2,4,367,1,2,4,189837293829,649833615139,0,2,4,310611248799,173357641305,0,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,1,2,4,0,86095310089,0,2,4,0,46780034027,0,4,331,5,1,2,4,337,5,1,2,4,367,1,2,3,0,11019171076689,0,2,3,0,9764016826947,0,4,307,5,1,2,4,313]
private def certChunk34 : List ℕ := [5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,1,2,4,101239972903,94527601937,0,2,4,311488792229,370671251075,0,2,4,551298723087,435828456297,0,2,4,0,51491516699,0,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,1,2,4,293374463977,250089762655,0,2,4,98937698955,102058514893,0,2,4,439294096513,282608545671,0,4,313,2,4,0,9784832437,0,2,4,400576092603,278377116701,0,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,1,4,367,2,4,506784328979,18277612421,0,2,4,354596078377,171129919007,0,2,4,493691657499,177223895997,0,2,4,0,65264666519,0,2,4,436532589881,90354152591,0,2,4,358247256247,88793101569,0,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,1,2,4,429125024617,108545974239,0,2,4,533637461843,316806153029,0,2,4,431181879533,401638747771,0,2,4,102805319383,205600180193,0,2,4,214091184357,40135560771,0,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,2,4,0,25144411753,0,2,3,0,11128980455077,0,2,3,0,199618369959,0,2,3,0,5495388204441,0,2,3,0,769213708955,0,2,3,0,5808803929777,0,2,4,330658471111,116017072497,0,2,4,223872253257,275819916543,0,2,4,250893600307,71700032357,0,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,1,2,4,0,64772485617,0,2,4,0,44408512939,0,2,4,0,68914217109,0,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,1,2,3,0,5581306822219,0,2,3,0,8567090991155,0,2,3,0,1801065104673,0,2,3,0,11060749482399,0,2,4,0,32168285773,1,2,4,0,600986951,0,2,4,0,48789873599,0,2,4,0,38993550033,1,2,4,0,46178713483,0,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,2,4,0,32033027701,0,2,3,0,9541442103945,0,2,3,0,3864387961089,0,2,3,0,6074773048411,0,2,3,0,2210099706341,0,2,3,0,7628494245695,0,2,3,0,3074154343197,0,2,3,0,482489416119,0,2,3,0,5150944374703,0,2,3,0,5587158038497,0,2,3,0,1741532137531,0,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,1,2,4,370224188195,55165226485,0,2,4,334809802865,347098127127,0,2,4,369050186319,291093061673,0,2,4,71315697053,48896425803,0,2,4,359031713015,383727647425,0,2,4,0,41850348579,0,2,4,86862470381,222829398651,0,2,4,261653679043,323296957013,0,2,4,107625814033,15517689975,1,2,4,143603050991,20499768713,1,2,4,0,10391178279,1,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,0,2,4,114490128737,307432231335,0,2,4,116645731097,352310312367,0,2,4,112877710051,333381381173,0,2,4,211622441309,222777563531,0,2,4,73256418087,100715634193,0,2,4,239856627669,120045817555,0,2,4,0,50563954201,0,2,4,147610093079,328267524769,0,2,4,203834111737,46621393103,0,2,4,11211080643,78477564501,1,2,4,26553442877,185874100139,1,2,4,0,1951004773,1,2,4,7951870655,55663094585,1,4,193,5,1,2,4,211,5,1,2,4,223]
private def certChunk35 : List ℕ := [5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,0,2,4,0,20081753771,0,2,4,0,16954316179,0,2,4,0,58147360321,0,2,4,0,31714838655,1,2,4,0,47565487917,0,2,4,0,28755524519,1,2,4,0,43069575701,1,2,4,0,45233815421,1,2,4,0,24398764083,1,2,4,0,5283033057,0,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,2,4,0,17858277919,0,2,3,0,6195402317935,0,2,3,0,5238065914365,0,2,3,0,5490423547415,0,2,3,0,5089218683749,0,2,3,0,2439742187341,0,2,3,0,2769584155491,0,2,3,0,1349901655537,0,2,4,0,30553148337,1,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,2,4,0,23713267381,1,2,3,0,4610674647105,0,2,3,0,178410088475,0,2,3,0,1207260098085,0,2,3,0,4135192575999,0,2,3,0,2875172631901,0,2,3,0,5134368116855,0,2,3,0,1186649869423,0,3,285,2,3,0,4855777324833,0,3,291,2,3,0,3536528604155,0,3,335,2,3,0,290270632453,0,3,377,2,3,0,1081792876267,0,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,2,4,0,15583788015,0,2,3,0,862018096097,0,2,3,0,6960883461111,0,2,3,0,0,0,2,3,0,5875707751171,0,2,3,0,4780658028139,0,2,3,0,4382445623123,0,2,3,0,4720880790913,0,2,3,0,3477969836351,0,2,3,0,1981269060973,0,2,3,0,3389873466983,0,2,3,0,2533292888661,0,3,317,2,3,0,2691342135741,0,3,325,2,3,0,1287062462963,0,3,333,2,3,0,3525723510561,0,3,393,2,3,0,2938357091039,0,3,453,2,3,0,1903206520561,0,3,511,2,3,0,266350069493,0,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,0,2,4,239999878915,351630766357,0,2,4,264599595627,181768677613,0,2,4,62218859347,43107231557,0,2,4,226155045249,38568520327,1,2,4,240515032383,265000125625,0,2,4,248380821869,345242991099,0,2,4,117591366247,164201691345,0,2,4,0,43577171027,1,2,4,144724334013,119097301035,0,2,4,68615093747,188610228645,0,2,4,21922302753,153456119271,1,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,2,4,222252472031,32235790361,0,2,3,26623985213723,34776510867389,0,2,3,25719550539907,37586657233813,0,2,3,43253817485713,22446923850487,0,2,3,37348278962479,3961126895689,0,2,3,12829481883709,5504296085931,0,2,3,14237373829335,19930134246881,0,2,3,0,1923129307523,0,2,3,15823799624077,2595859884763,0,3,287,2,3,21435662396707,8869049826293,0,3,293,2,3,14485613276465,32332530973783,0,2,4,0,3096366231,2,2,4,124748106485,205904759987,0,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4]
private def certChunk36 : List ℕ := [313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,2,4,32010765487,20518117577,0,2,3,25949270559275,19613330212653,0,2,3,17734669346067,9947073315717,0,2,3,2786103627969,19502725395783,0,2,3,14288363628031,31216197995001,0,2,3,2609442246573,18266095726011,0,3,347,2,3,30083000958247,18830085843985,0,3,355,2,3,0,3982362562067,0,3,393,2,3,13106178430973,5027864422379,0,3,405,2,3,685008517043,4795059619301,0,3,419,2,3,12329978298977,3258493833383,0,3,517,2,3,15899558141855,12775202430297,0,3,625,2,3,0,2053920672599,0,3,741,0,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,5,1,2,4,541,0,2,3,0,4103495289903,0,2,3,0,2071546692915,0,2,3,0,4515300627947,0,2,3,0,893038382685,0,2,3,0,0,0,2,3,0,990268361441,0,2,3,0,2211322610265,0,2,3,0,470714283601,0,2,3,0,4510031466443,0,3,361,2,3,0,4609971268213,0,3,369,2,3,0,2415377231343,0,3,393,2,3,0,891019400493,0,3,403,2,3,0,2577720407527,0,3,453,2,3,0,1321038061919,0,3,469,2,3,0,374927897393,0,3,487,2,3,0,3488717726123,0,3,627,2,3,0,3034615174229,0,3,793,0,3,993,0,3,1763,0,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,0,2,4,248724725693,34713689643,1,2,4,336019547733,340492766291,0,2,4,348566611821,171559605243,0,2,4,269979639999,29844874553,1,2,4,260009592961,111686007687,0,2,4,151125902291,51048405701,0,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,2,4,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,3,0,0,0,2,4,0,38206586477,1,2,4,22948180867,160637266069,1,2,4,137261909197,117762433435,0,2,4,55148568351,111081593305,1,2,4,226840919777,120093882407,0,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,0,2,3,0,6015218109551,0,2,3,0,4269043621255,0,2,3,0,5409070377569,0,2,3,0,0,0,2,3,0,5362179625013,0,2,3,0,4806018490125,0,2,3,0,2187798185061,0,2,3,0,2849372873959,0,2,3,0,5186931479129,0,2,3,0,3238880475,0,2,3,0,0,0,2,3,0,3775463829043,0,3,333,2,3,0,1033210478859,0,3,341,2,3,0,914169973445,0,3,351,2,3,0,340805362759,0,3,417,2,3,0,1016365074873,0,2,4,95494093899,25541256717,1,2,4,111754011921,193948009335,0,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5]
private def certChunk37 : List ℕ := [1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,5,1,2,4,541,0,2,3,0,1614810070417,0,2,3,0,3494533074317,0,2,3,0,2095529056981,0,2,3,0,376875229923,0,2,3,0,0,0,2,3,0,1807895727967,0,2,3,0,2009079621095,0,2,3,0,38545743855,0,2,3,0,731838355701,0,3,395,2,3,0,3981805812939,0,3,403,2,3,0,356289252305,0,3,433,2,3,0,0,0,3,445,2,3,0,382087803353,0,3,507,2,3,0,2814675965025,0,3,527,2,3,0,3163331074831,0,3,551,2,3,0,448750305045,0,3,735,0,3,973,0,3,1291,0,3,2989,0,3,205,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,5,1,2,4,541,5,1,2,4,547,5,1,2,4,571,0,2,3,45152559978825,43519464075519,0,2,3,3011668025847,21081676180929,0,2,3,19252448646353,4461126996407,0,2,3,40234703820749,38935542769307,0,2,3,32499318689557,35186101447059,0,2,3,15915578918051,35480103067765,0,2,3,0,0,0,2,3,2108304000031,14758128000217,0,3,421,2,3,18198184252583,28414401630353,0,3,451,2,3,16507232430255,22545953234121,0,3,461,2,3,28988184048949,19892047967347,0,3,517,2,3,24732246347915,5021019960269,0,3,533,2,3,13966873228049,15207813948791,0,3,587,2,3,0,0,0,3,609,2,3,0,2010774562223,0,3,731,0,3,775,0,3,825,0,3,1325,0,3,2371,0,3,5955,0,4,157,5,1,2,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,0,2,4,0,0,0,2,4,153292452991,252266704761,0,2,4,32270512647,225893588529,1,2,4,164524811023,60541351273,0,2,4,4504245589,31529719123,1,2,4,22640871531,158486100717,1,2,4,265362559153,243206665431,0,2,4,163762817715,230255364837,0,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,2,4,0,37666537487,0,2,3,0,0,0,2,3,0,7351752959139,0,2,3,0,2286477060875,0,2,3,0,5787582015219,0,2,3,0,5249336974177,0,2,3,0,6751203382111,0,2,3,0,7078609339853,0,2,3,0,6146770924423,0,2,4,178607421249,145504780999,0,2,4,205050550831,83594557257,0,2,4,56855861109,133474100275,1,2,4,139141837451,32623796685,1,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,2,4,0,24607702179,0,2,3,0,1548507214061,0,2,3,0,6591013131,0,2,3,0,0,0,2,3,0,4636884591271,0,2,3,0,4213441557231,0,2,3,0,2761537596087,0,2,3,0,5246312379917,0,2,3,0,2490290504115,0,2,3,0,41629872905,0,3,323,2,3,0,191369943227,0,3,331,2,3,0,811826296529,0,3,363,2,3,0,1403879551769,0,3,373,2,3,0,984795088087,0,3,385,2,3,0,2885375075117,0,3,467,2,3,0,644962997971,0,2,4,50513286873,147425402863,1,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2]
private def certChunk38 : List ℕ := [4,307,2,4,8020877467,56146142269,1,3,485,2,3,18186323105409,20143786466695,0,3,503,2,3,11456697198319,1524489212041,0,3,525,2,3,17531051167669,20084790308339,0,3,689,2,3,19426822732363,21846759938061,0,3,895,0,3,1157,0,3,191,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,2,4,0,17369170217,1,2,3,0,0,0,2,3,0,3538458731061,0,2,3,0,2413363880205,0,3,389,2,3,0,4115691763301,0,3,395,2,3,0,812809399015,0,3,437,2,3,0,4034275200089,0,3,449,2,3,0,666697888475,0,3,485,2,3,0,483776966513,0,3,501,2,3,0,919118588979,0,3,581,2,3,0,1586207633163,0,3,607,2,3,0,1556852112581,0,3,639,2,3,0,2789125810759,0,3,901,0,3,1287,0,3,1913,0,3,12019,0,3,215,2,4,34674427497,83232845023,1,3,227,2,4,1770440151,12393081057,1,5,1,2,4,157,2,5,0,0,0,3,249,0,2,5,0,4456229323,2,2,5,30565993989,213961957923,0,4,131,5,0,3,4,137,5,0,3,5,0,3,4,149,5,0,3,5,1,3,4,157,5,1,3,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,0,2,4,0,0,0,2,4,214745371799,120850501665,0,2,4,82158677343,249173474713,0,2,4,79554241959,250596935569,0,2,4,168943114589,278494409099,0,2,4,24058821219,168411748533,1,2,4,217699939353,164462734511,0,2,4,86384633323,90399459693,0,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,2,4,0,33400097447,0,2,3,0,5440931271003,0,2,3,0,4888808955395,0,2,3,0,2092917070891,0,2,3,0,6251126226505,0,2,3,0,2093236227703,0,2,3,0,2520143404693,0,3,325,2,3,0,2597725260511,0,2,4,89088900393,158465600543,0,2,4,43585270215,77432167537,1,2,4,140937128061,95555509099,0,2,4,16896668035,118276676245,1,2,4,0,3954731355,4,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,2,4,73302361729,165886881159,0,2,3,36362296244055,363969217377,0,2,3,6996498306735,8696848637641,0,2,3,1513686579961,10595806059727,0,2,3,0,0,0,2,3,0,0,0,3,441,2,3,10768676989381,6282038387811,0,3,473,2,3,24935567647581,12219111716747,0,3,483,2,3,21599397830415,23415273265513,0,3,547,2,3,8641290118705,1807219821399,0,3,565,2,3,1266403296227,8864823073589,0,3,625,2,3,8795794216841,7055504319679,0,3,651,2,3,0,2659618228829,0,3,793,0,3,843,0,3,903,0,3,1541,0,3,3165,0,3,231,2,4,138856271379,18750235269,1,3,249,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,2,4,0,13704264017,4,3,957,0,3,1009,0,3,1221,0,3,1323,0,3,2079,0,3,2469,0,3,3073,0,3,295,2,4,5799952529,40599667703,1,3,317,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5]
private def certChunk39 : List ℕ := [1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,2,4,117042455983,42944104393,1,3,1161,0,3,1255,0,3,1531,0,3,2035,0,3,2233,0,3,4851,0,3,6557,0,3,343,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,5,1,2,4,541,5,1,2,4,547,5,1,2,4,571,2,4,103557201317,102507638659,0,3,917,0,3,935,0,3,993,0,3,1155,0,3,1317,0,3,1367,0,3,1637,0,3,1835,0,3,2489,0,3,4163,0,3,5087,0,3,359,0,3,457,0,3,539,0,3,119,2,5,85155814605,101541808539,1,3,125,4,151,5,1,2,4,157,5,1,2,4,163,5,1,2,4,181,0,3,539,0,3,617,0,3,729,0,3,131,5,0,3,4,137,5,0,3,5,0,3,4,149,5,0,3,5,1,3,4,157,5,1,3,4,163,5,1,3,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,0,2,4,161599462341,204977521251,0,2,4,78309887091,243421959973,0,4,457,5,1,2,4,463,5,1,2,4,487,0,2,3,0,0,0,2,3,0,0,0,2,4,228084972591,192628221257,0,2,4,170326783031,132991364481,0,2,4,83037206463,83550963257,0,2,4,56709586917,152104689475,1,2,4,171256531419,74291676413,0,2,4,96351791105,11737077767,0,2,4,107917410979,128627315317,0,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,2,4,0,12299183295,1,3,467,2,3,0,0,0,3,483,2,3,0,3340878903187,0,3,519,2,3,0,5192536882811,0,3,565,2,3,0,1726043304675,0,3,579,2,3,0,3048912931249,0,3,675,0,3,699,0,3,795,0,2,4,102367714193,149664268535,0,2,4,23763364063,166343548441,1,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,5,1,2,4,541,2,4,80648506373,21583746083,0,2,3,13616267527215,477593214281,0,3,509,2,3,5911731576115,41382121032805,0,3,539,2,3,24246336400875,1770027794797,0,3,547,2,3,6350501951069,3007887703179,0,3,585,2,3,0,0,0,3,609,0,3,667,0,3,747,0,3,773,0,3,949,0,3,1001,0,3,1211,0,3,1309,0,3,2045,0,3,2423,0,3,281,2,4,69417442811,2851131869,1,3,311,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,5,1,2,4,541,5,1,2,4,547,5,1,2,4,571,0,3,715,0,3,725,0,3,761,0,3,853,0,3,937,0,3,963,0,3,1089,0,3,1173,0,3,1409,0,3,1825,0,3,1983,0,3,3813,0,3,4791,0,3,28145,0,3,337,5,1,2,4,367,2,4,123146001065,15649733279,0,3,117649,0,3,395,2,4,1539928331,10779498317,0,3,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,5,1,2,4,541,5,1]
private def certChunk40 : List ℕ := [2,4,547,5,1,2,4,571,5,1,2,4,577,5,1,2,4,601,0,3,2183,0,3,2273,0,3,2751,0,3,2915,0,3,3575,0,3,7211,0,3,30815,0,3,240551,0,3,633,0,3,741,0,3,911,0,3,1035,0,3,2675,0,3,26897,0,3,135,2,5,85193207669,69007658035,2,3,141,4,149,5,0,3,5,1,3,4,157,5,1,3,4,163,5,1,3,4,167,5,0,3,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,5,1,2,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,0,2,4,0,363624949,0,2,4,0,23030924995,0,4,457,5,1,2,4,463,5,1,2,4,487,2,4,0,0,0,2,3,0,0,0,2,3,0,0,0,2,4,0,29632067775,0,2,4,0,90158151,1,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,0,2,3,0,7424670029401,0,2,3,0,4553336620673,0,2,3,0,2592361637975,0,3,473,2,3,0,0,0,3,487,2,3,0,5634374842083,0,3,523,2,3,0,1210359106379,0,2,4,0,27868056597,2,2,4,0,22751011243,2,2,4,0,4667342961,2,2,4,0,22010966515,3,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,2,4,0,22834445177,1,3,591,0,3,601,0,3,647,0,3,675,0,3,749,0,3,851,0,3,883,0,3,1125,0,3,1197,0,3,1509,0,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,2,4,0,16782312193,0,3,655,0,3,705,0,3,719,0,3,787,0,3,831,0,3,943,0,3,1111,0,3,1167,0,3,1627,0,3,1783,0,3,2579,0,3,3071,0,3,287,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,5,1,2,4,541,5,1,2,4,547,0,3,605,0,3,629,0,3,691,0,3,745,0,3,761,0,3,837,0,3,887,0,3,1015,0,3,1215,0,3,1283,0,3,1857,0,3,2063,0,3,3209,0,3,4011,0,3,293,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,2,4,0,2287076917,1,3,791,0,3,809,0,3,897,0,3,953,0,3,1105,0,3,1343,0,3,1427,0,3,2181,0,3,2469,0,3,4311,0,3,5891,0,3,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,2,4,0,13306954699,2,3,1241,0,3,1285,0,3,1521,0,3,1691,0,3,2231,0,3,3487,0,3,4113,0,3]
private def certChunk41 : List ℕ := [794217,0,3,381,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,5,1,2,4,541,2,4,0,395078213,1,3,1389,0,3,1727,0,3,2113,0,3,2247,0,3,3087,0,3,3873,0,3,8695,0,3,421,2,4,0,11583823001,4,3,517,4,523,5,1,2,4,541,5,1,2,4,547,5,1,2,4,571,5,1,2,4,577,5,1,2,4,601,0,3,4867,0,3,5341,0,3,9045,0,3,11071,0,3,37277,0,3,627,0,3,911,0,3,1011,0,3,1323,0,3,1983,0,3,2693,0,3,165,2,5,13327092221,93289645547,2,3,191,4,193,5,1,2,4,211,0,3,13525,0,3,267,4,271,5,1,2,4,277,5,1,2,4,283,5,1,2,4,307,5,1,2,4,313,5,1,2,4,331,5,1,2,4,337,5,1,2,4,367,5,1,2,4,373,5,1,2,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,0,3,587,0,3,627,0,3,637,0,3,691,0,3,723,0,3,807,0,3,927,0,3,967,0,3,1261,0,3,1353,0,3,1767,0,3,1985,0,3,4377,0,3,6569,0,3,13771,0,3,393,4,397,5,1,2,4,421,5,1,2,4,433,5,1,2,4,457,5,1,2,4,463,5,1,2,4,487,5,1,2,4,523,0,3,2021,0,3,2571,0,3,2773,0,3,4173,0,3,5749,0,3,32567,0,3,909,0,3,1203,0,3,3677,0,3,61,5,1,2,4,67,5,1,2,4,73,5,1,2,4,97,5,1,2,4,103,5,1,2,4,127,0,3,151,0,3,165,0,3,369,0,3,665,0,3,16407,0,3,71,4,73,5,1,3,4,79,5,0,3,4,83,5,0,3,4,89,5,0,3,4,97,5,1,2,4,103,5,1,2,4,127,5,1,2,4,151,5,1,2,4,157,5,1,2,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,0,4,211,2,5,47948424603,65367086909,0,4,193,5,1,2,4,211,5,1,2,2,5,0,312508457,2,3,263,0,3,297,0,4,181,5,1,2,4,193,5,1,2,4,211,2,5,8431697257,1902564831,2,3,361,0,3,411,0,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,0,3,335,0,3,393,0,3,455,0,3,627,0,4,157,5,1,2,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,0,3,367,0,3,437,0,3,513,0,3,745,0,3,901,0,3,161,4,163,5,1,2,4,181,5,1,2,4,193,5,1,2,4,211,5,1,2,4,223,5,1,2,4,241,0,3,575,0,3,673,0,3,955,0,3,1415,0,3,9951,0,3,227,4,241,0,3,263,0,3,363,0,3,515,0,3,2201,0,3,71,0,3,211,5,1,2,4,223,5,1,2,0,3,3755,0,3,79971,0,3,215,0]
private def certAll : List ℕ := certChunk0 ++ certChunk1 ++ certChunk2 ++ certChunk3 ++ certChunk4 ++ certChunk5 ++ certChunk6 ++ certChunk7 ++ certChunk8 ++ certChunk9 ++ certChunk10 ++ certChunk11 ++ certChunk12 ++ certChunk13 ++ certChunk14 ++ certChunk15 ++ certChunk16 ++ certChunk17 ++ certChunk18 ++ certChunk19 ++ certChunk20 ++ certChunk21 ++ certChunk22 ++ certChunk23 ++ certChunk24 ++ certChunk25 ++ certChunk26 ++ certChunk27 ++ certChunk28 ++ certChunk29 ++ certChunk30 ++ certChunk31 ++ certChunk32 ++ certChunk33 ++ certChunk34 ++ certChunk35 ++ certChunk36 ++ certChunk37 ++ certChunk38 ++ certChunk39 ++ certChunk40 ++ certChunk41

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem root_cert_ok :
    checkCert 25000 13125 24992 21 7 true true certAll = some [] := by
  decide +kernel

private theorem no_weird_47528b7e :
    ¬ ValidState 13125 24992 21 7 true true :=
  checkCert_sound 25000 (by decide) (by decide) root_cert_ok

end OddWeird47528b7e

open OddWeird47528b7e Finset

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro n hn ho ha hproper h3 hcard h9 h5 h7 h11 hv5 hv7
  by_contra hno
  have hn_pos : 0 < n := ho.pos
  have hp3 : (3 : ℕ).Prime := by decide
  have hp5 : (5 : ℕ).Prime := by decide
  have hp7 : (7 : ℕ).Prime := by decide
  have hv3 : n.factorization 3 = 1 := by
    have hge := hp3.factorization_pos_of_dvd hn_pos.ne' h3
    have hlt : ¬ 2 ≤ n.factorization 3 := fun h =>
      h9 ((hp3.pow_dvd_iff_le_factorization hn_pos.ne').mpr h)
    omega
  -- Extract the sorted list of prime factors >= 13
  let ps : List ℕ := (n.primeFactors.filter (13 ≤ ·)).sort (· ≤ ·)
  let ys : List (ℕ × ℕ) := ps.map fun p => (p, n.factorization p)
  have hps_mem : ∀ p, p ∈ ps ↔ p ∈ n.primeFactors ∧ 13 ≤ p := by
    intro p; simp [ps]
  have hsmall_pf : n.primeFactors.filter (· < 13) = {3, 5, 7} := by
    ext p
    simp only [mem_filter, Nat.mem_primeFactors, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨hp, hpdvd, _⟩, hplt⟩
      have hne2 : p ≠ 2 := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hpdvd)
      have hne11 : p ≠ 11 := fun h => by subst h; exact h11 hpdvd
      interval_cases p <;> first | (exfalso; revert hp; decide) | simp_all
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨hp3, h3, hn_pos.ne'⟩, by decide⟩
      · exact ⟨⟨hp5, h5, hn_pos.ne'⟩, by decide⟩
      · exact ⟨⟨hp7, h7, hn_pos.ne'⟩, by decide⟩
  have hlen : ys.length = 7 := by
    have hsplit : (n.primeFactors.filter (· < 13)).card + (n.primeFactors.filter (13 ≤ ·)).card =
        n.primeFactors.card := by
      simpa [not_lt] using Finset.card_filter_add_card_filter_not (s := n.primeFactors) (p := (· < 13))
    rw [hcard, hsmall_pf] at hsplit
    have h3card : ({3, 5, 7} : Finset ℕ).card = 3 := by decide
    rw [h3card] at hsplit
    simp only [ys, List.length_map, ps, Finset.length_sort]
    omega
  have hps_sorted : ps.Pairwise (· < ·) := by
    have hnd := Finset.sort_nodup (n.primeFactors.filter (13 ≤ ·)) (· ≤ ·)
    have hle := Finset.pairwise_sort (n.primeFactors.filter (13 ≤ ·)) (· ≤ ·)
    exact (List.pairwise_iff_get.mpr fun i j hij => lt_of_le_of_ne
      (List.pairwise_iff_get.mp hle i j hij)
      (fun h => (Nat.ne_of_lt hij) (Fin.ext_iff.mp ((List.nodup_iff_injective_get.mp hnd) h))))
  have ht13 : TailFits 13 ys := by
    have haux : ∀ (l : List ℕ) (a : ℕ), l.Pairwise (· < ·) →
        (∀ p ∈ l, a ≤ p ∧ p ∈ n.primeFactors) →
        TailFits a (l.map fun p => (p, n.factorization p)) := by
      intro l
      induction l with
      | nil => intro _ _ _; trivial
      | cons p l ihl =>
        intro a hpw hmem
        obtain ⟨hap, hpf⟩ := hmem p (by simp)
        obtain ⟨hp, hpdvd, _⟩ := Nat.mem_primeFactors.mp hpf
        have hpodd : Odd p := ho.of_dvd_nat hpdvd
        have hepos : 0 < n.factorization p := hp.factorization_pos_of_dvd hn_pos.ne' hpdvd
        refine ⟨hap, hp, hpodd, hepos, ihl (p + 2) (List.pairwise_cons.mp hpw).2 ?_⟩
        intro q hq
        have hlt := (List.pairwise_cons.mp hpw).1 q hq
        have hqpf := (hmem q (List.mem_cons_of_mem _ hq)).2
        have hqodd : Odd q := ho.of_dvd_nat (Nat.mem_primeFactors.mp hqpf).2.1
        have h1 := Nat.odd_iff.mp hpodd
        have h2 := Nat.odd_iff.mp hqodd
        exact ⟨by omega, hqpf⟩
    exact haux ps 13 hps_sorted fun p hp =>
      let ⟨hpf, h13⟩ := (hps_mem p).mp hp
      ⟨h13, hpf⟩
  -- Prove n = 13125 * prodList ys
  have hn_eq : n = 13125 * prodList ys := by
    have hprod_pf : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
      Nat.prod_factorization_pow_eq_self hn_pos.ne'
    have hsplit_prod : (∏ p ∈ n.primeFactors.filter (· < 13), p ^ n.factorization p) *
        (∏ p ∈ n.primeFactors.filter (13 ≤ ·), p ^ n.factorization p) = n := by
      simpa [not_lt, hprod_pf] using Finset.prod_filter_mul_prod_filter_not n.primeFactors (· < 13)
        (fun p => p ^ n.factorization p)
    have hsmall_prod : ∏ p ∈ n.primeFactors.filter (· < 13), p ^ n.factorization p = 13125 := by
      rw [hsmall_pf]
      have h35 : (3 : ℕ) ∉ ({5, 7} : Finset ℕ) := by decide
      have h57 : (5 : ℕ) ∉ ({7} : Finset ℕ) := by decide
      rw [Finset.prod_insert h35, Finset.prod_insert h57, Finset.prod_singleton, hv3, hv5, hv7]
      decide
    have hbig_prod : ∏ p ∈ n.primeFactors.filter (13 ≤ ·), p ^ n.factorization p = prodList ys := by
      have hps_toFinset : ps.toFinset = n.primeFactors.filter (13 ≤ ·) := by
        ext x; simp [ps]
      have hps_nd : ps.Nodup := Finset.sort_nodup (n.primeFactors.filter (13 ≤ ·)) (· ≤ ·)
      have h1 : ∀ l : List ℕ, l.Nodup →
          (∏ p ∈ l.toFinset, p ^ n.factorization p) = (l.map fun p => p ^ n.factorization p).prod := by
        intro l hnd
        induction l with
        | nil => simp
        | cons a l ihl =>
          obtain ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
          rw [List.toFinset_cons, Finset.prod_insert (by simpa using ha), ihl hnd', List.map_cons, List.prod_cons]
      rw [← hps_toFinset, h1 ps hps_nd]
      have h2 : ∀ l : List ℕ, (l.map fun p => p ^ n.factorization p).prod =
          prodList (l.map fun p => (p, n.factorization p)) := by
        intro l; induction l with
        | nil => simp [prodList]
        | cons a l ihl => simp [prodList, ihl]
      exact h2 ps
    rw [← hsplit_prod, hsmall_prod, hbig_prod]
  -- Upgrade TailFits 13 ys -> TailFits 21 ys using primitive abundancy on 13, 17, 19
  have ht21 : TailFits 21 ys := by
    cases hys : ys with
    | nil => rw [hys] at hlen; simp at hlen
    | cons y ys' =>
      rw [hys] at ht13 hlen hn_eq
      obtain ⟨p, e⟩ := y
      obtain ⟨h13p, hp, hpodd, he, ht'⟩ := ht13
      have h21p : 21 ≤ p := by
        by_contra! hlt
        have hmp_dvd : 13125 * p ∣ n := by
          rw [hn_eq]
          apply mul_dvd_mul_left
          simp only [prodList]
          exact dvd_mul_of_dvd_left (dvd_pow_self p he.ne') _
        have hmp_lt : 13125 * p < n := by
          rw [hn_eq]
          apply Nat.mul_lt_mul_of_pos_left _ (by decide)
          simp only [prodList]
          cases ys' with
          | nil => simp at hlen
          | cons y2 ys2 =>
            obtain ⟨q, e2⟩ := y2
            have hq1 : 1 < q ^ e2 := one_lt_pow₀ ht'.2.1.one_lt ht'.2.2.2.1.ne'
            have hp2_gt1 : 1 < prodList ((q, e2) :: ys2) := by
              simp only [prodList]
              exact lt_of_lt_of_le hq1 (Nat.le_mul_of_pos_right _ (prodList_pos ht'.2.2.2.2))
            calc p = p * 1 := (mul_one p).symm
              _ < p * prodList ((q, e2) :: ys2) := Nat.mul_lt_mul_of_pos_left hp2_gt1 hp.pos
              _ ≤ p ^ e * prodList ((q, e2) :: ys2) :=
                  Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_right hp.pos he)
        have hdef_mp := hproper (13125 * p) (Nat.mem_properDivisors.mpr ⟨hmp_dvd, hmp_lt⟩)
        have hlt_mp : ∑ d ∈ (13125 * p).divisors, d < 2 * (13125 * p) := by
          have h1 : ∑ d ∈ (13125 * p).properDivisors, d < 13125 * p := hdef_mp
          rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
          omega
        have hcop_13125_p : Nat.Coprime 13125 p :=
          (hp.coprime_iff_not_dvd.mpr fun hd => by
            have hfac : 13125 = 3 * 5 ^ 4 * 7 := by decide
            rw [hfac] at hd
            rcases hp.dvd_mul.mp hd with h1 | h7'
            · rcases hp.dvd_mul.mp h1 with h3' | h5'
              · have := (Nat.prime_dvd_prime_iff_eq hp hp3).mp h3'; omega
              · have := (Nat.prime_dvd_prime_iff_eq hp hp5).mp (hp.dvd_of_dvd_pow h5'); omega
            · have := (Nat.prime_dvd_prime_iff_eq hp hp7).mp h7'; omega).symm
        rw [hcop_13125_p.sum_divisors_mul, sum_divisors_13125, sum_divisors_prime_eq hp] at hlt_mp
        have hpodd' := Nat.odd_iff.mp hpodd
        omega
      exact ⟨h21p, hp, hpodd, he, ht'⟩
  have hE := excess_eq_2_or_14 ht21 hlen (hn_eq ▸ hn) (hn_eq ▸ ha) (hn_eq ▸ hno)
  have hcop21 : ∀ q, q.Prime → q ∣ 13125 → q < 21 := by
    intro q hq hd
    have hfac : 13125 = 3 * 5 ^ 4 * 7 := by decide
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with h1 | h7
    · rcases hq.dvd_mul.mp h1 with h3' | h5'
      · have := (Nat.prime_dvd_prime_iff_eq hq hp3).mp h3'; omega
      · have := (Nat.prime_dvd_prime_iff_eq hq hp5).mp (hq.dvd_of_dvd_pow h5'); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq hp7).mp h7; omega
  exact no_weird_47528b7e ⟨ys, ht21, hlen, hn_eq ▸ hn, hn_eq ▸ hproper, hcop21,
    sum_divisors_13125, (by decide), (by decide), (by decide), (by decide),
    hE.imp (fun h => ⟨rfl, h⟩) (fun h => ⟨rfl, h⟩)⟩
