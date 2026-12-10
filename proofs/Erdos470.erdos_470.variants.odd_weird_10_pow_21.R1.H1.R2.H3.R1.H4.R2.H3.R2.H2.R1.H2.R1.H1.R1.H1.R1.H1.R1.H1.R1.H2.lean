import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Forall2
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace OddWeirdSubproblems

open Finset

abbrev Coordinates := List (ℕ × ℕ)

def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e + p ^ (e + 1)

theorem powerSum_eq_sum (p e : ℕ) : powerSum p e = ∑ i ∈ range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih => rw [powerSum, sum_range_succ, ih]

def number (fs : Coordinates) : ℕ := (fs.map fun (p, e) => p ^ e).prod

def divisorSum (fs : Coordinates) : ℕ := (fs.map fun (p, e) => powerSum p e).prod

def index (p e : ℕ) : ℚ := (powerSum p e : ℚ) / (p : ℚ) ^ e

def limitingIndex (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

structure Slot where
  prime : ℕ
  exponent : ℕ
  fixed : Bool

def Slot.Fits (s : Slot) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.prime = x.1 ∧ s.exponent ≤ x.2 ∧ (s.fixed = true → s.exponent = x.2)

def Slot.upper (s : Slot) : ℚ :=
  if s.fixed then index s.prime s.exponent else limitingIndex s.prime

def TailFits : ℕ → Coordinates → Prop
  | _, [] => True
  | p, (q, e) :: qs => p ≤ q ∧ 2 < q ∧ q.Prime ∧ Odd q ∧ 0 < e ∧ TailFits (q + 2) qs

def tailUpper : ℕ → ℕ → ℚ
  | _, 0 => 1
  | p, r + 1 => limitingIndex p * tailUpper (p + 2) r

theorem index_le_limitingIndex {p e : ℕ} (hp : 1 < p) :
    index p e ≤ limitingIndex p := by
  have hpq : (1 : ℚ) < p := by exact_mod_cast hp
  have hpow : (0 : ℚ) < (p : ℚ) ^ e := pow_pos (by linarith) _
  unfold index limitingIndex
  rw [powerSum_eq_sum]
  push_cast
  rw [div_le_div_iff₀ hpow (sub_pos.mpr hpq), geom_sum_mul, pow_succ]
  linarith

theorem limitingIndex_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) :
    limitingIndex q ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold limitingIndex
  rw [div_le_div_iff₀ (sub_pos.mpr (hp'.trans_le hpq')) (sub_pos.mpr hp')]
  nlinarith

theorem index_nonneg (p e : ℕ) : 0 ≤ index p e := by unfold index; positivity

theorem limitingIndex_nonneg {p : ℕ} (hp : 1 < p) : 0 ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  exact div_nonneg (by positivity) (sub_nonneg.mpr hp'.le)

theorem coordinate_index_eq (xs : Coordinates) :
    (xs.map fun x => index x.1 x.2).prod = (divisorSum xs : ℚ) / (number xs : ℚ) := by
  induction xs with
  | nil => simp [divisorSum, number]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    simp only [List.map_cons, List.prod_cons, ih]
    simp only [index, divisorSum, number, List.map_cons, List.prod_cons, Nat.cast_mul,
      Nat.cast_pow, div_mul_div_comm]

theorem coordinate_prod_nonneg (xs : Coordinates) :
    0 ≤ (xs.map fun x => index x.1 x.2).prod := by
  induction xs with
  | nil => norm_num
  | cons x xs ih => exact mul_nonneg (index_nonneg _ _) ih

def PrimeCoordinates (xs : Coordinates) : Prop :=
  (∀ x ∈ xs, x.1.Prime) ∧ xs.Pairwise (fun x y => x.1 < y.1)

theorem number_cons (x : ℕ × ℕ) (xs : Coordinates) :
    number (x :: xs) = x.1 ^ x.2 * number xs := rfl

theorem number_append (xs ys : Coordinates) : number (xs ++ ys) = number xs * number ys := by
  simp [number, List.prod_append]

theorem divisorSum_append (xs ys : Coordinates) :
    divisorSum (xs ++ ys) = divisorSum xs * divisorSum ys := by
  simp [divisorSum, List.prod_append]

theorem number_pos {xs : Coordinates} (h : ∀ x ∈ xs, Nat.Prime x.1) : 0 < number xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [number_cons]
    exact Nat.mul_pos (pow_pos (h x (by simp)).pos _)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem divisorSum_eq {xs : Coordinates} (hs : PrimeCoordinates xs) :
    divisorSum xs = ∑ d ∈ (number xs).divisors, d := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    obtain ⟨hp, hlt⟩ := hs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hlt
    have hp' : ∀ y ∈ xs, Nat.Prime y.1 := fun y hy => hp y (List.mem_cons_of_mem _ hy)
    have hcop : (x.1 ^ x.2).Coprime (number xs) := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro m hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      exact Nat.coprime_pow_primes _ _ (hp x (by simp)) (hp' y hy) (horder y hy).ne
    rw [number_cons, hcop.sum_divisors_mul, ← ih ⟨hp', htail⟩,
      ← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow (hp x (by simp))]
    change powerSum x.1 x.2 * divisorSum xs = _
    rw [powerSum_eq_sum]

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

structure Box where
  slots : List Slot
  next : ℕ
  remaining : ℕ

def Box.Matches (b : Box) (xs ys : Coordinates) : Prop :=
  List.Forall₂ Slot.Fits b.slots xs ∧ TailFits b.next ys ∧ ys.length = b.remaining

def Box.Closed (b : Box) : Prop :=
  ∀ xs ys, b.Matches xs ys → PrimeCoordinates (xs ++ ys) →
    (number (xs ++ ys)).Weird →
    (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) → False

def Box.upper (b : Box) : ℚ := (b.slots.map Slot.upper).prod * tailUpper b.next b.remaining

theorem primeCoordinates_left {xs ys : Coordinates} (h : PrimeCoordinates (xs ++ ys)) :
    PrimeCoordinates xs :=
  ⟨fun x hx => h.1 x (List.mem_append_left _ hx), (List.pairwise_append.mp h.2).1⟩

def tightlySorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: as => decide (a < b) && tightlySorted (b :: as)

theorem tightlySorted_pairwise {ds : List ℕ} (h : tightlySorted ds = true) :
    ds.Pairwise (· < ·) := by
  induction ds with
  | nil => exact .nil
  | cons a ds ih =>
    cases ds with
    | nil => exact .cons (by simp) .nil
    | cons b ds =>
      simp only [tightlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
      have hpw := ih h.2
      refine .cons ?_ hpw
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h.1
      · exact h.1.trans ((List.pairwise_cons.mp hpw).1 c hc)

theorem tightlySorted_nodup {ds : List ℕ} (h : tightlySorted ds = true) : ds.Nodup :=
  (tightlySorted_pairwise h).imp Nat.ne_of_lt

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def Box.ClosedBelow (b : Box) (B : ℕ) : Prop :=
  ∀ xs ys, b.Matches xs ys → PrimeCoordinates (xs ++ ys) →
    number (xs ++ ys) < B → (number (xs ++ ys)).Weird →
    (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) → False

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def RankFloor : List ℕ → Coordinates → Prop
  | [], _ => True
  | _ :: _, [] => True
  | p :: ps, x :: xs => p ≤ x.1 ∧ RankFloor ps xs

def gapOk (lo hi : ℕ) : Bool :=
  (List.range (hi - lo)).all (fun j => decide ((lo + j).minFac ≠ lo + j))

def floorSteps : List ℕ → Bool
  | p :: q :: ps => gapOk (p + 2) q && floorSteps (q :: ps)
  | _ => true

theorem no_prime_of_gapOk {lo hi q : ℕ} (h : gapOk lo hi = true)
    (hlo : lo ≤ q) (hhi : q < hi) (hp : q.Prime) : False := by
  simp only [gapOk, List.all_eq_true, decide_eq_true_eq] at h
  have hn := h (q - lo) (List.mem_range.mpr (by omega))
  rw [show lo + (q - lo) = q by omega] at hn
  exact hn hp.minFac_eq

theorem tailFits_weaken {p q : ℕ} {xs : Coordinates} (hp : p ≤ q) (h : TailFits q xs) :
    TailFits p xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨r, e⟩ := x
    obtain ⟨hlo, hpos, hprime, hodd, he, ht⟩ := h
    exact ⟨hp.trans hlo, hpos, hprime, hodd, he, ht⟩

theorem tailFits_gap {p q : ℕ} {xs : Coordinates} (h : gapOk p q = true) (ht : TailFits p xs) :
    TailFits q xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨r, e⟩ := x
    obtain ⟨hlo, hpos, hprime, hodd, he, hx⟩ := ht
    have hq : q ≤ r := Nat.le_of_not_gt fun hlt => no_prime_of_gapOk h hlo hlt hprime
    exact ⟨hq, hpos, hprime, hodd, he, hx⟩

theorem rankFloor_of_steps {p : ℕ} {ps : List ℕ} {xs : Coordinates}
    (hsteps : floorSteps (p :: ps) = true) (ht : TailFits p xs) : RankFloor (p :: ps) xs := by
  induction ps generalizing p xs with
  | nil =>
    cases xs with
    | nil => trivial
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      exact ⟨ht.1, trivial⟩
  | cons r ps ih =>
    cases xs with
    | nil => trivial
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hpq, _, _, _, _, ht⟩ := ht
      obtain ⟨hg, hnext⟩ := Bool.and_eq_true_iff.mp hsteps
      refine ⟨hpq, ih hnext ?_⟩
      exact tailFits_gap hg (tailFits_weaken (by omega : p + 2 ≤ q + 2) ht)

theorem one_le_limitingIndex {p : ℕ} (hp : 1 < p) : 1 ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  unfold limitingIndex
  rw [le_div_iff₀ (sub_pos.mpr hp')]
  linarith

theorem floorIndex_ge_one {ps : List ℕ} (hp : ∀ p ∈ ps, 1 < p) :
    1 ≤ (ps.map limitingIndex).prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (one_le_limitingIndex (hp p (by simp)))
      (ih (fun q hq => hp q (by simp [hq])))

theorem floorIndex_upper {ps : List ℕ} {xs : Coordinates}
    (hr : RankFloor ps xs) (hlen : xs.length ≤ ps.length)
    (hp : ∀ p ∈ ps, 1 < p) :
    (xs.map fun x => index x.1 x.2).prod ≤ (ps.map limitingIndex).prod := by
  induction ps generalizing xs with
  | nil =>
    have hn : xs = [] := by simpa using hlen
    simp [hn]
  | cons p ps ih =>
    cases xs with
    | nil => exact floorIndex_ge_one hp
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hpq, ht⟩ := hr
      have hp' := hp p (by simp)
      have hq : 1 < q := hp'.trans_le hpq
      exact mul_le_mul ((index_le_limitingIndex hq).trans (limitingIndex_antitone hp' hpq))
        (ih ht (by simpa using hlen) (fun r hr => hp r (by simp [hr])))
        (coordinate_prod_nonneg _) (limitingIndex_nonneg hp')

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ} (hv : v ∉ D)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x)
    (htouch : a + v ≤ b + 1) :
    ∀ x, a ≤ x → x ≤ b + v → ∃ t ⊆ insert v D, ∑ d ∈ t, d = x := by
  intro x ha hb
  by_cases hx : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x ha hx
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · obtain ⟨t, ht, hs⟩ := hcover (x - v) (by omega) (by omega)
    refine ⟨insert v t, Finset.insert_subset_insert _ ht, ?_⟩
    rw [Finset.sum_insert (fun h => hv (ht h)), hs]
    omega

theorem subsetSumIntervalReflect {D : Finset ℕ} {a b : ℕ}
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x)
    (hab : a ≤ b) (hb : b ≤ ∑ d ∈ D, d) :
    ∀ x, (∑ d ∈ D, d) - b ≤ x → x ≤ (∑ d ∈ D, d) - a →
      ∃ t ⊆ D, ∑ d ∈ t, d = x := by
  intro x hlow hhigh
  obtain ⟨t, ht, hs⟩ := hcover ((∑ d ∈ D, d) - x) (by omega) (by omega)
  refine ⟨D \ t, Finset.sdiff_subset, ?_⟩
  have htotal := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

def bitsStep (bits value : ℕ) : ℕ := bits ||| (bits <<< value)

def subsetBits : List ℕ → ℕ
  | [] => 1
  | w :: ws => bitsStep (subsetBits ws) w

theorem testBit_subsetBits {ds : List ℕ} (hnodup : ds.Nodup) {x : ℕ}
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
  let mask := ((1 : ℕ) <<< (b + 1 - a)) - 1
  decide (((subsetBits ds >>> a) &&& mask) = mask)

theorem cover_of_bitIntervalOk {ds : List ℕ} {a b : ℕ}
    (hnodup : ds.Nodup) (h : bitIntervalOk ds a b = true) :
    Covered ds.toFinset a b := by
  intro x hlo hhi
  simp only [bitIntervalOk, Nat.one_shiftLeft, decide_eq_true_eq] at h
  have hb := congrArg (fun k : ℕ => k.testBit (x - a)) h
  have hj : x - a < b + 1 - a := by omega
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    decide_eq_true hj, Bool.and_true] at hb
  rw [show a + (x - a) = x by omega] at hb
  exact testBit_subsetBits hnodup hb

def growIntervalOk (a : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, w :: ws => decide (a + w ≤ b + 1) && growIntervalOk a (b + w) ws

theorem cover_of_growIntervalOk {ds ws : List ℕ} {a b : ℕ}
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
      ext d
      simp
    rw [heq']
    exact subsetSumIntervalInsert hnot hcover h.1

theorem cover_mono {D E : Finset ℕ} {a b : ℕ} (hDE : D ⊆ E)
    (h : Covered D a b) : Covered E a b := by
  intro x hx hy
  obtain ⟨t, ht, hs⟩ := h x hx hy
  exact ⟨t, ht.trans hDE, hs⟩

def divisorListOk (n : ℕ) (ds : List ℕ) : Bool :=
  tightlySorted ds && ds.all (fun d => decide (d ∣ n ∧ d < n))

theorem divisorListOk_sound {n : ℕ} {ds : List ℕ} (h : divisorListOk n ds = true) :
    ds.Nodup ∧ ds.toFinset ⊆ n.properDivisors := by
  simp only [divisorListOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨tightlySorted_nodup h.1, fun d hd => Nat.mem_properDivisors.mpr (h.2 d (List.mem_toFinset.mp hd))⟩

theorem cover_of_validated_growth {n a b : ℕ} {ds ws : List ℕ}
    (hd : divisorListOk n (ds ++ ws) = true)
    (hb : bitIntervalOk ds a b = true) (hg : growIntervalOk a b ws = true) :
    Covered n.properDivisors a (b + ws.sum) := by
  obtain ⟨hnodup, hsub⟩ := divisorListOk_sound hd
  exact cover_mono hsub (cover_of_growIntervalOk hnodup
    (cover_of_bitIntervalOk (List.nodup_append.mp hnodup).1 hb) hg)

theorem sum_toFinset_of_nodup {ds : List ℕ} (h : ds.Nodup) :
    ∑ d ∈ ds.toFinset, d = ds.sum := by
  simpa using List.sum_toFinset (fun x : ℕ => x) h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

structure IntervalSource where
  kind : ℕ
  low : ℕ
  high : ℕ

structure CoreCoverage where
  proper : List ℕ
  small : List ℕ
  growing : List ℕ
  seedLo : ℕ
  seedHi : ℕ
  central : List IntervalSource

def IntervalSource.ok (n : ℕ) (c : CoreCoverage) (t : IntervalSource) : Bool :=
  if t.kind = 0 then
    divisorListOk n (c.small ++ c.growing) &&
      bitIntervalOk c.small c.seedLo c.seedHi &&
      growIntervalOk c.seedLo c.seedHi c.growing &&
      decide (c.seedLo ≤ t.low ∧ t.high ≤ c.seedHi + c.growing.sum)
  else if t.kind = 1 then
    divisorListOk n c.small && bitIntervalOk c.small t.low t.high
  else if t.kind = 2 then
    divisorListOk n c.proper && tightlySorted c.small &&
      decide (c.small = c.proper.take c.small.length) &&
      bitIntervalOk c.small t.low t.high &&
      decide (t.low ≤ t.high ∧ t.high ≤ c.proper.sum)
  else false

end OddWeirdSubproblems

namespace OddWeirdSubproblems

structure BranchPruning where
  verify : Box → List ℕ → Option (Bool × List ℕ)
  sound : ∀ {b data tail}, verify b data = some (true, tail) → b.Closed

def BranchPruning.none : BranchPruning where
  verify _ data := some (false, data)
  sound := by
    intro _ _ _ h
    simp at h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def raiseAfterOddExclusion (b : Box) (i : ℕ) (s : Slot) : Box :=
  let step := if Even s.exponent then 2 else 1
  {b with slots := b.slots.set i {s with exponent := s.exponent + step}}

structure OddSplitReplay where
  verify : Box → List ℕ → Option (Option (ℕ × Slot) × List ℕ)
  sound : ∀ {b data i s rest B}, verify b data = some (some (i, s), rest) →
    (Even s.exponent → ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B) →
    (raiseAfterOddExclusion b i s).ClosedBelow B → b.ClosedBelow B

def OddSplitReplay.none : OddSplitReplay where
  verify _ data := some (Option.none, data)
  sound := by
    intro _ _ _ _ _ _ h
    simp at h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def PrefixGapBound : ℕ → List ℕ → Prop
  | _, [] => True
  | G, d :: ds => d ≤ G ∧ PrefixGapBound (G + d) ds

theorem PrefixGapBound.scale {G : ℕ} {ds : List ℕ} (h : PrefixGapBound G ds) (v : ℕ) :
    PrefixGapBound (v * G) (ds.map (v * ·)) := by
  induction ds generalizing G with
  | nil => trivial
  | cons d ds ih =>
    obtain ⟨hd, hs⟩ := h
    exact ⟨Nat.mul_le_mul_left v hd, by simpa only [Nat.mul_add] using ih hs⟩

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

theorem cover_of_fresh_prefixGapBound {D : Finset ℕ} {ws : List ℕ} {C T G : ℕ}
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

private theorem sumProperDivisors_raise_coprime_prime_power {u p a : ℕ}
    (hp : p.Prime) (hpu : ¬ p ∣ u) :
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

theorem cover_raise_coprime_prime_power {u p a C G : ℕ} {ds : List ℕ}
    (hu : 0 < u) (hp : p.Prime) (hpu : ¬ p ∣ u) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors) (hgap : PrefixGapBound G ds) :
    let m := u * p ^ a
    let n := u * p ^ (a + 1)
    let v := p ^ (a + 1)
    let T := ∑ d ∈ m.properDivisors, d
    let U := ∑ d ∈ u.properDivisors, d
    Covered m.properDivisors C (T - C) →
    v * G + 2 * C ≤ T + 1 →
    m + 2 * C ≤ T + v * U + 1 →
    Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C) := by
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
  have hc := cover_of_fresh_prefixGapBound hcover hws hfresh (hgap.scale v) hscaled
  rw [hsum] at hc
  have hnot : m ∉ m.properDivisors ∪ ws.toFinset := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact Nat.self_notMem_properDivisors h
    · obtain ⟨e, _, he⟩ := hval h
      exact hvnot ⟨e, he⟩
  have hmore := subsetSumIntervalInsert hnot hc (by omega : C + m ≤ T + v * U - C + 1)
  have hsub : insert m (m.properDivisors ∪ ws.toFinset) ⊆ n.properDivisors := by
    have hmlt : m < n := by
      rw [hn]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hp.one_lt hm
    have hmdvd : m ∣ n := hn ▸ dvd_mul_right m p
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact Nat.mem_properDivisors.mpr ⟨hmdvd, hmlt⟩
    rcases Finset.mem_union.mp hd with hd | hd
    · exact Nat.mem_properDivisors.mpr
        ⟨(Nat.mem_properDivisors.mp hd).1.trans hmdvd, (Nat.mem_properDivisors.mp hd).2.trans hmlt⟩
    · obtain ⟨e, he, rfl⟩ := hval hd
      obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp he
      change v * e ∈ (u * v).properDivisors
      rw [mul_comm u v]
      exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left v hdvd, Nat.mul_lt_mul_of_pos_left hlt hv⟩
  have htotal : (∑ d ∈ n.properDivisors, d) = T + v * U + m :=
    sumProperDivisors_raise_coprime_prime_power (a := a) hp hpu
  rw [htotal, show T + v * U + m - C = T + v * U - C + m by omega]
  exact cover_mono hsub hmore

private theorem mul_sumProperDivisors_le_raise_coprime_prime_power {u p a : ℕ}
    (hp : p.Prime) (hpu : ¬ p ∣ u) :
    p * (∑ d ∈ (u * p ^ a).properDivisors, d) ≤ (∑ d ∈ (u * p ^ (a + 1)).properDivisors, d) := by
  have h : (∑ d ∈ (u * p ^ (a + 1)).divisors, d) =
      p * (∑ d ∈ (u * p ^ a).divisors, d) + ∑ d ∈ u.divisors, d := by
    rw [sumDivisors_coprime_prime_power hp hpu (a + 1), sumDivisors_coprime_prime_power hp hpu a,
      geom_sum_succ, Nat.mul_add, Nat.mul_one, mul_left_comm]
  have hm : u * p ^ (a + 1) = p * (u * p ^ a) := by
    rw [pow_succ]
    ac_rfl
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ (a + 1)),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ a), Nat.mul_add] at h
  conv at h =>
    lhs
    arg 2
    rw [hm]
  omega

theorem cover_raise_coprime_prime_power_add {u p a C G : ℕ} {ds : List ℕ}
    (hu : 0 < u) (hp : p.Prime) (hpu : ¬ p ∣ u) (hC : 0 < C) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors) (hgap : PrefixGapBound G ds) :
    let m := u * p ^ a
    let v := p ^ (a + 1)
    let T := ∑ d ∈ m.properDivisors, d
    let U := ∑ d ∈ u.properDivisors, d
    Covered m.properDivisors C (T - C) →
    v * G + 2 * C ≤ T + 1 →
    m + 2 * C ≤ T + v * U + 1 →
    ∀ j : ℕ, let n := u * p ^ (a + j)
      Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C) := by
  intro m v T U hcover hscaled hlast j
  let M (b : ℕ) := u * p ^ b
  let V (b : ℕ) := p ^ (b + 1)
  let S (b : ℕ) := ∑ d ∈ (M b).properDivisors, d
  have hpush {x y : ℕ} (h : x + 2 * C ≤ y + 1) :
      p * x + 2 * C ≤ p * y + 1 := by
    have hm := Nat.mul_le_mul_left p (show x + (2 * C - 1) ≤ y by omega)
    rw [Nat.mul_add] at hm
    have hl := Nat.le_mul_of_pos_left (2 * C - 1) hp.pos
    omega
  have hstep (b : ℕ) (hc : Covered (M b).properDivisors C (S b - C))
      (hs : V b * G + 2 * C ≤ S b + 1) (hl : M b + 2 * C ≤ S b + V b * U + 1) :
      Covered (M (b + 1)).properDivisors C (S (b + 1) - C) ∧
      V (b + 1) * G + 2 * C ≤ S (b + 1) + 1 ∧
      M (b + 1) + 2 * C ≤ S (b + 1) + V (b + 1) * U + 1 := by
    have hM : M (b + 1) = p * M b := by
      unfold M
      rw [pow_succ]
      ac_rfl
    have hV : V (b + 1) = p * V b := by simp only [V, pow_succ']
    have hS : p * S b ≤ S (b + 1) := mul_sumProperDivisors_le_raise_coprime_prime_power hp hpu
    refine ⟨cover_raise_coprime_prime_power (a := b) hu hp hpu hnd hds hgap hc hs hl, ?_, ?_⟩
    · rw [hV, mul_assoc]
      exact (hpush hs).trans (Nat.add_le_add_right hS 1)
    · rw [hM, hV, mul_assoc p (V b) U]
      have hh := hpush hl
      rw [Nat.mul_add] at hh
      exact hh.trans (Nat.add_le_add_right (Nat.add_le_add_right hS _) 1)
  have hall (i : ℕ) : Covered (M (a + i)).properDivisors C (S (a + i) - C) ∧
      V (a + i) * G + 2 * C ≤ S (a + i) + 1 ∧
      M (a + i) + 2 * C ≤ S (a + i) + V (a + i) * U + 1 := by
    induction i with
    | zero => exact ⟨hcover, hscaled, hlast⟩
    | succ i ih => exact hstep (a + i) ih.1 ih.2.1 ih.2.2
  exact (hall j).1

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def GapUpTo (n g : ℕ) : Prop :=
  ∀ d ∈ n.properDivisors, d ≤ g + ∑ x ∈ n.properDivisors.filter (· < d), x

instance (n g : ℕ) : Decidable (GapUpTo n g) := by
  unfold GapUpTo
  infer_instance

private theorem sum_filtered_toFinset_eq_listSum {ds : List ℕ} (hnd : ds.Nodup) (d : ℕ) :
    (∑ x ∈ ds.toFinset.filter (· < d), x) = (ds.filter (fun x => decide (x < d))).sum := by
  rw [← sum_toFinset_of_nodup (hnd.filter (fun x => decide (x < d))), List.toFinset_filter]
  simp

private theorem prefixGapBound_of_sortedLT {ds : List ℕ} {g : ℕ} (hs : ds.SortedLT)
    (hg : ∀ d ∈ ds, d ≤ g + (ds.filter (fun x => decide (x < d))).sum) :
    PrefixGapBound g ds := by
  induction ds generalizing g with
  | nil => trivial
  | cons w ds ih =>
    obtain ⟨hsmall, htail⟩ := List.pairwise_cons.mp hs.pairwise
    refine ⟨?_, ih htail.sortedLT ?_⟩
    · have hnil : ds.filter (fun d => decide (d < w)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro d hd
        simpa only [decide_eq_true_eq] using not_lt_of_gt (hsmall d hd)
      have hw := hg w List.mem_cons_self
      simpa [List.filter_cons, hnil] using hw
    · intro d hd
      have hh := hg d (List.mem_cons_of_mem _ hd)
      simpa [List.filter_cons, hsmall d hd, Nat.add_assoc] using hh

theorem GapUpTo.prefixGapBound_sort {n g : ℕ} (hg : GapUpTo n g) :
    PrefixGapBound g n.properDivisors.sort := by
  let ds := n.properDivisors.sort
  have hd : ds.toFinset = n.properDivisors := Finset.sort_toFinset _ _
  apply prefixGapBound_of_sortedLT (Finset.sortedLT_sort n.properDivisors)
  intro d hmem
  rw [← sum_filtered_toFinset_eq_listSum (Finset.sort_nodup _ _) d, hd]
  exact hg d (hd ▸ List.mem_toFinset.mpr hmem)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def HasSubsetSum (D : Finset ℕ) (x : ℕ) : Prop := ∃ t ⊆ D, ∑ d ∈ t, d = x

def DenseLowSums (D : Finset ℕ) (C G : ℕ) : Prop :=
  ∀ j, j + G ≤ C → ∃ x, j ≤ x ∧ x < j + G ∧ HasSubsetSum D x

theorem DenseLowSums.mono {D E : Finset ℕ} {C G : ℕ} (h : DenseLowSums D C G)
    (hsub : D ⊆ E) : DenseLowSums E C G := by
  intro j hj
  obtain ⟨x, hx, hy, t, ht, hs⟩ := h j hj
  exact ⟨x, hx, hy, t, ht.trans hsub, hs⟩

theorem gapUpTo_of_central_and_low {n C G : ℕ}
    (hG : 0 < G) (hC : 2 * C ≤ ∑ d ∈ n.properDivisors, d)
    (hcovered : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hlow : DenseLowSums n.properDivisors C G) : GapUpTo n G := by
  intro d hd
  let D := n.properDivisors
  let T := ∑ v ∈ D, v
  let S := ∑ v ∈ D.filter (· < d), v
  change d ≤ G + S
  by_contra! hgap
  have hdT : d ≤ T := single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hd
  have hC' : 2 * C ≤ T := hC
  have hgap' : S + G < d := by omega
  obtain ⟨x, hx, hx', t, hsub, hsum⟩ : ∃ x, S < x ∧ x ≤ S + G ∧ HasSubsetSum D x := by
    by_cases hS : S < C
    · by_cases hspace : S + 1 + G ≤ C
      · obtain ⟨x, hx, hx', hp⟩ := hlow (S + 1) hspace
        exact ⟨x, by omega, by omega, hp⟩
      · have hc := hcovered C le_rfl (by omega : C ≤ T - C)
        exact ⟨C, hS, by omega, hc⟩
    · by_cases hS' : S < T - C
      · have hc := hcovered (S + 1) (by omega) (by omega : S + 1 ≤ T - C)
        exact ⟨S + 1, by omega, by omega, hc⟩
      · let j := T - (S + G)
        have hj : j + G ≤ C := by dsimp [j]; omega
        obtain ⟨z, hz, hz', t, ht, hs⟩ := hlow j hj
        have ht' := sum_sdiff (f := fun v : ℕ => v) ht
        change (∑ v ∈ D \ t, v) + (∑ v ∈ t, v) = T at ht'
        refine ⟨T - z, ?_, ?_, D \ t, sdiff_subset, ?_⟩
        · dsimp [j] at hz'
          omega
        · dsimp [j] at hz
          omega
        · omega
  have hsmall : t ⊆ D.filter (· < d) := by
    intro v hv
    refine Finset.mem_filter.mpr ⟨hsub hv, ?_⟩
    have hle : v ≤ ∑ k ∈ t, k := single_le_sum (f := fun k : ℕ => k) (fun _ _ => Nat.zero_le _) hv
    omega
  have hle : (∑ v ∈ t, v) ≤ S := sum_le_sum_of_subset hsmall
  omega

private def spreadLowBits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | g + 1, bits => bits ||| (spreadLowBits g bits >>> 1)

private theorem spreadLowBits_sound {g bits j : ℕ}
    (h : (spreadLowBits g bits).testBit j = true) :
    ∃ i < g, bits.testBit (j + i) = true := by
  induction g generalizing j with
  | zero => simp [spreadLowBits] at h
  | succ g ih =>
    simp only [spreadLowBits, Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨0, Nat.zero_lt_succ _, by simpa using h⟩
    · obtain ⟨i, hi, hbit⟩ := ih h
      refine ⟨i + 1, by omega, ?_⟩
      rw [show j + (i + 1) = 1 + j + i by omega]
      exact hbit

def lowDensityOk (ds : List ℕ) (C G : ℕ) : Bool :=
  let mask := 2 ^ (C + 1 - G) - 1
  decide ((spreadLowBits G (subsetBits ds) &&& mask) = mask)

theorem lowDensityOk_sound {ds : List ℕ} {C G : ℕ} (hn : ds.Nodup)
    (h : lowDensityOk ds C G = true) : DenseLowSums ds.toFinset C G := by
  intro j hj
  simp only [lowDensityOk, decide_eq_true_eq] at h
  have hbit := congrArg (fun bits : ℕ => bits.testBit j) h
  have hj' : j < C + 1 - G := by omega
  simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hj', Bool.and_true] at hbit
  obtain ⟨i, hi, hsum⟩ := spreadLowBits_sound hbit
  exact ⟨j + i, by omega, by omega, testBit_subsetBits hn hsum⟩

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private def primeLayers (p : ℕ) (full : List ℕ) : ℕ → List ℕ
  | 0 => []
  | e + 1 => primeLayers p full e ++ full.map (p ^ e * ·)

def primePowerProperDivisorList (u p e : ℕ) (ds : List ℕ) : List ℕ :=
  primeLayers p (ds ++ [u]) e ++ ds.map (p ^ e * ·)

private theorem mem_primeLayers {p e d : ℕ} {full : List ℕ} :
    d ∈ primeLayers p full e ↔ ∃ j < e, ∃ b ∈ full, d = p ^ j * b := by
  induction e with
  | zero => simp [primeLayers]
  | succ e ih =>
    simp only [primeLayers, List.mem_append, ih, List.mem_map]
    constructor
    · rintro (⟨j, hj, b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
      · exact ⟨j, hj.trans (Nat.lt_succ_self _), b, hb, rfl⟩
      · exact ⟨e, Nat.lt_succ_self _, b, hb, rfl⟩
    · rintro ⟨j, hj, b, hb, rfl⟩
      by_cases h : j = e
      · subst j
        exact Or.inr ⟨b, hb, rfl⟩
      · exact Or.inl ⟨j, by omega, b, hb, rfl⟩

private theorem nodup_append_primeLayer {p e : ℕ} {full tail : List ℕ} (hp : 0 < p)
    (hfull : ∀ b ∈ full, ¬ p ∣ b) (hprev : (primeLayers p full e).Nodup) (htail : tail.Nodup) :
    (primeLayers p full e ++ tail.map (p ^ e * ·)).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨hprev, htail.map (mul_right_injective₀ (pow_ne_zero e hp.ne')), ?_⟩
  intro d hd d' hd' heq
  obtain ⟨j, hj, b, hb, rfl⟩ := mem_primeLayers.mp hd
  obtain ⟨b', _, rfl⟩ := List.mem_map.mp hd'
  have hpow : p ^ (j + 1) ∣ p ^ e * b' :=
    (pow_dvd_pow p (Nat.succ_le_of_lt hj)).trans (dvd_mul_right _ _)
  rw [← heq, pow_succ] at hpow
  exact hfull b hb ((Nat.mul_dvd_mul_iff_left (pow_pos hp j)).mp hpow)

theorem primePowerProperDivisorList_spec {u p e : ℕ} {ds : List ℕ} (hu : 0 < u)
    (hp : p.Prime) (hpu : ¬ p ∣ u) (hnd : ds.Nodup) (hds : ds.toFinset = u.properDivisors) :
    (primePowerProperDivisorList u p e ds).Nodup ∧
      (primePowerProperDivisorList u p e ds).toFinset = (u * p ^ e).properDivisors := by
  let full := ds ++ [u]
  have hu' : u ∉ ds := fun h => Nat.self_notMem_properDivisors (hds ▸ List.mem_toFinset.mpr h)
  have hfull : full.toFinset = u.divisors := by
    rw [← Nat.insert_self_properDivisors hu.ne', ← hds]
    ext d
    simp [full]
  have hfullNd : full.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hnd, by simp, ?_⟩
    intro b hb c hc hbc
    rw [List.mem_singleton.mp hc] at hbc
    exact hu' (hbc ▸ hb)
  have hfullDvd (b : ℕ) (hb : b ∈ full) : b ∣ u :=
    Nat.dvd_of_mem_divisors (hfull ▸ List.mem_toFinset.mpr hb)
  have hfresh (b : ℕ) (hb : b ∈ full) : ¬ p ∣ b := fun hd => hpu (hd.trans (hfullDvd b hb))
  have hprev (j : ℕ) : (primeLayers p full j).Nodup := by
    induction j with
    | zero => simp [primeLayers]
    | succ j ih => exact nodup_append_primeLayer hp.pos hfresh ih hfullNd
  refine ⟨nodup_append_primeLayer hp.pos hfresh (hprev e) hnd, ?_⟩
  ext d
  change d ∈ (primeLayers p full e ++ ds.map (p ^ e * ·)).toFinset ↔ _
  rw [List.mem_toFinset, List.mem_append, mem_primeLayers, List.mem_map, Nat.mem_properDivisors]
  constructor
  · rintro (⟨j, hj, b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
    · have hbu := hfullDvd b hb
      refine ⟨?_, ?_⟩
      · simpa only [mul_comm u (p ^ e)] using mul_dvd_mul (pow_dvd_pow p hj.le) hbu
      · calc
          _ ≤ p ^ j * u := Nat.mul_le_mul_left _ (Nat.le_of_dvd hu hbu)
          _ < p ^ e * u := Nat.mul_lt_mul_of_pos_right (pow_lt_pow_right₀ hp.one_lt hj) hu
          _ = _ := mul_comm _ _
    · obtain ⟨hbu, hlt⟩ := Nat.mem_properDivisors.mp (hds ▸ List.mem_toFinset.mpr hb)
      rw [mul_comm u (p ^ e)]
      exact ⟨mul_dvd_mul_left _ hbu, Nat.mul_lt_mul_of_pos_left hlt (pow_pos hp.pos e)⟩
  · rintro ⟨hdiv, hlt⟩
    obtain ⟨b, q, hbu, hq, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hdiv
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp hq
    by_cases hje : j = e
    · subst j
      have hbu' : b ∈ u.properDivisors := Nat.mem_properDivisors.mpr
        ⟨hbu, (Nat.mul_lt_mul_right (pow_pos hp.pos e)).mp hlt⟩
      exact Or.inr ⟨b, List.mem_toFinset.mp (hds.symm ▸ hbu'), mul_comm _ _⟩
    · have hbu' : b ∈ u.divisors := Nat.mem_divisors.mpr ⟨hbu, hu.ne'⟩
      exact Or.inl ⟨j, by omega, b, List.mem_toFinset.mp (hfull.symm ▸ hbu'), mul_comm _ _⟩

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem coprime_coordinateProduct {p : ℕ} {xs : Coordinates} (hp : p.Prime)
    (hv : ∀ x ∈ xs, x.1.Prime) (hf : ∀ x ∈ xs, p ≠ x.1) : p.Coprime (number xs) := by
  apply Nat.coprime_list_prod_right_iff.mpr
  intro w hw
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
  rw [← pow_one p]
  exact Nat.coprime_pow_primes _ _ hp (hv x hx) (hf x hx)

theorem cover_proper_central {n lo hi : ℕ}
    (h : Covered n.properDivisors lo hi) (hlo : lo ≤ hi)
    (hhi : hi ≤ ∑ d ∈ n.properDivisors, d)
    (hmid : (∑ d ∈ n.properDivisors, d) / 2 ≤ hi) :
    Covered n.properDivisors lo ((∑ d ∈ n.properDivisors, d) - lo) := by
  intro x hx hy
  by_cases hx' : x ≤ hi
  · exact h x hx hx'
  · exact subsetSumIntervalReflect h hlo hhi x (by omega) hy

structure CentralCoverData where
  seed : List ℕ
  growth : List ℕ
  low : ℕ
  seedHigh : ℕ

def CentralCoverData.ok (data : CentralCoverData) (n total : ℕ) : Bool :=
  let high := data.seedHigh + data.growth.sum
  divisorListOk n (data.seed ++ data.growth) &&
    bitIntervalOk data.seed data.low data.seedHigh &&
    growIntervalOk data.low data.seedHigh data.growth &&
    decide (data.low ≤ high ∧ high ≤ total ∧ total / 2 ≤ high)

theorem CentralCoverData.sound {data : CentralCoverData} {n total : ℕ}
    (hsum : ∑ d ∈ n.properDivisors, d = total) (h : data.ok n total = true) :
    Covered n.properDivisors data.low (total - data.low) := by
  simp only [CentralCoverData.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [← hsum]
  exact cover_proper_central (cover_of_validated_growth h.1.1.1 h.1.1.2 h.1.2)
    h.2.1 (hsum.symm ▸ h.2.2.1) (hsum.symm ▸ h.2.2.2)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def FreshIntervalBudget (base P r C G M : ℕ) : Prop :=
  let R := base * (P - 2 * r)
  let Z := base * P
  let K := (2 * C - 1) * P
  2 * r * G * Z + M * K ≤ M * R ∧ Z + K ≤ (P + 1) * R

instance (base P r C G M : ℕ) : Decidable (FreshIntervalBudget base P r C G M) := by
  unfold FreshIntervalBudget
  infer_instance

theorem properDivisors_subset_of_dvd {u v : ℕ} (hv : 0 < v) (huv : u ∣ v) :
    u.properDivisors ⊆ v.properDivisors := by
  intro d h
  obtain ⟨hd, hlt⟩ := Nat.mem_properDivisors.mp h
  exact Nat.mem_properDivisors.mpr ⟨hd.trans huv, hlt.trans_le (Nat.le_of_dvd hv huv)⟩

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def FreshTwoCaseBudget (base P r C G M : ℕ) : Prop :=
  let R := base * (P - 2 * r)
  let Z := base * P
  let K := (2 * C - 1) * P
  2 * r * Z + M * K ≤ M * R ∧
    Z + K ≤ (P + 1) * R ∧
    2 * r * G * Z + M * K ≤ M * (R + Z) ∧
    2 * r * G * base + (G + 1) * K ≤ R

instance (base P r C G M : ℕ) : Decidable (FreshTwoCaseBudget base P r C G M) := by
  unfold FreshTwoCaseBudget
  infer_instance

open Finset

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem properSum_of_validCoordinates {fs : Coordinates} (hv : PrimeCoordinates fs) :
    ∑ d ∈ (number fs).properDivisors, d = divisorSum fs - number fs := by
  have hs := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := number fs)
  rw [← divisorSum_eq hv] at hs
  omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def knownTailLiftOk (C G : ℕ) (pre : Coordinates) : Coordinates → Bool
  | [] => true
  | (p, e) :: ys =>
    let m := number pre
    let T := divisorSum pre - m
    decide (p * G + 2 * C ≤ T + 1 ∧ m + 2 * C ≤ (p + 1) * T + 1) &&
      knownTailLiftOk C G (pre ++ [(p, e)]) ys

theorem knownTailLiftOk_sound {pre ys : Coordinates} {C G : ℕ}
    (hv : PrimeCoordinates (pre ++ ys)) (hC : 0 < C) (hG : 0 < G)
    (hCT : 2 * C ≤ ∑ d ∈ (number pre).properDivisors, d)
    (hlow : DenseLowSums (number pre).properDivisors C G)
    (hcovered : Covered (number pre).properDivisors C
      ((∑ d ∈ (number pre).properDivisors, d) - C))
    (hok : knownTailLiftOk C G pre ys = true) :
    Covered (number (pre ++ ys)).properDivisors C
      ((∑ d ∈ (number (pre ++ ys)).properDivisors, d) - C) := by
  induction ys generalizing pre with
  | nil => simpa only [List.append_nil] using hcovered
  | cons y ys ih =>
    obtain ⟨p, e⟩ := y
    let m := number pre
    let T := ∑ d ∈ m.properDivisors, d
    let new := pre ++ [(p, e)]
    have hpre := primeCoordinates_left hv
    have hm : 0 < m := number_pos hpre.1
    have hp : p.Prime := hv.1 (p, e) (List.mem_append_right _ (by simp))
    have hnot : ¬ p ∣ m := by
      apply hp.coprime_iff_not_dvd.mp
      exact coprime_coordinateProduct hp hpre.1 fun x hx =>
        ((List.pairwise_append.mp hv.2).2.2 x hx (p, e) (by simp)).ne.symm
    have hT : T = divisorSum pre - m := properSum_of_validCoordinates hpre
    simp only [knownTailLiftOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hlift := cover_raise_coprime_prime_power_add (a := 0) hm hp hnot hC
      (Finset.sort_nodup _ _) (Finset.sort_toFinset _ _)
      (gapUpTo_of_central_and_low hG hCT hcovered hlow).prefixGapBound_sort
    simp only [pow_zero, mul_one, zero_add, pow_one] at hlift
    have hs : p * G + 2 * C ≤ T + 1 := by rw [hT]; exact hok.1.1
    have hl : m + 2 * C ≤ T + p * T + 1 := by
      rw [hT]
      simpa only [Nat.add_mul, Nat.one_mul, Nat.add_comm (p * _)] using hok.1.2
    have heq : number new = m * p ^ e := by
      rw [number_append, number_cons, show number [] = 1 from rfl, Nat.mul_one]
    have hv' : PrimeCoordinates (new ++ ys) := by
      simpa only [new, List.append_assoc, List.singleton_append] using hv
    have hm' : 0 < number new := number_pos (primeCoordinates_left hv').1
    have hsub := properDivisors_subset_of_dvd hm' (heq.symm ▸ dvd_mul_right m (p ^ e))
    have hnew := ih hv' (hCT.trans (sum_le_sum_of_subset hsub)) (hlow.mono hsub)
      (heq.symm ▸ hlift hcovered hs hl e) hok.2
    simpa only [new, List.append_assoc, List.singleton_append] using hnew

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def fangFifthBandClosed (slots : List Slot) (lower upper remaining bound : ℕ) : Prop :=
  ∀ xs p e ys, p < upper →
    (⟨slots, lower, remaining + 1⟩ : Box).Matches xs ((p, e) :: ys) →
    PrimeCoordinates (xs ++ ((p, e) :: ys)) →
    number (xs ++ ((p, e) :: ys)) < bound → (number (xs ++ ((p, e) :: ys))).Weird →
    (∀ d ∈ (number (xs ++ ((p, e) :: ys))).properDivisors, d.Deficient) → False

end OddWeirdSubproblems

namespace OddWeird

open Finset

def AttainedSum (D : Finset ℕ) (z : ℕ) : Prop :=
  ∃ S ⊆ D, ∑ d ∈ S, d = z

end OddWeird

namespace OddWeirdSubproblems

open Finset
open OddWeird (AttainedSum)

theorem centralCover1155 : Covered (1155 : ℕ).properDivisors 3 1146 :=
  cover_of_validated_growth (ds := [1, 3, 5, 7]) (b := 13)
    (ws := [11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385])
    (by decide) (by decide) (by decide)

end OddWeirdSubproblems
namespace OddWeirdSubproblems

open Finset

def freshSizeLiftOk (B C G : ℕ) : ℕ → ℕ → List ℕ → List ℕ → Bool
  | _, _, [], [] => true
  | base, total, lo :: floors, hi :: ceilings =>
    decide (B ≤ base * (hi + 1) ^ (floors.length + 1) ∧ hi * G + 2 * C ≤ total + 1) &&
      freshSizeLiftOk B C G (base * lo) (total * lo) floors ceilings
  | _, _, _, _ => false

private theorem suffixPower_le_number {ys : Coordinates} {p : ℕ}
    (ht : TailFits p ys) : p ^ ys.length ≤ number ys := by
  induction ys generalizing p with
  | nil => simp [number]
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, _, hq, _, he, ht⟩ := ht
    rw [List.length_cons, pow_succ', number_cons]
    exact Nat.mul_le_mul
      (hpq.trans (by simpa using Nat.pow_le_pow_right hq.pos he))
      (ih (tailFits_weaken (by omega) ht))

theorem freshSizeLiftOk_sound {B C G base total P : ℕ}
    {pre ys : Coordinates} {floors ceilings : List ℕ}
    (hP : 2 ≤ P) (ht : TailFits P ys) (hf : RankFloor floors ys)
    (hlen : floors.length = ys.length) (hB : number (pre ++ ys) < B)
    (hb : base ≤ number pre) (hs : total ≤ divisorSum pre - number pre)
    (hCT : 2 * C ≤ divisorSum pre - number pre)
    (hratio : number pre ≤ 2 * (divisorSum pre - number pre))
    (hok : freshSizeLiftOk B C G base total floors ceilings = true) :
    knownTailLiftOk C G pre ys = true := by
  induction ys generalizing pre floors ceilings P base total with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨p, a⟩ := y
    cases floors with
    | nil => simp at hlen
    | cons lo floors =>
      cases ceilings with
      | nil => simp [freshSizeLiftOk] at hok
      | cons hi ceilings =>
        obtain ⟨hPp, hp3, hp, hpodd, ha, ht'⟩ := ht
        obtain ⟨hlo, hf'⟩ := hf
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        simp only [freshSizeLiftOk, Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨⟨hBhi, hGhi⟩, hok'⟩ := hok
        have hhi : p ≤ hi := by
          by_contra! h
          have hpow := Nat.pow_le_pow_left (show hi + 1 ≤ p by omega) (ys.length + 1)
          have hh := Nat.mul_le_mul hb (hpow.trans
            (suffixPower_le_number (p := p) (ys := (p, a) :: ys)
              ⟨le_rfl, hp3, hp, hpodd, ha, ht'⟩))
          rw [number_append] at hB
          exact hB.not_ge (hBhi.trans (by simpa only [hlen] using hh))
        let T := divisorSum pre - number pre
        let q := p ^ a
        let next := pre ++ [(p, a)]
        have hq : p ≤ q := by simpa [q] using Nat.pow_le_pow_right hp.pos ha
        have hq1 : 1 ≤ q := hp.one_lt.le.trans hq
        have hn : number next = number pre * q := by simp [next, q, number]
        have htNext : T * q ≤ divisorSum next - number next := by
          have hsum : divisorSum next = divisorSum pre * powerSum p a := by
            simp [next, divisorSum]
          rw [hn, hsum, show T = divisorSum pre - number pre from rfl, Nat.sub_mul]
          have hpower : q ≤ powerSum p a := by
            cases a <;> simp [q, powerSum]
          exact Nat.sub_le_sub_right (Nat.mul_le_mul_left _ hpower) _
        have hb' : base * lo ≤ number next := by
          rw [hn]
          exact Nat.mul_le_mul hb (hlo.trans hq)
        have hs' : total * lo ≤ divisorSum next - number next :=
          (Nat.mul_le_mul hs (hlo.trans hq)).trans htNext
        have htMono : T ≤ divisorSum next - number next := by
          simpa using (Nat.mul_le_mul_left T hq1).trans htNext
        have hratio' : number next ≤ 2 * (divisorSum next - number next) := by
          calc
            number next = number pre * q := hn
            _ ≤ 2 * T * q := Nat.mul_le_mul_right q hratio
            _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 htNext
        have hstep₁ : p * G + 2 * C ≤ T + 1 :=
          (Nat.add_le_add_right (Nat.mul_le_mul_right G hhi) _).trans
            (hGhi.trans (Nat.add_le_add_right hs 1))
        have hstep₂ : number pre + 2 * C ≤ (p + 1) * T + 1 := by
          have hs₄ : 4 * T ≤ (p + 1) * T := Nat.mul_le_mul_right T (by omega)
          change 2 * C ≤ T at hCT
          change number pre ≤ 2 * T at hratio
          omega
        simp only [knownTailLiftOk, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨hstep₁, hstep₂⟩, ?_⟩
        apply ih (P := p + 2) (by omega) ht' hf' hlen
          (by simpa only [next, List.append_assoc, List.singleton_append] using hB)
          hb' hs' (hCT.trans htMono) hratio' hok'

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private theorem growIntervalOk_of_each_le {C high : ℕ} {weights : List ℕ}
    (h : ∀ w ∈ weights, C + w ≤ high + 1) :
    growIntervalOk C high weights = true := by
  induction weights generalizing high with
  | nil => rfl
  | cons w rest ih =>
    simp only [growIntervalOk, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨h w (by simp), ih ?_⟩
    intro x hx
    exact (h x (List.mem_cons_of_mem _ hx)).trans (by omega)

private theorem growIntervalOk_append {C high : ℕ} {xs ys : List ℕ}
    (hx : growIntervalOk C high xs = true)
    (hy : growIntervalOk C (high + xs.sum) ys = true) :
    growIntervalOk C high (xs ++ ys) = true := by
  induction xs generalizing high with
  | nil => simpa using hy
  | cons x xs ih =>
    simp only [List.cons_append, growIntervalOk, Bool.and_eq_true, decide_eq_true_eq] at hx ⊢
    refine ⟨hx.1, ih hx.2 ?_⟩
    simpa only [List.sum_cons, Nat.add_assoc] using hy

def anchorScaledGrowthOk (ratio : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | credit, a :: rest =>
    decide (a ≤ ratio * credit) && anchorScaledGrowthOk ratio (credit + a) rest

theorem anchorScaledGrowthOk_sound {C high ratio credit M : ℕ} {coefficients weights : List ℕ}
    (hcoeff : anchorScaledGrowthOk ratio credit coefficients = true)
    (hweight : ∀ w ∈ weights, w ≤ M) (hsum : ratio * M ≤ weights.sum)
    (hroom : C + ratio * credit * M ≤ high + 1) :
    growIntervalOk C high (coefficients.flatMap fun a => weights.map (a * ·)) = true := by
  induction coefficients generalizing credit high with
  | nil => rfl
  | cons a rest ih =>
    simp only [anchorScaledGrowthOk, Bool.and_eq_true, decide_eq_true_eq] at hcoeff
    let block := weights.map (a * ·)
    change growIntervalOk C high (block ++ rest.flatMap (fun d => weights.map (d * ·))) = true
    apply growIntervalOk_append
    · apply growIntervalOk_of_each_le
      intro w hw
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
      exact (Nat.add_le_add_left (Nat.mul_le_mul hcoeff.1 (hweight x hx)) _).trans hroom
    · apply ih hcoeff.2
      have hsize : ratio * a * M ≤ block.sum := by
        calc
          ratio * a * M = a * (ratio * M) := by ring
          _ ≤ a * weights.sum := Nat.mul_le_mul_left a hsum
          _ = block.sum := by
            simpa only [block, id, List.map_id] using (List.sum_map_mul_left weights id a).symm
      calc
        C + ratio * (credit + a) * M = (C + ratio * credit * M) + ratio * a * M := by ring
        _ ≤ high + 1 + block.sum := Nat.add_le_add hroom hsize
        _ = high + block.sum + 1 := by omega

private def anchor1155AfterThree : List ℕ :=
  [5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1155]

private def anchor1155Proper : List ℕ :=
  [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385]

def anchorTripleSingleWeights (p q r : ℕ) : List ℕ :=
  [3 * p, 3 * q, 3 * r] ++ anchor1155AfterThree.flatMap (fun a => [a * p, a * q, a * r])

def anchorTriplePairWeights (p q r : ℕ) : List ℕ :=
  [p*q, p*r, q*r, 3*(p*q), 3*(p*r), 3*(q*r)] ++
    anchor1155AfterThree.flatMap (fun a => [a*(p*q), a*(p*r), a*(q*r)])

def anchorTripleLastWeights (p q r : ℕ) : List ℕ :=
  anchor1155Proper.flatMap (fun a => [a*(p*q*r)])

end OddWeirdSubproblems
namespace OddWeirdSubproblems

private theorem lowerGrowthAppend {C high : ℕ} {xs ys : List ℕ}
    (hx : growIntervalOk C high xs = true)
    (hy : growIntervalOk C (high + xs.sum) ys = true) :
    growIntervalOk C high (xs ++ ys) = true := by
  induction xs generalizing high with
  | nil => simpa using hy
  | cons x xs ih =>
    simp only [List.cons_append, growIntervalOk, Bool.and_eq_true, decide_eq_true_eq] at hx ⊢
    refine ⟨hx.1, ih hx.2 ?_⟩
    simpa only [List.sum_cons, Nat.add_assoc] using hy

private theorem lowerGrowthEach {C high : ℕ} {weights : List ℕ}
    (h : ∀ w ∈ weights, C + w ≤ high + 1) :
    growIntervalOk C high weights = true := by
  induction weights generalizing high with
  | nil => rfl
  | cons w rest ih =>
    simp only [growIntervalOk, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨h w (by simp), ih ?_⟩
    intro x hx
    exact (h x (List.mem_cons_of_mem _ hx)).trans (by omega)

private def coefficientsMiddle : List ℕ :=
  [7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385]

private def coefficientsAfterFive : List ℕ := coefficientsMiddle ++ [1155]

private theorem lowerScaledSum (cs weights : List ℕ) :
    (cs.flatMap fun a => weights.map (a * ·)).sum = cs.sum * weights.sum := by
  induction cs with
  | nil => simp
  | cons a cs ih =>
    simp only [List.flatMap_cons, List.sum_append, List.sum_cons, ih, Nat.add_mul]
    congr 1
    simpa only [id, List.map_id] using (List.sum_map_mul_left weights id a)

private theorem lowerGrowthAfterFive {C high M : ℕ} {weights : List ℕ}
    (hweight : ∀ w ∈ weights, w ≤ M) (hsum : M ≤ weights.sum)
    (hroom : C + 9*M ≤ high+1)
    (hlast : C + 1155*M ≤ high + 1140*weights.sum + 1) :
    growIntervalOk C high
      (coefficientsAfterFive.flatMap fun a => weights.map (a * ·)) = true := by
  rw [coefficientsAfterFive, List.flatMap_append]
  apply lowerGrowthAppend
  · exact anchorScaledGrowthOk_sound
      (show anchorScaledGrowthOk 1 9 coefficientsMiddle = true by decide)
      hweight (by simpa using hsum) (by simpa using hroom)
  · rw [lowerScaledSum, show coefficientsMiddle.sum = 1140 by decide]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    apply lowerGrowthEach
    intro w hw
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hweight x hx)) _).trans hlast

private theorem growthLastWithTwo :
    anchorScaledGrowthOk 1 2 [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385] = true :=
  by decide

theorem anchor1155LowerSingle_growth {p q r : ℕ}
    (hlo : 1151 ≤ p) (hpq : p ≤ q) (hqr : q ≤ r) (hhi : r ≤ 3500)
    (hspan : p + 12 ≤ r) :
    growIntervalOk 1158 (p + q + r + 1146) (anchorTripleSingleWeights p q r) = true := by
  change growIntervalOk 1158 (p + q + r + 1146)
    ([3*p,3*q,3*r,5*p,5*q,5*r] ++ coefficientsAfterFive.flatMap
      (fun a => [p,q,r].map (a * ·))) = true
  apply lowerGrowthAppend
  · simp [growIntervalOk, Nat.mul_add] <;> omega
  · apply lowerGrowthAfterFive (M := r)
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> omega
    · simp only [List.sum_cons, List.sum_nil]
      omega
    · simp only [List.sum_cons, List.sum_nil]
      omega
    · simp only [List.sum_cons, List.sum_nil]
      omega

theorem anchor1155LowerPair_growth {p q r : ℕ}
    (hlo : 1151 ≤ p) (hpq : p ≤ q) (hqr : q ≤ r) (hqhi : q ≤ 2293) :
    growIntervalOk 1158 (1146 + 2304*(p+q+r)) (anchorTriplePairWeights p q r) = true := by
  have hab : p*q ≤ p*r := Nat.mul_le_mul_left p hqr
  have hbc : p*r ≤ q*r := Nat.mul_le_mul_right r hpq
  have hcBound : q*r ≤ 2293*r := Nat.mul_le_mul_right r hqhi
  have hcFactor : q*r ≤ 2*(p*r) := by
    calc
      q*r ≤ (2*p)*r := Nat.mul_le_mul_right r (by omega)
      _ = 2*(p*r) := by ring
  change growIntervalOk 1158 (1146 + 2304*(p+q+r))
    ([p*q,p*r,q*r,3*(p*q),3*(p*r),3*(q*r),5*(p*q),5*(p*r),5*(q*r)] ++
      coefficientsAfterFive.flatMap (fun a => [p*q,p*r,q*r].map (a * ·))) = true
  apply lowerGrowthAppend
  · simp [growIntervalOk, Nat.mul_add] <;> omega
  · apply lowerGrowthAfterFive (M := q*r)
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> omega
    · simp only [List.sum_cons, List.sum_nil]
      omega
    · simp only [List.sum_cons, List.sum_nil]
      omega
    · simp only [List.sum_cons, List.sum_nil]
      omega

theorem anchor1155LowerLast_growth {p q r : ℕ}
    (hlo : 1151 ≤ p) (hpq : p ≤ q) (hqhi : q ≤ 2293) :
    growIntervalOk 1158 (1146 + 2304*(p+q+r+p*q+p*r+q*r))
      (anchorTripleLastWeights p q r) = true := by
  have h₂ : p*q*r ≤ 2304*(p*r) := by
    calc
      p*q*r = q*(p*r) := by ring
      _ ≤ 2304*(p*r) := Nat.mul_le_mul_right _ (by omega)
  have h₃ : p*q*r ≤ 2304*(q*r) := by
    calc
      p*q*r = p*(q*r) := by ring
      _ ≤ 2304*(q*r) := Nat.mul_le_mul_right _ (by omega)
  change growIntervalOk 1158 (1146 + 2304*(p+q+r+p*q+p*r+q*r))
    ([1,3,5,7,11,15,21,33,35,55,77,105,165,231,385].flatMap
      (fun a => [p*q*r].map (a * ·))) = true
  apply anchorScaledGrowthOk_sound (M := p*q*r) (weights := [p*q*r]) growthLastWithTwo
  · intro w hw
    rw [List.mem_singleton.mp hw]
  · simp
  · simp only [Nat.one_mul, Nat.mul_add]
    omega

end OddWeirdSubproblems
namespace OddWeirdSubproblems

open Finset

private def maskInsert (flag : Bool) (w : ℕ) (xs : Finset ℕ) : Finset ℕ :=
  if flag then insert w xs else xs

private def maskMembers (p q r mask : ℕ) : Finset ℕ :=
  maskInsert (mask.testBit 0) 1155 (maskInsert (mask.testBit 1) p
    (maskInsert (mask.testBit 2) q (maskInsert (mask.testBit 3) r ∅)))

private def maskShift (p q r mask : ℕ) : ℕ :=
  (if mask.testBit 0 then 1155 else 0) +
    (if mask.testBit 1 then p else 0) +
    (if mask.testBit 2 then q else 0) +
    (if mask.testBit 3 then r else 0)

set_option maxRecDepth 4096 in
private theorem anchor1155SmallDivisor (x : ℕ) (hx : x ∈ (1155 : ℕ).properDivisors) :
    x < 1151 := (show ∀ d ∈ (1155 : ℕ).properDivisors, d < 1151 from by decide) x hx

private theorem maskMembers_subset (p q r mask : ℕ) :
    maskMembers p q r mask ⊆ {1155,p,q,r} := by
  by_cases h0 : mask.testBit 0 <;> by_cases h1 : mask.testBit 1 <;>
    by_cases h2 : mask.testBit 2 <;> by_cases h3 : mask.testBit 3 <;>
    simp [maskMembers, maskInsert, h0,h1,h2,h3, Finset.insert_subset_iff]

private theorem sum_maskMembers {p q r : ℕ}
    (hp : p ≠ 1155) (hq : q ≠ 1155) (hr : r ≠ 1155)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (mask : ℕ) :
    ∑ d ∈ maskMembers p q r mask, d = maskShift p q r mask := by
  by_cases h0 : mask.testBit 0 <;> by_cases h1 : mask.testBit 1 <;>
    by_cases h2 : mask.testBit 2 <;> by_cases h3 : mask.testBit 3 <;>
    simp [maskMembers, maskInsert, maskShift, h0,h1,h2,h3, Finset.sum_insert,
      hp, hp.symm, hq, hq.symm, hr, hr.symm, hpq, hpr, hqr, Nat.add_assoc]

private def seedChainOk (p q r : ℕ) : ℕ → List ℕ → Bool
  | prev, [] => decide (p + q + r ≤ prev)
  | prev, mask :: rest =>
    let shift := maskShift p q r mask
    decide (shift ≤ prev + 1144) && seedChainOk p q r shift rest

private theorem seedChainOk_sound {p q r : ℕ} {E : Finset ℕ}
    (hshift : ∀ mask, Covered E (maskShift p q r mask + 3) (maskShift p q r mask + 1146))
    {masks : List ℕ} {prev : ℕ} (hprev : Covered E 1158 (prev + 1146))
    (hcheck : seedChainOk p q r prev masks = true) :
    Covered E 1158 (p + q + r + 1146) := by
  induction masks generalizing prev with
  | nil =>
    have hb : p + q + r ≤ prev := of_decide_eq_true hcheck
    exact fun x hx hlo => hprev x hx (by omega)
  | cons mask rest ih =>
    have step : (decide (maskShift p q r mask ≤ prev + 1144) &&
      seedChainOk p q r (maskShift p q r mask) rest) = true := hcheck
    obtain ⟨hgap, hrest⟩ := Bool.and_eq_true_iff.mp step
    have hgap' : maskShift p q r mask ≤ prev + 1144 := of_decide_eq_true hgap
    have hnext : Covered E 1158 (maskShift p q r mask + 1146) := by
      intro x hlo hhi
      by_cases h : x ≤ prev + 1146
      · exact hprev x hlo h
      · exact hshift mask x (by omega) hhi
    exact ih hnext hrest

private def lower1155SeedMasks : List (List ℕ) :=
  [[1,2,4,8,3,5,9,6,10,12,7,11,13,14],
   [1,2,4,3,6,5,8,7,9,10,12,11,13,14],
   [1,2,4,3,5,8,6,9,7,10,12,11,13,14],
   [1,2,4,3,8,5,6,9,10,7,12,11,13,14],
   [2,1,4,3,8,6,5,10,9,7,12,11,14]]

def anchor1155SeedMaskOk (p q r : ℕ) : Bool :=
  lower1155SeedMasks.any (seedChainOk p q r 11)

theorem anchor1155SeedMaskOk_sound {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hlo : 1151 ≤ p) (hpq : p < q) (hqr : q < r)
    (hcheck : anchor1155SeedMaskOk p q r = true) :
    Covered ((1155 : ℕ).properDivisors ∪ {1155,p,q,r}) 1158 (p + q + r + 1146) := by
  let D := (1155 : ℕ).properDivisors
  let F : Finset ℕ := {1155,p,q,r}
  let E := D ∪ F
  have h1155 : ¬ (1155 : ℕ).Prime := by
    intro hprime
    rcases (Nat.dvd_prime hprime).mp (show (3 : ℕ) ∣ 1155 from ⟨385, rfl⟩) with h | h <;> omega
  have hpA : p ≠ 1155 := fun h => h1155 (h ▸ hp)
  have hqA : q ≠ 1155 := fun h => h1155 (h ▸ hq)
  have hrA : r ≠ 1155 := fun h => h1155 (h ▸ hr)
  have hDF : Disjoint D F := by
    refine Finset.disjoint_left.mpr ?_
    intro d hdD hdF
    have hdlo := anchor1155SmallDivisor d hdD
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hdF
    omega
  have hshift (mask : ℕ) :
      Covered E (maskShift p q r mask + 3) (maskShift p q r mask + 1146) := by
    let U := maskMembers p q r mask
    have hu : U ⊆ F := maskMembers_subset p q r mask
    have hdisjoint := hDF.mono_right hu
    have hsum : ∑ u ∈ U, u = maskShift p q r mask :=
      sum_maskMembers hpA hqA hrA hpq.ne (hpq.trans hqr).ne hqr.ne mask
    intro x hlo hhi
    obtain ⟨w,hw,hws⟩ := centralCover1155 (x - maskShift p q r mask) (by omega) (by omega)
    refine ⟨w ∪ U, union_subset (hw.trans subset_union_left)
      (hu.trans subset_union_right), ?_⟩
    rw [sum_union (hdisjoint.mono_left hw), hws, hsum]
    omega
  obtain ⟨masks,_,hverified⟩ := List.any_eq_true.mp hcheck
  exact seedChainOk_sound hshift (prev := 11) (by intro x hlo hhi; omega) hverified

private def affineShift (base : ℕ) (usesThird : Bool) (r : ℕ) : ℕ :=
  base + if usesThird then r else 0

private theorem maskShift_affine (p q r mask : ℕ) :
    maskShift p q r mask = affineShift (maskShift p q 0 mask) (mask.testBit 3) r := by
  cases hbit : mask.testBit 3 <;> simp [maskShift, affineShift, hbit]

private theorem overlap_between {base next lo r hi : ℕ} {usesThird nextThird : Bool}
    (hl : lo ≤ r) (hh : r ≤ hi)
    (hlo : affineShift next nextThird lo ≤ affineShift base usesThird lo + 1144)
    (hhi : affineShift next nextThird hi ≤ affineShift base usesThird hi + 1144) :
    affineShift next nextThird r ≤ affineShift base usesThird r + 1144 := by
  cases usesThird <;> cases nextThird <;> simp [affineShift] at * <;> omega

private theorem seedChainOk_between {p q lo r hi base : ℕ} {usesThird : Bool}
    (hl : lo ≤ r) (hh : r ≤ hi) {masks : List ℕ}
    (hlo : seedChainOk p q lo (affineShift base usesThird lo) masks = true)
    (hhi : seedChainOk p q hi (affineShift base usesThird hi) masks = true) :
    seedChainOk p q r (affineShift base usesThird r) masks = true := by
  induction masks generalizing base usesThird with
  | nil =>
    simp only [seedChainOk, decide_eq_true_eq] at hlo hhi ⊢
    cases usesThird <;> simp [affineShift] at * <;> omega
  | cons mask masks ih =>
    simp only [seedChainOk, Bool.and_eq_true, decide_eq_true_eq] at hlo hhi ⊢
    rw [maskShift_affine p q lo mask] at hlo
    rw [maskShift_affine p q hi mask] at hhi
    rw [maskShift_affine p q r mask]
    exact ⟨overlap_between hl hh hlo.1 hhi.1, ih hlo.2 hhi.2⟩

def anchor1155SeedMaskIntervalOk (p q chain lo hi : ℕ) : Bool :=
  match lower1155SeedMasks[chain]? with
  | none => false
  | some masks => seedChainOk p q lo 11 masks && seedChainOk p q hi 11 masks

theorem anchor1155SeedMaskIntervalOk_sound {p q r chain lo hi : ℕ}
    (hl : lo ≤ r) (hh : r ≤ hi) (hok : anchor1155SeedMaskIntervalOk p q chain lo hi = true) :
    anchor1155SeedMaskOk p q r = true := by
  cases he : lower1155SeedMasks[chain]? with
  | none => simp [anchor1155SeedMaskIntervalOk, he] at hok
  | some masks =>
    have both : (seedChainOk p q lo 11 masks && seedChainOk p q hi 11 masks) = true := by
      simpa [anchor1155SeedMaskIntervalOk, he] using hok
    obtain ⟨hlo,hhi⟩ := Bool.and_eq_true_iff.mp both
    change (lower1155SeedMasks.any (seedChainOk p q r 11)) = true
    apply List.any_eq_true.mpr
    refine ⟨masks,List.mem_of_getElem? he,?_⟩
    exact seedChainOk_between (base := 11) (usesThird := false) hl hh hlo hhi

theorem anchor1155SeedMaskOk_of_firstChain {p q r : ℕ}
    (hp : 1151 ≤ p) (hpq : p ≤ q) (hqr : q ≤ r)
    (hq : q ≤ 2293) (hgap : r ≤ q + 1144) (hspan : p + 12 ≤ r) :
    anchor1155SeedMaskOk p q r = true := by
  unfold anchor1155SeedMaskOk
  apply List.any_eq_true.mpr
  refine ⟨[1,2,4,8,3,5,9,6,10,12,7,11,13,14], List.mem_cons_self, ?_⟩
  simp only [seedChainOk, Bool.and_eq_true, decide_eq_true_eq]
  simp only [maskShift,
    show (1 : ℕ).testBit 0 = true from rfl,
    show (1 : ℕ).testBit 1 = false from rfl,
    show (1 : ℕ).testBit 2 = false from rfl,
    show (1 : ℕ).testBit 3 = false from rfl,
    show (2 : ℕ).testBit 0 = false from rfl,
    show (2 : ℕ).testBit 1 = true from rfl,
    show (2 : ℕ).testBit 2 = false from rfl,
    show (2 : ℕ).testBit 3 = false from rfl,
    show (4 : ℕ).testBit 0 = false from rfl,
    show (4 : ℕ).testBit 1 = false from rfl,
    show (4 : ℕ).testBit 2 = true from rfl,
    show (4 : ℕ).testBit 3 = false from rfl,
    show (8 : ℕ).testBit 0 = false from rfl,
    show (8 : ℕ).testBit 1 = false from rfl,
    show (8 : ℕ).testBit 2 = false from rfl,
    show (8 : ℕ).testBit 3 = true from rfl,
    show (3 : ℕ).testBit 0 = true from rfl,
    show (3 : ℕ).testBit 1 = true from rfl,
    show (3 : ℕ).testBit 2 = false from rfl,
    show (3 : ℕ).testBit 3 = false from rfl,
    show (5 : ℕ).testBit 0 = true from rfl,
    show (5 : ℕ).testBit 1 = false from rfl,
    show (5 : ℕ).testBit 2 = true from rfl,
    show (5 : ℕ).testBit 3 = false from rfl,
    show (9 : ℕ).testBit 0 = true from rfl,
    show (9 : ℕ).testBit 1 = false from rfl,
    show (9 : ℕ).testBit 2 = false from rfl,
    show (9 : ℕ).testBit 3 = true from rfl,
    show (6 : ℕ).testBit 0 = false from rfl,
    show (6 : ℕ).testBit 1 = true from rfl,
    show (6 : ℕ).testBit 2 = true from rfl,
    show (6 : ℕ).testBit 3 = false from rfl,
    show (10 : ℕ).testBit 0 = false from rfl,
    show (10 : ℕ).testBit 1 = true from rfl,
    show (10 : ℕ).testBit 2 = false from rfl,
    show (10 : ℕ).testBit 3 = true from rfl,
    show (12 : ℕ).testBit 0 = false from rfl,
    show (12 : ℕ).testBit 1 = false from rfl,
    show (12 : ℕ).testBit 2 = true from rfl,
    show (12 : ℕ).testBit 3 = true from rfl,
    show (7 : ℕ).testBit 0 = true from rfl,
    show (7 : ℕ).testBit 1 = true from rfl,
    show (7 : ℕ).testBit 2 = true from rfl,
    show (7 : ℕ).testBit 3 = false from rfl,
    show (11 : ℕ).testBit 0 = true from rfl,
    show (11 : ℕ).testBit 1 = true from rfl,
    show (11 : ℕ).testBit 2 = false from rfl,
    show (11 : ℕ).testBit 3 = true from rfl,
    show (13 : ℕ).testBit 0 = true from rfl,
    show (13 : ℕ).testBit 1 = false from rfl,
    show (13 : ℕ).testBit 2 = true from rfl,
    show (13 : ℕ).testBit 3 = true from rfl,
    show (14 : ℕ).testBit 0 = false from rfl,
    show (14 : ℕ).testBit 1 = true from rfl,
    show (14 : ℕ).testBit 2 = true from rfl,
    show (14 : ℕ).testBit 3 = true from rfl, Bool.false_eq_true, if_true, if_false, Nat.zero_add, Nat.add_zero]
  omega

end OddWeirdSubproblems
namespace OddWeirdSubproblems

private structure TripleDivisorTag where
  anchor : ℕ
  expP : ℕ
  expQ : ℕ
  expR : ℕ
  deriving DecidableEq, BEq

private def TripleDivisorTag.value (p q r : ℕ) (tag : TripleDivisorTag) : ℕ :=
  tag.anchor * p ^ tag.expP * q ^ tag.expQ * r ^ tag.expR

private def incP (x : TripleDivisorTag) : TripleDivisorTag :=
  { x with expP := x.expP + 1 }

private def incQ (x : TripleDivisorTag) : TripleDivisorTag :=
  { x with expQ := x.expQ + 1 }

private def incR (x : TripleDivisorTag) : TripleDivisorTag :=
  { x with expR := x.expR + 1 }

private def proper1155 : List ℕ :=
  [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385]

private def afterThree1155 : List ℕ :=
  [5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1155]

private def baseTags : List TripleDivisorTag :=
  proper1155.map (fun a => ⟨a,0,0,0⟩)

private def seedTags : List TripleDivisorTag :=
  (baseTags ++ [⟨1155,0,0,0⟩]) ++ [⟨1,1,0,0⟩,⟨1,0,1,0⟩,⟨1,0,0,1⟩]

private def singleTags : List TripleDivisorTag :=
  [⟨3,1,0,0⟩,⟨3,0,1,0⟩,⟨3,0,0,1⟩] ++
    afterThree1155.flatMap (fun a => [⟨a,1,0,0⟩,⟨a,0,1,0⟩,⟨a,0,0,1⟩])

private def pairTags : List TripleDivisorTag :=
  [⟨1,1,1,0⟩,⟨1,1,0,1⟩,⟨1,0,1,1⟩,⟨3,1,1,0⟩,⟨3,1,0,1⟩,⟨3,0,1,1⟩] ++
    afterThree1155.flatMap (fun a => [⟨a,1,1,0⟩,⟨a,1,0,1⟩,⟨a,0,1,1⟩])

private def tripleTags : List TripleDivisorTag :=
  proper1155.flatMap (fun a => [⟨a,1,1,1⟩])

private def tagLayer (full : TripleDivisorTag) (inc : TripleDivisorTag → TripleDivisorTag)
    (ds : List TripleDivisorTag) : List TripleDivisorTag :=
  ds ++ [full] ++ ds.map inc

private def pTags := tagLayer ⟨1155,0,0,0⟩ incP baseTags
private def qTags := tagLayer ⟨1155,1,0,0⟩ incQ pTags
private def rTags := tagLayer ⟨1155,1,1,0⟩ incR qTags

set_option maxRecDepth 8192 in
private theorem groupedTags_perm : (seedTags ++ singleTags ++ pairTags ++ tripleTags).Perm rTags :=
  by decide +kernel

private theorem primePowerProperDivisorList_one (u p : ℕ) (ds : List ℕ) :
    primePowerProperDivisorList u p 1 ds = ds ++ [u] ++ ds.map (p * ·) := by
  change ([] ++ (ds ++ [u]).map (p ^ 0 * ·)) ++ ds.map (p ^ 1 * ·) = _
  simp

private theorem tagLayer_value (value : TripleDivisorTag → ℕ) (full : TripleDivisorTag)
    (inc : TripleDivisorTag → TripleDivisorTag) (ds : List TripleDivisorTag) (p : ℕ)
    (hinc : ∀ d, value (inc d) = p * value d) :
    (tagLayer full inc ds).map value =
      primePowerProperDivisorList (value full) p 1 (ds.map value) := by
  simp [tagLayer, primePowerProperDivisorList_one, List.map_map, Function.comp_def, hinc]

def anchorTripleSeedWeights (p q r : ℕ) : List ℕ :=
  proper1155 ++ [1155, p, q, r]

private def grouped1155 (p q r : ℕ) : List ℕ :=
  anchorTripleSeedWeights p q r ++ anchorTripleSingleWeights p q r ++
    anchorTriplePairWeights p q r ++ anchorTripleLastWeights p q r

private theorem value_grouped (p q r : ℕ) :
    (seedTags ++ singleTags ++ pairTags ++ tripleTags).map (TripleDivisorTag.value p q r) =
      grouped1155 p q r := by
  change _ =
    anchorTripleSeedWeights p q r ++
      ([3*p,3*q,3*r] ++ afterThree1155.flatMap (fun a => [a*p,a*q,a*r])) ++
      ([p*q,p*r,q*r,3*(p*q),3*(p*r),3*(q*r)] ++
        afterThree1155.flatMap (fun a => [a*(p*q),a*(p*r),a*(q*r)])) ++
      proper1155.flatMap (fun a => [a*(p*q*r)])
  simp [seedTags, baseTags, singleTags, pairTags, tripleTags, TripleDivisorTag.value,
    anchorTripleSeedWeights, afterThree1155, proper1155, Nat.mul_assoc]

private theorem value_rTags (p q r : ℕ) :
    rTags.map (TripleDivisorTag.value p q r) =
      primePowerProperDivisorList (1155 * p * q) r 1
        (primePowerProperDivisorList (1155 * p) q 1
          (primePowerProperDivisorList 1155 p 1 proper1155)) := by
  have hP (d : TripleDivisorTag) :
      TripleDivisorTag.value p q r (incP d) = p * TripleDivisorTag.value p q r d := by
    simp [incP, TripleDivisorTag.value, pow_succ]
    ring
  have hQ (d : TripleDivisorTag) :
      TripleDivisorTag.value p q r (incQ d) = q * TripleDivisorTag.value p q r d := by
    simp [incQ, TripleDivisorTag.value, pow_succ]
    ring
  have hR (d : TripleDivisorTag) :
      TripleDivisorTag.value p q r (incR d) = r * TripleDivisorTag.value p q r d := by
    simp [incR, TripleDivisorTag.value, pow_succ]
    ring
  unfold rTags qTags pTags
  rw [tagLayer_value _ _ _ _ _ hR, tagLayer_value _ _ _ _ _ hQ, tagLayer_value _ _ _ _ _ hP]
  simp [baseTags, TripleDivisorTag.value, List.map_map, Function.comp_def]

set_option maxRecDepth 8192 in
theorem grouped1155_spec {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpFresh : ¬ p ∣ (1155 : ℕ)) (hqFresh : ¬ q ∣ 1155 * p) (hrFresh : ¬ r ∣ 1155 * p * q) :
    (grouped1155 p q r).Nodup ∧
      (grouped1155 p q r).toFinset = (1155 * p * q * r).properDivisors := by
  have hs := groupedTags_perm.map (TripleDivisorTag.value p q r)
  rw [value_grouped, value_rTags] at hs
  have hpSpec := primePowerProperDivisorList_spec (by decide : 0 < (1155 : ℕ)) hp hpFresh
    (e := 1) (ds := proper1155) (by decide) (by decide)
  simp only [pow_one] at hpSpec
  have hqSpec := primePowerProperDivisorList_spec (Nat.mul_pos (by decide) hp.pos) hq hqFresh
    (e := 1) hpSpec.1 hpSpec.2
  simp only [pow_one] at hqSpec
  have hrSpec := primePowerProperDivisorList_spec
    (Nat.mul_pos (Nat.mul_pos (by decide) hp.pos) hq.pos) hr hrFresh (e := 1) hqSpec.1 hqSpec.2
  simp only [pow_one] at hrSpec
  exact ⟨hs.nodup_iff.mpr hrSpec.1, (List.toFinset_eq_of_perm _ _ hs).trans hrSpec.2⟩

private theorem flatMapScale_sum (coefficients weights : List ℕ) :
    (coefficients.flatMap fun a => weights.map (a * ·)).sum =
      coefficients.sum * weights.sum := by
  induction coefficients with
  | nil => simp
  | cons a coefficients ih =>
    simp only [List.flatMap_cons, List.sum_append, List.sum_cons, ih, Nat.add_mul]
    congr 1
    simpa only [id, List.map_id] using (List.sum_map_mul_left weights id a)

private theorem anchorTripleSingle_sum (p q r : ℕ) :
    (anchorTripleSingleWeights p q r).sum = 2303 * (p+q+r) := by
  change ([3*p,3*q,3*r] ++ afterThree1155.flatMap (fun a => [p,q,r].map (a * ·))).sum = _
  rw [List.sum_append, flatMapScale_sum, show afterThree1155.sum = 2300 by decide]
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
  ring

private theorem anchorTriplePair_sum (p q r : ℕ) :
    (anchorTriplePairWeights p q r).sum = 2304 * (p*q+p*r+q*r) := by
  change ([p*q,p*r,q*r,3*(p*q),3*(p*r),3*(q*r)] ++
    afterThree1155.flatMap (fun a => [p*q,p*r,q*r].map (a * ·))).sum = _
  rw [List.sum_append, flatMapScale_sum, show afterThree1155.sum = 2300 by decide]
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
  ring

private theorem cover_of_three_growth_layers
    {seed w₁ w₂ w₃ : List ℕ} {D : Finset ℕ} {lo hi next₁ next₂ : ℕ}
    (hnd : (seed ++ w₁ ++ w₂ ++ w₃).Nodup)
    (hset : (seed ++ w₁ ++ w₂ ++ w₃).toFinset = D)
    (hseed : Covered seed.toFinset lo hi) (hs : lo + hi = seed.sum)
    (h₁ : growIntervalOk lo hi w₁ = true) (he₁ : hi + w₁.sum = next₁)
    (h₂ : growIntervalOk lo next₁ w₂ = true) (he₂ : next₁ + w₂.sum = next₂)
    (h₃ : growIntervalOk lo next₂ w₃ = true) :
    Covered D lo ((∑ d ∈ D, d) - lo) := by
  let all := ((seed ++ w₁) ++ w₂) ++ w₃
  have hNd : all.Nodup := by simpa only [all, List.append_assoc] using hnd
  have hSet : all.toFinset = D := by simpa only [all, List.append_assoc] using hset
  have hNd₂ : ((seed ++ w₁) ++ w₂).Nodup := (List.nodup_append.mp hNd).1
  have hNd₁ : (seed ++ w₁).Nodup := (List.nodup_append.mp hNd₂).1
  have hc₁ := cover_of_growIntervalOk hNd₁ hseed h₁
  rw [he₁] at hc₁
  have hc₂ := cover_of_growIntervalOk hNd₂ hc₁ h₂
  rw [he₂] at hc₂
  have hc₃ := cover_of_growIntervalOk hNd hc₂ h₃
  have hsum : all.sum = ∑ d ∈ D, d := by
    rw [← hSet, sum_toFinset_of_nodup hNd]
  have hend : next₂ + w₃.sum = all.sum - lo := by
    simp only [all, List.sum_append]
    omega
  rw [← hsum, ← hend, ← hSet]
  exact hc₃

set_option maxRecDepth 8192 in
private theorem anchorTripleSeed_finset (p q r : ℕ) :
    (anchorTripleSeedWeights p q r).toFinset = (1155 : ℕ).properDivisors ∪ {1155,p,q,r} := by
  have hbase : proper1155.toFinset = (1155 : ℕ).properDivisors := by decide
  simp [anchorTripleSeedWeights, List.toFinset_append, hbase]

private theorem anchorTripleSeed_sum (p q r : ℕ) :
    1158 + (p + q + r + 1146) = (anchorTripleSeedWeights p q r).sum := by
  have hbase : proper1155.sum = 1149 := by decide
  simp only [anchorTripleSeedWeights, List.sum_append, hbase, List.sum_cons, List.sum_nil]
  omega

theorem anchor1155LowerTriple_coreCover {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpFresh : ¬ p ∣ (1155 : ℕ)) (hqFresh : ¬ q ∣ 1155 * p) (hrFresh : ¬ r ∣ 1155 * p * q)
    (hlo : 1151 ≤ p) (hpq : p < q) (hqr : q < r) (hqhi : q ≤ 2293) (hhi : r ≤ 3500)
    (hMask : anchor1155SeedMaskOk p q r = true) (hspan : p + 12 ≤ r) :
    Covered (1155*p*q*r).properDivisors 1158
      ((∑ d ∈ (1155*p*q*r).properDivisors, d) - 1158) := by
  have hspec := grouped1155_spec hp hq hr hpFresh hqFresh hrFresh
  refine cover_of_three_growth_layers
    (seed := anchorTripleSeedWeights p q r) (w₁ := anchorTripleSingleWeights p q r)
    (w₂ := anchorTriplePairWeights p q r) (w₃ := anchorTripleLastWeights p q r)
    (hi := p + q + r + 1146) (next₁ := 1146 + 2304*(p+q+r))
    (next₂ := 1146 + 2304*(p+q+r+p*q+p*r+q*r))
    hspec.1 hspec.2 ?_ (anchorTripleSeed_sum p q r)
    (anchor1155LowerSingle_growth hlo hpq.le hqr.le hhi hspan) ?_
    (anchor1155LowerPair_growth hlo hpq.le hqr.le hqhi) ?_
    (anchor1155LowerLast_growth hlo hpq.le hqhi)
  · rw [anchorTripleSeed_finset]
    exact anchor1155SeedMaskOk_sound hp hq hr hlo hpq hqr hMask
  · rw [anchorTripleSingle_sum]
    ring
  · rw [anchorTriplePair_sum]
    ring

end OddWeirdSubproblems
namespace OddWeirdSubproblems

open Finset

private def anchor1155Full : List ℕ :=
  [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1155]

private def lowerTriplePrefix (p q r : ℕ) : Coordinates :=
  [(3,1), (5,1), (7,1), (11,1), (p,1), (q,1), (r,1)]

set_option maxRecDepth 8192 in
private theorem lowerTripleLowDensity {m : ℕ} (hm : 1155 < m) (hdiv : 1155 ∣ m) :
    DenseLowSums m.properDivisors 1158 6 := by
  have hOK : lowDensityOk anchor1155Full 1158 6 = true := by decide +kernel
  apply (lowDensityOk_sound (by decide : anchor1155Full.Nodup) hOK).mono
  intro d h
  have hlist : anchor1155Full.toFinset = (1155 : ℕ).divisors := by decide
  rw [hlist] at h
  have hd := Nat.dvd_of_mem_divisors h
  exact Nat.mem_properDivisors.mpr
    ⟨hd.trans hdiv, (Nat.le_of_dvd (by decide : 0 < (1155 : ℕ)) hd).trans_lt hm⟩

private theorem pseudoperfect_of_lower_triple_cover {n : ℕ}
    (ha : n.Abundant) (hn : 1158 ≤ n) (h3 : 3 ∣ n) (hodd : Odd n)
    (h1155 : 1155 ∣ n) (h12 : 12 ∣ ∑ d ∈ n.divisors, d)
    (hc : Covered n.properDivisors 1158 ((∑ d ∈ n.properDivisors, d) - 1158)) :
    n.Pseudoperfect := by
  let T := ∑ d ∈ n.properDivisors, d
  let excess := T - n
  have hab : n < T := ha
  have htotal := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  change (∑ d ∈ n.divisors, d) = T + n at htotal
  rw [htotal] at h12
  have hres : excess % 12 = 6 := by
    obtain ⟨k,hk⟩ := h3
    obtain ⟨j,hj⟩ := hodd
    obtain ⟨s,hs⟩ := h12
    dsimp [excess]
    omega
  have hAttained : HasSubsetSum n.properDivisors excess := by
    by_cases h : excess < 1158
    · apply cover_mono (properDivisors_subset_of_dvd ha.pos h1155) centralCover1155
      · omega
      · omega
    · exact hc excess (by omega) (by dsimp [excess]; omega)
  obtain ⟨w,hw,hsum⟩ := hAttained
  refine ⟨ha.pos, n.properDivisors \ w, Finset.sdiff_subset, ?_⟩
  have hwitness := Finset.sum_sdiff (f := fun d : ℕ => d) hw
  change (∑ d ∈ n.properDivisors \ w, d) + (∑ d ∈ w, d) = T at hwitness
  dsimp [excess] at hsum
  omega

theorem anchor1155LowerTriple_notWeird {p q r cutoff : ℕ} {ys : Coordinates}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpFresh : ¬ p ∣ (1155 : ℕ)) (hqFresh : ¬ q ∣ 1155 * p) (hrFresh : ¬ r ∣ 1155 * p * q)
    (hlo : 1151 ≤ p) (hpq : p < q) (hqr : q < r) (hqhi : q ≤ 2293) (hhi : r ≤ 3500)
    (hMask : anchor1155SeedMaskOk p q r = true) (hspan : p + 12 ≤ r)
    (hcutoff : 2 ≤ cutoff) (ht : TailFits cutoff ys)
    (hfloor : RankFloor [1151,1151] ys) (hlen : ys.length = 2)
    (hv : PrimeCoordinates (lowerTriplePrefix p q r ++ ys))
    (hsize : number (lowerTriplePrefix p q r ++ ys) < 10^21)
    (hodd : Odd (number (lowerTriplePrefix p q r ++ ys))) :
    ¬ (number (lowerTriplePrefix p q r ++ ys)).Weird := by
  let pre := lowerTriplePrefix p q r
  let n := number (pre ++ ys)
  have hm : number pre = 1155 * (p*q*r) := by
    norm_num [pre, lowerTriplePrefix, number, Nat.mul_assoc] <;> ring
  have hs : divisorSum pre = 2304 * ((p+1)*(q+1)*(r+1)) := by
    norm_num [pre, lowerTriplePrefix, divisorSum, powerSum, Nat.mul_assoc] <;> ring
  have hPmin : 1151^3 ≤ p*q*r := by
    simpa only [pow_succ, pow_zero, one_mul] using
      Nat.mul_le_mul (Nat.mul_le_mul hlo (hlo.trans hpq.le)) (hlo.trans (hpq.trans hqr).le)
  have hprod : p*q*r ≤ (p+1)*(q+1)*(r+1) := Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.le_succ p) (Nat.le_succ q)) (Nat.le_succ r)
  have hbigSigma : 2304 * (p*q*r) ≤ divisorSum pre := by
    rw [hs]
    exact Nat.mul_le_mul_left _ hprod
  have hTlower : 1149 * (p*q*r) ≤ divisorSum pre - number pre := by omega
  have hmFloor : 1155 * 1151^3 ≤ number pre := by
    rw [hm]
    exact Nat.mul_le_mul_left _ hPmin
  have hTFloor : 1149 * 1151^3 ≤ divisorSum pre - number pre :=
    (Nat.mul_le_mul_left _ hPmin).trans hTlower
  have hCT : 2*1158 ≤ divisorSum pre - number pre := by omega
  have hh : number pre ≤ 2*(divisorSum pre - number pre) := by omega
  have hmPos : 1155 < number pre := by omega
  have hdiv : 1155 ∣ number pre := by
    rw [hm]
    exact dvd_mul_right _ _
  have hvpre := primeCoordinates_left hv
  have hT := properSum_of_validCoordinates hvpre
  have hdense := lowerTripleLowDensity hmPos hdiv
  have hc : Covered (number pre).properDivisors 1158
      ((∑ d ∈ (number pre).properDivisors, d) - 1158) := by
    simpa only [hm, Nat.mul_assoc] using
      anchor1155LowerTriple_coreCover hp hq hr hpFresh hqFresh hrFresh hlo hpq hqr hqhi hhi hMask hspan
  have hlift := freshSizeLiftOk_sound (G := 6) hcutoff ht hfloor (by simpa using hlen.symm) hsize
    hmFloor hTFloor hCT hh
    (ceilings := [493306,493306]) (by decide +kernel)
  have hcover := knownTailLiftOk_sound hv (by decide : 0 < 1158) (by decide : 0 < 6)
    (hT.symm ▸ hCT) hdense hc hlift
  have h1155n : 1155 ∣ n := hdiv.trans (by simpa only [n, number_append] using dvd_mul_right (number pre) (number ys))
  have hs12 : 12 ∣ ∑ d ∈ n.divisors, d := by
    rw [show n = number (pre ++ ys) from rfl, ← divisorSum_eq hv, divisorSum_append, hs]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 12 ∣ 2304) _) _
  intro hw
  apply hw.2
  exact pseudoperfect_of_lower_triple_cover hw.1
    ((by norm_num : 1158 ≤ 1155 * 1151^3).trans
      (hmFloor.trans (Nat.le_of_dvd hw.1.pos
        (by simpa only [n, number_append] using dvd_mul_right (number pre) (number ys)))))
    ((by decide : 3 ∣ 1155).trans h1155n) hodd h1155n hs12 hcover

end OddWeirdSubproblems
namespace OddWeirdSubproblems

private def squarefreeSigma (ps : List ℕ) : ℕ :=
  (ps.map (· + 1)).prod

private theorem squarefree_cross_mul {floors primes : List ℕ}
    (horder : List.Forall₂ (· ≤ ·) floors primes) :
    squarefreeSigma primes * floors.prod ≤ squarefreeSigma floors * primes.prod := by
  induction horder with
  | nil => simp [squarefreeSigma]
  | @cons f p fs ps hfp _ ih =>
    have hfactor : (p + 1) * f ≤ (f + 1) * p := by
      rw [Nat.add_mul, Nat.add_mul, Nat.mul_comm p f, Nat.one_mul, Nat.one_mul]
      exact Nat.add_le_add_left hfp _
    calc
      squarefreeSigma (p :: ps) * (f :: fs).prod =
          ((p + 1) * f) * (squarefreeSigma ps * fs.prod) := by
        simp only [squarefreeSigma, List.map_cons, List.prod_cons]
        ring
      _ ≤ ((f + 1) * p) * (squarefreeSigma fs * ps.prod) :=
        Nat.mul_le_mul hfactor ih
      _ = squarefreeSigma (f :: fs) * (p :: ps).prod := by
        simp only [squarefreeSigma, List.map_cons, List.prod_cons]
        ring

private theorem squarefreeSigma_pos (xs : List ℕ) : 0 < squarefreeSigma xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    change 0 < (x + 1) * squarefreeSigma xs
    exact Nat.mul_pos (Nat.succ_pos x) ih

private theorem squarefree_ceiling {floors primes : List ℕ}
    (horder : List.Forall₂ (· ≤ ·) floors primes)
    (hab : 2310 * primes.prod < 2304 * squarefreeSigma primes) :
    2310 * floors.prod < 2304 * squarefreeSigma floors := by
  by_contra! hfloor
  have hcut : 2304 * squarefreeSigma primes * floors.prod ≤
      2310 * primes.prod * floors.prod := by
    calc
      2304 * squarefreeSigma primes * floors.prod =
          2304 * (squarefreeSigma primes * floors.prod) := by ring
      _ ≤ 2304 * (squarefreeSigma floors * primes.prod) :=
        Nat.mul_le_mul_left _ (squarefree_cross_mul horder)
      _ = (2304 * squarefreeSigma floors) * primes.prod := by ring
      _ ≤ (2310 * floors.prod) * primes.prod := Nat.mul_le_mul_right _ hfloor
      _ = 2310 * primes.prod * floors.prod := by ring
  by_cases hz : floors.prod = 0
  · have hs := squarefreeSigma_pos floors
    omega
  · exact (not_le_of_gt ((Nat.mul_lt_mul_right (Nat.pos_of_ne_zero hz)).2 hab)) hcut

def squarefree1155Coordinates (p q r s t : ℕ) : Coordinates :=
  [(3,1),(5,1),(7,1),(11,1),(p,1),(q,1),(r,1),(s,1),(t,1)]

private theorem coords1155_index {p q r s t : ℕ}
    (hv : PrimeCoordinates (squarefree1155Coordinates p q r s t))
    (ha : (number (squarefree1155Coordinates p q r s t)).Abundant) :
    2310 * [p,q,r,s,t].prod < 2304 * squarefreeSigma [p,q,r,s,t] := by
  let cs := squarefree1155Coordinates p q r s t
  have hnum : number cs = 1155 * [p,q,r,s,t].prod := by
    norm_num [cs, squarefree1155Coordinates, number] <;> ring
  have hsigma : divisorSum cs = 2304 * squarefreeSigma [p,q,r,s,t] := by
    norm_num [cs, squarefree1155Coordinates, divisorSum, squarefreeSigma, powerSum] <;> ring
  have hsum := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := number cs)
  rw [← divisorSum_eq hv, hsigma] at hsum
  have hproper : number cs < ∑ d ∈ (number cs).properDivisors, d := ha
  omega

def squarefree1155PrefixOk (p q r lo₄ lo₅ : ℕ) : Bool :=
  decide (2310 * [p,q,r,lo₄,lo₅].prod < 2304 * squarefreeSigma [p,q,r,lo₄,lo₅])

theorem squarefree1155PrefixOk_of_abundant {p q r s t lo₄ lo₅ : ℕ}
    (hv : PrimeCoordinates (squarefree1155Coordinates p q r s t))
    (ha : (number (squarefree1155Coordinates p q r s t)).Abundant)
    (ht : TailFits (r + 2) [(s,1),(t,1)])
    (hgaps : floorSteps [r,lo₄,lo₅] = true) :
    squarefree1155PrefixOk p q r lo₄ lo₅ = true := by
  have hsplit : (gapOk (r + 2) lo₄ && floorSteps [lo₄,lo₅]) = true := hgaps
  obtain ⟨hg₄, hg₅⟩ := Bool.and_eq_true_iff.mp hsplit
  have hf := rankFloor_of_steps hg₅ (tailFits_gap hg₄ ht)
  have horder : List.Forall₂ (· ≤ ·) [p,q,r,lo₄,lo₅] [p,q,r,s,t] :=
    .cons le_rfl (.cons le_rfl (.cons le_rfl (.cons hf.1 (.cons hf.2.1 .nil))))
  exact decide_eq_true (squarefree_ceiling horder (coords1155_index hv ha))

def rankedPrimeWindows (a b : ℕ) : List ℕ → List (ℕ × ℕ × ℕ)
  | [] => []
  | c :: cs => (a,b,c) :: rankedPrimeWindows b c cs

def rankedPrimeWindowsOk (upper a b : ℕ) : List ℕ → Bool
  | [] => decide (upper ≤ a)
  | c :: cs =>
    decide (Odd a) && floorSteps [a,b,c] && rankedPrimeWindowsOk upper b c cs

theorem rankedPrimeWindowsOk_sound {upper a b r : ℕ} {cs : List ℕ}
    (hrange : a ≤ r) (hrupper : r < upper) (hprime : r.Prime) (hodd : Odd r)
    (hok : rankedPrimeWindowsOk upper a b cs = true) :
    ∃ u v, (r,u,v) ∈ rankedPrimeWindows a b cs ∧ floorSteps [r,u,v] = true := by
  induction cs generalizing a b with
  | nil =>
    have hbound : upper ≤ a := of_decide_eq_true hok
    omega
  | cons c cs ih =>
    have hparts : (decide (Odd a) && floorSteps [a,b,c] &&
      rankedPrimeWindowsOk upper b c cs) = true := hok
    obtain ⟨hhead, htail⟩ := Bool.and_eq_true_iff.mp hparts
    obtain ⟨hodd_a, hgaps⟩ := Bool.and_eq_true_iff.mp hhead
    by_cases heq : r = a
    · subst r
      exact ⟨b,c,List.mem_cons_self,hgaps⟩
    · have h2 : a + 2 ≤ r := by
        obtain ⟨x,hx⟩ := of_decide_eq_true hodd_a
        obtain ⟨y,hy⟩ := hodd
        omega
      have hg : gapOk (a + 2) b = true :=
        (Bool.and_eq_true_iff.mp (show (gapOk (a + 2) b && floorSteps [b,c]) = true from
          hgaps)).1
      have hbr : b ≤ r := Nat.le_of_not_gt (fun hrb => no_prime_of_gapOk hg h2 hrb hprime)
      obtain ⟨u,v,huv,hstep⟩ := ih hbr htail
      exact ⟨u,v,List.mem_cons_of_mem _ huv,hstep⟩

end OddWeirdSubproblems
namespace OddWeirdSubproblems

private structure PrimeWindowBlock where
  upper : ℕ
  first : ℕ
  second : ℕ
  rest : List ℕ

private def block00 : PrimeWindowBlock :=
  ⟨1291, 1151, 1153, [1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297]⟩
private theorem block00_ok :
    rankedPrimeWindowsOk block00.upper block00.first block00.second block00.rest = true :=
  by decide +kernel

private def block01 : PrimeWindowBlock :=
  ⟨1451, 1291, 1297, [1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453]⟩
private theorem block01_ok :
    rankedPrimeWindowsOk block01.upper block01.first block01.second block01.rest = true :=
  by decide +kernel

private def block02 : PrimeWindowBlock :=
  ⟨1583, 1451, 1453, [1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597]⟩
private theorem block02_ok :
    rankedPrimeWindowsOk block02.upper block02.first block02.second block02.rest = true :=
  by decide +kernel

private def block03 : PrimeWindowBlock :=
  ⟨1733, 1583, 1597, [1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741]⟩
private theorem block03_ok :
    rankedPrimeWindowsOk block03.upper block03.first block03.second block03.rest = true :=
  by decide +kernel

private def block04 : PrimeWindowBlock :=
  ⟨1889, 1733, 1741, [1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901]⟩
private theorem block04_ok :
    rankedPrimeWindowsOk block04.upper block04.first block04.second block04.rest = true :=
  by decide +kernel

private def block05 : PrimeWindowBlock :=
  ⟨2053, 1889, 1901, [1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063]⟩
private theorem block05_ok :
    rankedPrimeWindowsOk block05.upper block05.first block05.second block05.rest = true :=
  by decide +kernel

private def block06 : PrimeWindowBlock :=
  ⟨2213, 2053, 2063, [2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221]⟩
private theorem block06_ok :
    rankedPrimeWindowsOk block06.upper block06.first block06.second block06.rest = true :=
  by decide +kernel

private def block07 : PrimeWindowBlock :=
  ⟨2357, 2213, 2221, [2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371]⟩
private theorem block07_ok :
    rankedPrimeWindowsOk block07.upper block07.first block07.second block07.rest = true :=
  by decide +kernel

private def block08 : PrimeWindowBlock :=
  ⟨2531, 2357, 2371, [2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539]⟩
private theorem block08_ok :
    rankedPrimeWindowsOk block08.upper block08.first block08.second block08.rest = true :=
  by decide +kernel

private def block09 : PrimeWindowBlock :=
  ⟨2687, 2531, 2539, [2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689]⟩
private theorem block09_ok :
    rankedPrimeWindowsOk block09.upper block09.first block09.second block09.rest = true :=
  by decide +kernel

private def block10 : PrimeWindowBlock :=
  ⟨2819, 2687, 2689, [2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833]⟩
private theorem block10_ok :
    rankedPrimeWindowsOk block10.upper block10.first block10.second block10.rest = true :=
  by decide +kernel

private def block11 : PrimeWindowBlock :=
  ⟨2999, 2819, 2833, [2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001]⟩
private theorem block11_ok :
    rankedPrimeWindowsOk block11.upper block11.first block11.second block11.rest = true :=
  by decide +kernel

private def block12 : PrimeWindowBlock :=
  ⟨3181, 2999, 3001, [3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187]⟩
private theorem block12_ok :
    rankedPrimeWindowsOk block12.upper block12.first block12.second block12.rest = true :=
  by decide +kernel

private def block13 : PrimeWindowBlock :=
  ⟨3331, 3181, 3187, [3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343]⟩
private theorem block13_ok :
    rankedPrimeWindowsOk block13.upper block13.first block13.second block13.rest = true :=
  by decide +kernel

private def block14 : PrimeWindowBlock :=
  ⟨3500, 3331, 3343, [3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517]⟩
private theorem block14_ok :
    rankedPrimeWindowsOk block14.upper block14.first block14.second block14.rest = true :=
  by decide +kernel

private def primeWindowBlocks : List PrimeWindowBlock :=
  [block00, block01, block02, block03, block04, block05, block06, block07, block08, block09, block10, block11, block12, block13, block14]

def squarefree1155PrimeTable : List (ℕ × ℕ × ℕ) :=
  primeWindowBlocks.flatMap fun block =>
    rankedPrimeWindows block.first block.second block.rest

private theorem useWindowBlock {r : ℕ} {block : PrimeWindowBlock}
    (hw : block ∈ primeWindowBlocks)
    (hc : rankedPrimeWindowsOk block.upper block.first block.second block.rest = true)
    (hlo : block.first ≤ r) (hhi : r < block.upper) (hr : r.Prime) (ho : Odd r) :
    ∃ u v, (r,u,v) ∈ squarefree1155PrimeTable ∧ floorSteps [r,u,v] = true := by
  obtain ⟨u,v,hm,hgap⟩ := rankedPrimeWindowsOk_sound hlo hhi hr ho hc
  exact ⟨u,v,List.mem_flatMap.mpr ⟨block,hw,hm⟩,hgap⟩

private theorem block00_mem : block00 ∈ primeWindowBlocks :=
  List.mem_cons_self

private theorem block01_mem : block01 ∈ primeWindowBlocks :=
  List.mem_cons_of_mem _ (List.mem_cons_self)

private theorem block02_mem : block02 ∈ primeWindowBlocks :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))

private theorem block03_mem : block03 ∈ primeWindowBlocks :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))

private theorem block04_mem : block04 ∈ primeWindowBlocks :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))

private theorem block05_mem : block05 ∈ primeWindowBlocks :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))

private theorem block06_mem : block06 ∈ primeWindowBlocks :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))

private theorem block07_mem : block07 ∈ primeWindowBlocks :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))

private theorem block08_mem : block08 ∈ primeWindowBlocks :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))

private theorem block09_mem : block09 ∈ primeWindowBlocks :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))

private theorem block10_mem : block10 ∈ primeWindowBlocks :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))

private theorem block11_mem : block11 ∈ primeWindowBlocks :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))

private theorem block12_mem : block12 ∈ primeWindowBlocks :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))

private theorem block13_mem : block13 ∈ primeWindowBlocks :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))

private theorem block14_mem : block14 ∈ primeWindowBlocks :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))))

theorem squarefree1155PrimeTable_complete {r : ℕ}
    (hlo : 1151 ≤ r) (hhi : r < 3500) (hr : r.Prime) (ho : Odd r) :
    ∃ u v, (r,u,v) ∈ squarefree1155PrimeTable ∧ floorSteps [r,u,v] = true := by
  by_cases h0 : r < 1291
  · exact useWindowBlock block00_mem block00_ok (show 1151 ≤ r by omega)
      (show r < 1291 by omega) hr ho
  by_cases h1 : r < 1451
  · exact useWindowBlock block01_mem block01_ok (show 1291 ≤ r by omega)
      (show r < 1451 by omega) hr ho
  by_cases h2 : r < 1583
  · exact useWindowBlock block02_mem block02_ok (show 1451 ≤ r by omega)
      (show r < 1583 by omega) hr ho
  by_cases h3 : r < 1733
  · exact useWindowBlock block03_mem block03_ok (show 1583 ≤ r by omega)
      (show r < 1733 by omega) hr ho
  by_cases h4 : r < 1889
  · exact useWindowBlock block04_mem block04_ok (show 1733 ≤ r by omega)
      (show r < 1889 by omega) hr ho
  by_cases h5 : r < 2053
  · exact useWindowBlock block05_mem block05_ok (show 1889 ≤ r by omega)
      (show r < 2053 by omega) hr ho
  by_cases h6 : r < 2213
  · exact useWindowBlock block06_mem block06_ok (show 2053 ≤ r by omega)
      (show r < 2213 by omega) hr ho
  by_cases h7 : r < 2357
  · exact useWindowBlock block07_mem block07_ok (show 2213 ≤ r by omega)
      (show r < 2357 by omega) hr ho
  by_cases h8 : r < 2531
  · exact useWindowBlock block08_mem block08_ok (show 2357 ≤ r by omega)
      (show r < 2531 by omega) hr ho
  by_cases h9 : r < 2687
  · exact useWindowBlock block09_mem block09_ok (show 2531 ≤ r by omega)
      (show r < 2687 by omega) hr ho
  by_cases h10 : r < 2819
  · exact useWindowBlock block10_mem block10_ok (show 2687 ≤ r by omega)
      (show r < 2819 by omega) hr ho
  by_cases h11 : r < 2999
  · exact useWindowBlock block11_mem block11_ok (show 2819 ≤ r by omega)
      (show r < 2999 by omega) hr ho
  by_cases h12 : r < 3181
  · exact useWindowBlock block12_mem block12_ok (show 2999 ≤ r by omega)
      (show r < 3181 by omega) hr ho
  by_cases h13 : r < 3331
  · exact useWindowBlock block13_mem block13_ok (show 3181 ≤ r by omega)
      (show r < 3331 by omega) hr ho
  exact useWindowBlock block14_mem block14_ok (show 3331 ≤ r by omega)
      (show r < 3500 by omega) hr ho

end OddWeirdSubproblems
namespace OddWeirdSubproblems

open Finset

private def triplePrefix (p q r : ℕ) : Coordinates :=
  [(3,1), (5,1), (7,1), (11,1), (p,1), (q,1), (r,1)]

private theorem denseLowSums_self {D : Finset ℕ} {C : ℕ} (hC : 0 < C) :
    DenseLowSums D C C := by
  intro j hj
  have hj0 : j = 0 := by omega
  subst j
  exact ⟨0, le_rfl, by simpa only [Nat.zero_add] using hC, ∅, Finset.empty_subset _, by simp⟩

theorem anchor1155ComputedTail_actualExcess_notWeird {p q r cutoff C : ℕ} {ys : Coordinates}
    (hC : 0 < C) (hCmax : C ≤ 65536)
    (hlo : 1151 ≤ p) (hpq : p ≤ q) (hqr : q ≤ r)
    (hc : Covered (number (triplePrefix p q r)).properDivisors C
      ((∑ d ∈ (number (triplePrefix p q r)).properDivisors, d) - C))
    (hcutoff : 2 ≤ cutoff) (ht : TailFits cutoff ys)
    (hfloor : RankFloor [1151,1151] ys) (hlen : ys.length = 2)
    (hv : PrimeCoordinates (triplePrefix p q r ++ ys))
    (hsize : number (triplePrefix p q r ++ ys) < 10^21)
    (hsmall :
      let n := number (triplePrefix p q r ++ ys)
      let excess := (∑ d ∈ n.properDivisors, d) - n
      n.Weird → excess < C → HasSubsetSum n.properDivisors excess) :
    ¬ (number (triplePrefix p q r ++ ys)).Weird := by
  let pre := triplePrefix p q r
  let n := number (pre ++ ys)
  have hm : number pre = 1155 * (p*q*r) := by
    norm_num [pre, triplePrefix, number, Nat.mul_assoc] <;> ring
  have hs : divisorSum pre = 2304 * ((p+1)*(q+1)*(r+1)) := by
    norm_num [pre, triplePrefix, divisorSum, powerSum, Nat.mul_assoc] <;> ring
  have hPmin : 1151^3 ≤ p*q*r := by
    simpa only [pow_succ, pow_zero, one_mul] using
      Nat.mul_le_mul (Nat.mul_le_mul hlo (hlo.trans hpq)) (hlo.trans (hpq.trans hqr))
  have hprod : p*q*r ≤ (p+1)*(q+1)*(r+1) := Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.le_succ p) (Nat.le_succ q)) (Nat.le_succ r)
  have hbigSigma : 2304 * (p*q*r) ≤ divisorSum pre := by
    rw [hs]
    exact Nat.mul_le_mul_left _ hprod
  have hTlower : 1149 * (p*q*r) ≤ divisorSum pre - number pre := by omega
  have hmFloor : 1155 * 1151^3 ≤ number pre := by
    rw [hm]
    exact Nat.mul_le_mul_left _ hPmin
  have hTFloor : 1149 * 1151^3 ≤ divisorSum pre - number pre :=
    (Nat.mul_le_mul_left _ hPmin).trans hTlower
  have hCT : 2*C ≤ divisorSum pre - number pre := by omega
  have hh : number pre ≤ 2*(divisorSum pre - number pre) := by omega
  have hvpre := primeCoordinates_left hv
  have hT := properSum_of_validCoordinates hvpre
  have hfresh : freshSizeLiftOk (10^21) C C (1155*1151^3) (1149*1151^3)
      [1151,1151] [493306,493306] = true := by
    simp [freshSizeLiftOk]
    omega
  have hlift := freshSizeLiftOk_sound hcutoff ht hfloor (by simpa using hlen.symm) hsize
    hmFloor hTFloor hCT hh hfresh
  have hcover := knownTailLiftOk_sound hv hC hC
    (hT.symm ▸ hCT) (denseLowSums_self hC) hc hlift
  intro hw
  apply hw.2
  let T := ∑ d ∈ n.properDivisors, d
  change Covered n.properDivisors C (T - C) at hcover
  have hab : n < T := hw.1
  have hpreDiv : number pre ∣ n := by
    simpa only [n, number_append] using dvd_mul_right (number pre) (number ys)
  have hn : C ≤ n := hCmax.trans ((by decide : 65536 ≤ 1155 * 1151^3).trans
    (hmFloor.trans (Nat.le_of_dvd hw.1.pos hpreDiv)))
  have hAttained : HasSubsetSum n.properDivisors (T - n) := by
    by_cases h : T - n < C
    · exact hsmall hw h
    · exact hcover (T - n) (by omega) (by omega)
  obtain ⟨w,hwitness,hsum⟩ := hAttained
  refine ⟨hw.1.pos, n.properDivisors \ w, Finset.sdiff_subset, ?_⟩
  have htotal := Finset.sum_sdiff (f := fun d : ℕ => d) hwitness
  change (∑ d ∈ n.properDivisors \ w, d) + (∑ d ∈ w, d) = T at htotal
  change (∑ d ∈ w, d) = T - n at hsum
  change (∑ d ∈ n.properDivisors \ w, d) = n
  omega

end OddWeirdSubproblems
namespace OddWeirdSubproblems

open Finset

private def bitIntervalBitsOk (bits : ℕ) (a b : ℕ) : Bool :=
  let mask := ((1 : ℕ) <<< (b + 1 - a)) - 1
  decide (((bits >>> a) &&& mask) = mask)

private theorem bitIntervalBitsOk_eq (ds : List ℕ) (a b : ℕ) :
    bitIntervalBitsOk (subsetBits ds) a b = bitIntervalOk ds a b := rfl

private def filteredLowExcessOk (bits : ℕ) (C : ℕ) (needed : ℕ → Bool) : Bool :=
  (List.range ((C+5)/12)).all fun j => !needed (12*j+6) || bits.testBit (12*j+6)

def filteredTripleSeedGrowthOk (ds : List ℕ) (seedLength C : ℕ) (needed : ℕ → Bool) : Bool :=
  let seed := ds.take seedLength
  let rest := ds.drop seedLength
  let high := seed.sum - C
  let bits := subsetBits seed
  decide (0 < C ∧ C ≤ 65536 ∧ 2*C ≤ seed.sum) &&
    bitIntervalBitsOk bits C high && filteredLowExcessOk bits C needed &&
    growIntervalOk C high rest

theorem filteredTripleSeedGrowthOk_sound {n seedLength C : ℕ} {ds : List ℕ} {needed : ℕ → Bool}
    (hnd : ds.Nodup) (hset : ds.toFinset = n.properDivisors)
    (hok : filteredTripleSeedGrowthOk ds seedLength C needed = true) :
    0 < C ∧ C ≤ 65536 ∧
    Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C) ∧
    ∀ x < C, x % 12 = 6 → needed x = true → HasSubsetSum n.properDivisors x := by
  let seed := ds.take seedLength
  let rest := ds.drop seedLength
  have hsplit : seed ++ rest = ds := List.take_append_drop _ _
  have hnd' : (seed ++ rest).Nodup := hsplit.symm ▸ hnd
  have hndSeed := (List.nodup_append.mp hnd').1
  change (decide (0 < C ∧ C ≤ 65536 ∧ 2*C ≤ seed.sum) &&
    bitIntervalBitsOk (subsetBits seed) C (seed.sum-C) && filteredLowExcessOk (subsetBits seed) C needed &&
    growIntervalOk C (seed.sum-C) rest) = true at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, bitIntervalBitsOk_eq] at hok
  obtain ⟨⟨⟨⟨hC,hMax,hRoom⟩,hBits⟩,hLow⟩,hGrow⟩ := hok
  have hcovered := cover_of_growIntervalOk hnd' (cover_of_bitIntervalOk hndSeed hBits) hGrow
  have htotal := sum_toFinset_of_nodup hnd
  rw [hset, ← hsplit, List.sum_append] at htotal
  refine ⟨hC,hMax,?_,?_⟩
  · rw [htotal]
    have he : seed.sum - C + rest.sum = seed.sum + rest.sum - C := by omega
    rw [← he, ← hset, ← hsplit]
    exact hcovered
  · intro x hx hres hneeded
    let j := x/12
    have hj : j < (C+5)/12 := by dsimp [j]; omega
    have he : 12*j+6 = x := by dsimp [j]; omega
    simp only [filteredLowExcessOk, List.all_eq_true, List.mem_range] at hLow
    have hbit := hLow j hj
    rw [he, hneeded] at hbit
    simp only [Bool.not_true, Bool.false_or] at hbit
    obtain ⟨t,ht,hs⟩ := testBit_subsetBits hndSeed hbit
    refine ⟨t,ht.trans ?_,hs⟩
    intro u hu
    rw [← hset, ← hsplit]
    exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hu))

end OddWeirdSubproblems
namespace OddWeirdSubproblems

open Finset

private def residualInsert (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: residualInsert x ys

private theorem residualInsert_perm (x : ℕ) (xs : List ℕ) :
    List.Perm (residualInsert x xs) (x :: xs) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : x ≤ y
    · simpa only [residualInsert, if_pos h] using List.Perm.refl (x :: y :: ys)
    · simpa only [residualInsert, if_neg h] using
        (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

private def residualSort : List ℕ → List ℕ
  | [] => []
  | x :: xs => residualInsert x (residualSort xs)

private theorem residualSort_perm (xs : List ℕ) : List.Perm (residualSort xs) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    exact (residualInsert_perm x (residualSort xs)).trans (List.Perm.cons x ih)

def sorted1155Triple (p q r : ℕ) : List ℕ :=
  residualSort (grouped1155 p q r)

theorem sorted1155Triple_spec {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpFresh : ¬ p ∣ (1155 : ℕ)) (hqFresh : ¬ q ∣ 1155 * p)
    (hrFresh : ¬ r ∣ 1155 * p * q) :
    (sorted1155Triple p q r).Nodup ∧
      (sorted1155Triple p q r).toFinset = (1155 * p * q * r).properDivisors := by
  obtain ⟨hnd, hset⟩ := grouped1155_spec hp hq hr hpFresh hqFresh hrFresh
  have hperm : List.Perm (sorted1155Triple p q r) (grouped1155 p q r) :=
    residualSort_perm _
  exact ⟨hperm.nodup_iff.mpr hnd, (List.toFinset_eq_of_perm _ _ hperm).trans hset⟩

def necessary1155TripleLow (p q r x : ℕ) : Bool :=
  decide (Nat.gcd (2 * (1155 * p * q * r)) (2304 * (p + 1) * (q + 1) * (r + 1)) ∣ x ∧
    ¬ 18 ∣ x)

theorem sorted1155Triple_cover {p q r seedLength C : ℕ} {needed : ℕ → Bool}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpFresh : ¬ p ∣ (1155 : ℕ)) (hqFresh : ¬ q ∣ 1155 * p)
    (hrFresh : ¬ r ∣ 1155 * p * q)
    (hok : filteredTripleSeedGrowthOk (sorted1155Triple p q r) seedLength C needed = true) :
    let n := 1155 * p * q * r
    0 < C ∧ C ≤ 65536 ∧
      Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C) ∧
      ∀ x < C, x % 12 = 6 → needed x = true → HasSubsetSum n.properDivisors x := by
  obtain ⟨hnd, hset⟩ := sorted1155Triple_spec hp hq hr hpFresh hqFresh hrFresh
  exact filteredTripleSeedGrowthOk_sound hnd hset hok

end OddWeirdSubproblems
namespace OddWeirdSubproblems

def smallExcessWindowEmpty (bound C m sigma s : ℕ) : Bool :=
  let delta := 2 * m - sigma
  min ((bound - 1) / m) ((sigma - 1) / delta) <
    max (s + 2) ((sigma - C) / delta + 1)

theorem smallExcessWindowEmpty_sound {bound C m sigma s t : ℕ}
    (hm : 0 < m) (hdef : sigma < 2 * m) (hsep : s + 2 ≤ t)
    (hsize : m * t < bound) (hab : 2 * (m * t) < sigma * (t + 1))
    (hok : smallExcessWindowEmpty bound C m sigma s = true) :
    C ≤ sigma * (t + 1) - 2 * (m * t) := by
  let delta := 2 * m - sigma
  have hd : 0 < delta := by dsimp [delta]; omega
  have he : delta * t + sigma * t = 2 * (m * t) := by
    calc
      delta * t + sigma * t = (delta + sigma) * t := (Nat.add_mul _ _ _).symm
      _ = 2 * (m * t) := by
        rw [show delta + sigma = 2 * m by dsimp [delta]; omega, Nat.mul_assoc]
  rw [Nat.mul_succ] at hab ⊢
  have hp : delta * t < sigma := by omega
  have htSize : t ≤ (bound - 1) / m := (Nat.le_div_iff_mul_le hm).2 (by
    rw [Nat.mul_comm t m]
    omega)
  have htAb : t ≤ (sigma - 1) / delta := (Nat.le_div_iff_mul_le hd).2 (by
    rw [Nat.mul_comm t delta]
    omega)
  by_contra! hsmall
  have htPos : 0 < t := by omega
  have hproduct : 0 < delta * t := Nat.mul_pos hd htPos
  have hbelow : sigma - C < t * delta := by
    rw [Nat.mul_comm t delta]
    omega
  have hlow : (sigma - C) / delta < t := (Nat.div_lt_iff_lt_mul hd).2 hbelow
  have hwindow : min ((bound - 1) / m) ((sigma - 1) / delta) <
      max (s + 2) ((sigma - C) / delta + 1) := by
    simpa [smallExcessWindowEmpty, delta] using hok
  exact (not_lt_of_ge ((max_le hsep (Nat.succ_le_of_lt hlow)).trans
    (le_min htSize htAb))) hwindow

theorem rankedTail_notAbundant {m sigma S s t : ℕ}
    (hdef : sigma ≤ 2 * m) (hs : S ≤ s) (ht : s + 2 ≤ t)
    (hslope : sigma ≤ (2 * m - sigma) * S)
    (hcorner : sigma * (S + 1) * (S + 3) ≤ 2 * m * S * (S + 2)) :
    sigma * (s + 1) * (t + 1) ≤ 2 * m * s * t := by
  let delta := 2 * m - sigma
  have hd : delta + sigma = 2 * m := Nat.sub_add_cancel hdef
  have cornerExpansion : sigma * (S + 1) * (S + 3) =
      sigma * S * (S + 2) + sigma * (S + (S + 2) + 1) := by ring
  have cornerBound : sigma * (S + (S + 2) + 1) ≤ delta * S * (S + 2) := by
    rw [cornerExpansion, ← hd, Nat.add_mul, Nat.add_mul] at hcorner
    omega
  have ht' : S + 2 ≤ t := (Nat.add_le_add_right hs 2).trans ht
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ht'
  have hsa : sigma * a ≤ delta * a * (S + 2) := by
    calc
      sigma * a ≤ (delta * S) * a := Nat.mul_le_mul_right _ hslope
      _ = delta * a * S := by ring
      _ ≤ delta * a * (S + 2) := Nat.mul_le_mul_left _ (by omega)
  have hsb : sigma * b ≤ delta * S * b := Nat.mul_le_mul_right _ hslope
  have expansion : sigma * (S + a + 1) * (S + 2 + b + 1) =
      sigma * (S + a) * (S + 2 + b) +
        (sigma * (S + (S + 2) + 1) + sigma * a + sigma * b) := by ring
  have boundExpansion : 2 * m * (S + a) * (S + 2 + b) =
      sigma * (S + a) * (S + 2 + b) +
        (delta * S * (S + 2) + delta * a * (S + 2) + delta * S * b + delta * a * b) := by
    rw [← hd]
    ring
  rw [expansion, boundExpansion]
  omega

def rankedTailSmallExcessOk (bound C m sigma r S : ℕ) : Bool :=
  decide (0 < m ∧ sigma ≤ 2 * m ∧ sigma ≤ (2 * m - sigma) * S ∧
    sigma * (S + 1) * (S + 3) ≤ 2 * m * S * (S + 2)) &&
  (List.range (S - (r + 1))).all fun i =>
    let s := r + 1 + i
    decide (sigma * (s + 1) < 2 * (m * s)) &&
      smallExcessWindowEmpty bound C (m * s) (sigma * (s + 1)) s

theorem rankedTailSmallExcessOk_sound {bound C m sigma r S s t : ℕ}
    (hps : s.Prime) (hrs : r < s) (ht : s + 2 ≤ t)
    (hsize : m * s * t < bound)
    (hab : 2 * (m * s * t) < sigma * (s + 1) * (t + 1))
    (hok : rankedTailSmallExcessOk bound C m sigma r S = true) :
    C ≤ sigma * (s + 1) * (t + 1) - 2 * (m * s * t) := by
  simp only [rankedTailSmallExcessOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hm, hdef, hslope, hcorner⟩, hsmall⟩ := hok
  by_cases hsS : s < S
  · have hi : s - (r + 1) < S - (r + 1) := by omega
    have hsok := List.all_eq_true.mp hsmall (s - (r + 1)) (List.mem_range.mpr hi)
    have hindex : r + 1 + (s - (r + 1)) = s := by omega
    simp only [hindex, Bool.and_eq_true, decide_eq_true_eq] at hsok
    exact smallExcessWindowEmpty_sound (Nat.mul_pos hm hps.pos) hsok.1 ht hsize hab hsok.2
  · have hlarge := rankedTail_notAbundant hdef (Nat.le_of_not_gt hsS) ht hslope hcorner
    exact (hab.not_ge (by simpa only [Nat.mul_assoc] using hlarge)).elim

theorem squarefreeTailExcess_constraints {m sigma k s t : ℕ}
    (hn : m * s * t = 3 * k) (hk : ¬ 3 ∣ k) (hodd : Odd k)
    (h12 : 12 ∣ sigma) (h9 : 9 ∣ sigma)
    (hab : 2 * (m * s * t) < sigma * (s + 1) * (t + 1)) :
    let excess := sigma * (s + 1) * (t + 1) - 2 * (m * s * t)
    excess % 12 = 6 ∧ ¬ 18 ∣ excess ∧ Nat.gcd (2 * m) sigma ∣ excess := by
  let sum := sigma * (s + 1) * (t + 1)
  let n := m * s * t
  let excess := sum - 2 * n
  change excess % 12 = 6 ∧ ¬ 18 ∣ excess ∧ Nat.gcd (2 * m) sigma ∣ excess
  have htotal : 2 * n + excess = sum := by
    change 2 * n < sum at hab
    dsimp [excess]
    omega
  have h12sum : 12 ∣ sum := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h12 _) _
  have h9sum : 9 ∣ sum := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _
  change n = 3 * k at hn
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hodd
    obtain ⟨b, hb⟩ := h12sum
    omega
  · intro h18
    obtain ⟨a, ha⟩ := h18
    obtain ⟨b, hb⟩ := h9sum
    apply hk
    exact (Nat.dvd_iff_mod_eq_zero).2 (by omega)
  · apply Nat.dvd_sub
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _) _
    · rw [show 2 * n = (2 * m) * s * t by simp [n, Nat.mul_assoc]]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) _

end OddWeirdSubproblems
namespace OddWeirdSubproblems

open Finset

private def core1155 (p q r : ℕ) : Coordinates :=
  [(3,1),(5,1),(7,1),(11,1),(p,1),(q,1),(r,1)]

private theorem allLowExcess_mod (n T : ℕ) (hab : n < T)
    (h3 : 3 ∣ n) (hood : Odd n) (h12 : 12 ∣ T + n) :
    (T - n) % 12 = 6 := by
  obtain ⟨a, ha⟩ := h3
  obtain ⟨b, hb⟩ := hood
  obtain ⟨c, hc⟩ := h12
  omega

private theorem allLowExcess_base {n x : ℕ} (hn : 0 < n) (hdiv : 1155 ∣ n)
    (hmod : x % 12 = 6) (hbound : x < 1158) :
    HasSubsetSum n.properDivisors x := by
  have hlo : 3 ≤ x := by omega
  have hhi : x ≤ 1146 := by omega
  obtain ⟨w, hmem, hsum⟩ := centralCover1155 x hlo hhi
  exact ⟨w, hmem.trans (properDivisors_subset_of_dvd hn hdiv), hsum⟩

theorem sorted1155AllLow_notWeird {p q r s t length C : ℕ} {needed : ℕ → Bool}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpf : ¬ p ∣ (1155 : ℕ)) (hqf : ¬ q ∣ 1155 * p) (hrf : ¬ r ∣ 1155 * p * q)
    (hlo : 1151 ≤ p) (hpq : p ≤ q) (hqr : q ≤ r)
    (ht : TailFits (r+2) [(s,1),(t,1)])
    (hv : PrimeCoordinates (squarefree1155Coordinates p q r s t))
    (hs : number (squarefree1155Coordinates p q r s t) < 10^21)
    (hood : Odd (number (squarefree1155Coordinates p q r s t)))
    (hok : filteredTripleSeedGrowthOk (sorted1155Triple p q r) length C needed = true)
    (hcheckLow : C ≤ 1158 ∨ ∀ x < C, x % 12 = 6 → needed x = true) :
    ¬ (number (squarefree1155Coordinates p q r s t)).Weird := by
  let core := core1155 p q r
  let ys : Coordinates := [(s,1),(t,1)]
  let n := number (core ++ ys)
  have hm : number core = 1155 * p * q * r := by
    norm_num [core, core1155, number] <;> ring
  have hσ : divisorSum core = 2304 * (p+1) * (q+1) * (r+1) := by
    norm_num [core, core1155, divisorSum, powerSum] <;> ring
  obtain ⟨hC,hCmax,hcentral,hlow⟩ := sorted1155Triple_cover hp hq hr hpf hqf hrf hok
  have hcover : Covered (number core).properDivisors C
      ((∑ d ∈ (number core).properDivisors, d) - C) := by
    rw [hm]
    exact hcentral
  have hst : RankFloor [1151,1151] ys := by
    obtain ⟨hrs, _, _, _, _, htt⟩ := ht
    obtain ⟨hst, _, _, _, _, _⟩ := htt
    exact ⟨by omega, by omega, trivial⟩
  change ¬ n.Weird
  apply anchor1155ComputedTail_actualExcess_notWeird hC hCmax hlo hpq hqr hcover
    (by omega : 2 ≤ r+2) ht hst rfl hv hs
  dsimp only
  intro hw hlt
  change n.Weird at hw
  let T := ∑ d ∈ n.properDivisors, d
  let E := T - n
  change E < C at hlt
  change HasSubsetSum n.properDivisors E
  have hcore_dvd : number core ∣ n := by
    rw [show n = number (core ++ ys) from rfl, number_append]
    exact dvd_mul_right _ _
  have h1155 : 1155 ∣ number core := by
    rw [hm]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have h1155n : 1155 ∣ n := h1155.trans hcore_dvd
  have h3 : 3 ∣ n := (by decide : 3 ∣ 1155).trans h1155n
  have h12 : 12 ∣ ∑ d ∈ n.divisors, d := by
    change 12 ∣ ∑ d ∈ (number (core ++ ys)).divisors, d
    rw [← divisorSum_eq (show PrimeCoordinates (core ++ ys) from hv), divisorSum_append, hσ]
    exact dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (by decide : 12 ∣ 2304) _) _) _) _
  have hsum := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  change (∑ d ∈ n.divisors, d) = T + n at hsum
  rw [hsum] at h12
  have hab : n < T := hw.1
  have hr6 : E % 12 = 6 :=
    allLowExcess_mod n T hab h3 hood h12
  rcases hcheckLow with hsmall | hall
  · exact allLowExcess_base (n := n) (x := E) hw.1.pos h1155n hr6
      (Nat.lt_of_lt_of_le hlt hsmall)
  · obtain ⟨w,hw_mem,hw_sum⟩ := hlow E hlt hr6 (hall E hlt hr6)
    exact ⟨w, hw_mem.trans (properDivisors_subset_of_dvd hw.1.pos (hm ▸ hcore_dvd)), hw_sum⟩

end OddWeirdSubproblems
namespace OddWeirdSubproblems

open Finset

private def restrictedCore1155 (p q r : ℕ) : Coordinates :=
  [(3,1),(5,1),(7,1),(11,1),(p,1),(q,1),(r,1)]

theorem sorted1155RestrictedLow_notWeird {p q r s t length C : ℕ} {needed : ℕ → Bool}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpf : ¬ p ∣ (1155 : ℕ)) (hqf : ¬ q ∣ 1155 * p) (hrf : ¬ r ∣ 1155 * p * q)
    (hlo : 1151 ≤ p) (hpq : p ≤ q) (hqr : q ≤ r)
    (ht : TailFits (r+2) [(s,1),(t,1)])
    (hv : PrimeCoordinates (squarefree1155Coordinates p q r s t))
    (hs : number (squarefree1155Coordinates p q r s t) < 10^21)
    (hood : Odd (number (squarefree1155Coordinates p q r s t)))
    (hok : filteredTripleSeedGrowthOk (sorted1155Triple p q r) length C needed = true)
    (hcheckLow : needed = necessary1155TripleLow p q r ∨
      ∃ corner, rankedTailSmallExcessOk (10^21) C (1155*p*q*r)
        (2304*(p+1)*(q+1)*(r+1)) r corner = true) :
    ¬ (number (squarefree1155Coordinates p q r s t)).Weird := by
  let core := restrictedCore1155 p q r
  let ys : Coordinates := [(s,1),(t,1)]
  let n := number (core ++ ys)
  have hm : number core = 1155 * p * q * r := by
    norm_num [core, restrictedCore1155, number] <;> ring
  have hσ : divisorSum core = 2304 * (p+1) * (q+1) * (r+1) := by
    norm_num [core, restrictedCore1155, divisorSum, powerSum] <;> ring
  obtain ⟨hC,hCmax,hcentral,hlow⟩ := sorted1155Triple_cover hp hq hr hpf hqf hrf hok
  have hcover : Covered (number core).properDivisors C
      ((∑ d ∈ (number core).properDivisors, d) - C) := by
    rw [hm]
    exact hcentral
  have hst : RankFloor [1151,1151] ys := by
    obtain ⟨hrs, _, _, _, _, htt⟩ := ht
    obtain ⟨hst, _, _, _, _, _⟩ := htt
    exact ⟨by omega, by omega, trivial⟩
  change ¬ n.Weird
  apply anchor1155ComputedTail_actualExcess_notWeird hC hCmax hlo hpq hqr hcover
    (by omega : 2 ≤ r+2) ht hst rfl hv hs
  dsimp only
  intro hw hlt
  change n.Weird at hw
  let T := ∑ d ∈ n.properDivisors, d
  let E := T - n
  change E < C at hlt
  change HasSubsetSum n.properDivisors E
  have hcore_dvd : number core ∣ n := by
    rw [show n = number (core ++ ys) from rfl, number_append]
    exact dvd_mul_right _ _
  let m := 1155*p*q*r
  let sigma := 2304*(p+1)*(q+1)*(r+1)
  have hmN : n = m*s*t := by
    norm_num [n, core, restrictedCore1155, ys, m, number] <;> ring
  have hSigmaN : divisorSum (core ++ ys) = sigma*(s+1)*(t+1) := by
    rw [divisorSum_append, hσ]
    norm_num [ys, sigma, divisorSum, powerSum] <;> ring
  have hsum := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  rw [← divisorSum_eq (show PrimeCoordinates (core ++ ys) from hv), hSigmaN] at hsum
  change sigma*(s+1)*(t+1) = T + n at hsum
  have hab : n < T := hw.1
  have hab' : 2*(m*s*t) < sigma*(s+1)*(t+1) := by omega
  have hE : E = sigma*(s+1)*(t+1) - 2*(m*s*t) := by
    dsimp [E]
    omega
  obtain ⟨hrs, _, hpS, _, _, htt⟩ := ht
  obtain ⟨hst, _, hpT, _, _, _⟩ := htt
  rcases hcheckLow with need | ⟨corner, hcheck⟩
  · let k := 385*p*q*r*s*t
    have hkN : m*s*t = 3*k := by dsimp [m, k]; ring
    have n3 (x : ℕ) (hx : x.Prime) (hlo : 3 < x) : ¬ 3 ∣ x := by
      intro hd
      rcases (Nat.dvd_prime hx).mp hd with h | h <;> omega
    have hkn : ¬ 3 ∣ k := by
      dsimp [k]
      simp only [(by decide : (3 : ℕ).Prime).dvd_mul, not_or]
      exact ⟨⟨⟨⟨⟨by decide, n3 p hp (by omega)⟩, n3 q hq (by omega)⟩,
        n3 r hr (by omega)⟩, n3 s hpS (by omega)⟩, n3 t hpT (by omega)⟩
    have hkOdd : Odd k := by
      have hnOdd : Odd n := hood
      obtain ⟨a, ha⟩ := hnOdd
      exact ⟨k/2, by omega⟩
    have h9 : 9 ∣ sigma :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 9 ∣ 2304) _) _) _
    have h12 : 12 ∣ sigma :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 12 ∣ 2304) _) _) _
    obtain ⟨hmod, hnot18, hcommon⟩ :=
      squarefreeTailExcess_constraints hkN hkn hkOdd h12 h9 hab'
    rw [← hE] at hmod hnot18 hcommon
    have hneeded : needed E = true := by
      rw [need]
      exact decide_eq_true ⟨hcommon, hnot18⟩
    obtain ⟨w, hw_mem, hw_sum⟩ := hlow E hlt hmod hneeded
    exact ⟨w, hw_mem.trans (properDivisors_subset_of_dvd hw.1.pos (hm ▸ hcore_dvd)), hw_sum⟩
  · have hsize : m*s*t < 10^21 := by
      rw [← hmN]
      exact hs
    have hlarge := rankedTailSmallExcessOk_sound hpS (by omega) hst hsize hab' hcheck
    exact (hlt.not_ge (hE.symm ▸ hlarge)).elim

end OddWeirdSubproblems
namespace OddWeirdSubproblems

structure Anchor1155MaskInterval where
  secondPrime : ℕ
  order : ℕ
  lower : ℕ
  upper : ℕ

end OddWeirdSubproblems
namespace OddWeirdSubproblems

inductive Anchor1155ResidualMode where
  | baseInterval
  | allLow
  | filteredLow
  | emptyWindow (corner : ℕ)

structure Anchor1155Residual where
  secondPrime : ℕ
  thirdPrime : ℕ
  seedLength : ℕ
  endpoint : ℕ
  mode : Anchor1155ResidualMode

private def anchor1155ResidualOk (p : ℕ) (data : Anchor1155Residual) : Bool :=
  let q := data.secondPrime
  let r := data.thirdPrime
  let ds := sorted1155Triple p q r
  let k := data.seedLength
  let C := data.endpoint
  match data.mode with
  | .baseInterval =>
    decide (C ≤ 1158) && filteredTripleSeedGrowthOk ds k C (fun _ => false)
  | .allLow =>
    filteredTripleSeedGrowthOk ds k C (fun _ => true)
  | .filteredLow =>
    let g := Nat.gcd (2 * (1155 * p * q * r)) (2304 * (p + 1) * (q + 1) * (r + 1))
    filteredTripleSeedGrowthOk ds k C (fun x => decide (g ∣ x ∧ ¬ 18 ∣ x))
  | .emptyWindow corner =>
    filteredTripleSeedGrowthOk ds k C (fun _ => false) &&
      rankedTailSmallExcessOk (10^21) C (1155*p*q*r)
        (2304*(p+1)*(q+1)*(r+1)) r corner

private theorem anchor1155ResidueSound {p q r s t : ℕ}
    {data : Anchor1155Residual}
    (hqEq : data.secondPrime = q) (hrEq : data.thirdPrime = r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpf : ¬ p ∣ (1155 : ℕ)) (hqf : ¬ q ∣ 1155*p) (hrf : ¬ r ∣ 1155*p*q)
    (hlo : 1151 ≤ p) (hpq : p ≤ q) (hqr : q ≤ r)
    (ht : TailFits (r+2) [(s,1),(t,1)])
    (hv : PrimeCoordinates (squarefree1155Coordinates p q r s t))
    (hsize : number (squarefree1155Coordinates p q r s t) < 10^21)
    (hodd : Odd (number (squarefree1155Coordinates p q r s t)))
    (hcheck : anchor1155ResidualOk p data = true) :
    ¬ (number (squarefree1155Coordinates p q r s t)).Weird := by
  simp only [anchor1155ResidualOk, hqEq, hrEq] at hcheck
  cases route : data.mode with
  | baseInterval =>
    simp only [route, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    exact sorted1155AllLow_notWeird hp hq hr hpf hqf hrf hlo hpq hqr ht hv hsize hodd
      hcheck.2 (Or.inl hcheck.1)
  | allLow =>
    simp only [route] at hcheck
    exact sorted1155AllLow_notWeird hp hq hr hpf hqf hrf hlo hpq hqr ht hv hsize hodd
      hcheck (Or.inr (fun _ _ _ => rfl))
  | filteredLow =>
    simp only [route] at hcheck
    exact sorted1155RestrictedLow_notWeird hp hq hr hpf hqf hrf hlo hpq hqr ht hv hsize hodd
      hcheck (Or.inl rfl)
  | emptyWindow corner =>
    simp only [route, Bool.and_eq_true] at hcheck
    exact sorted1155RestrictedLow_notWeird hp hq hr hpf hqf hrf hlo hpq hqr ht hv hsize hodd
      hcheck.1 (Or.inr ⟨corner, hcheck.2⟩)

private def residualPair (entry : Anchor1155Residual) : ℕ × ℕ :=
  (entry.secondPrime, entry.thirdPrime)

def anchor1155ResidualListOk (p : ℕ) (residual : List Anchor1155Residual) : Bool :=
  residual.all (anchor1155ResidualOk p)

def anchor1155ResidualPairs (residual : List Anchor1155Residual) : List (ℕ × ℕ) :=
  residual.map residualPair

theorem anchor1155ResidualListOk_sound {p q r s t : ℕ}
    {residual : List Anchor1155Residual}
    (hcheck : anchor1155ResidualListOk p residual = true)
    (hmem : (q,r) ∈ anchor1155ResidualPairs residual)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpf : ¬ p ∣ (1155 : ℕ)) (hqf : ¬ q ∣ 1155*p) (hrf : ¬ r ∣ 1155*p*q)
    (hlo : 1151 ≤ p) (hpq : p ≤ q) (hqr : q ≤ r)
    (ht : TailFits (r+2) [(s,1),(t,1)])
    (hv : PrimeCoordinates (squarefree1155Coordinates p q r s t))
    (hsize : number (squarefree1155Coordinates p q r s t) < 10^21)
    (hodd : Odd (number (squarefree1155Coordinates p q r s t))) :
    ¬ (number (squarefree1155Coordinates p q r s t)).Weird := by
  unfold anchor1155ResidualPairs at hmem
  obtain ⟨entry,hentry,heq⟩ := List.mem_map.mp hmem
  have heq' : entry.secondPrime = q ∧ entry.thirdPrime = r := by simpa [residualPair] using heq
  exact anchor1155ResidueSound heq'.1 heq'.2 hp hq hr hpf hqf hrf hlo hpq hqr ht hv hsize hodd
    (List.all_eq_true.mp hcheck entry hentry)

end OddWeirdSubproblems
namespace OddWeirdSubproblems

theorem squarefree1155_second_le_2293 {p q r s t : ℕ}
    (hv : PrimeCoordinates (squarefree1155Coordinates p q r s t))
    (ha : (number (squarefree1155Coordinates p q r s t)).Abundant)
    (ht : TailFits 1151 [(p,1),(q,1),(r,1),(s,1),(t,1)]) : q ≤ 2293 := by
  by_contra! hq
  obtain ⟨hp, _, _, _, _, htq⟩ := ht
  obtain ⟨_, hqgt, hqPrime, hqOdd, hqe, htr⟩ := htq
  have hqFloor : 2297 ≤ q := by
    by_contra! hlt
    exact no_prime_of_gapOk (lo := 2294) (hi := 2297) (by decide +kernel)
      (by omega) hlt hqPrime
  have htail : TailFits 2297 [(q,1),(r,1),(s,1),(t,1)] :=
    ⟨hqFloor, hqgt, hqPrime, hqOdd, hqe, htr⟩
  have hf := rankFloor_of_steps (p := 2297) (ps := [2309,2311,2333])
    (by decide +kernel) htail
  have horder : List.Forall₂ (· ≤ ·) [1151,2297,2309,2311,2333] [p,q,r,s,t] :=
    .cons hp (.cons hf.1 (.cons hf.2.1 (.cons hf.2.2.1 (.cons hf.2.2.2.1 .nil))))
  have htest := squarefree_ceiling horder (coords1155_index hv ha)
  exact (by decide : ¬ 2310 * [1151,2297,2309,2311,2333].prod <
    2304 * squarefreeSigma [1151,2297,2309,2311,2333]) htest

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def early1155Base : Coordinates := [(3,1),(5,1),(7,1),(11,1)]

private theorem early1155Floor_nonabundant {ys : Coordinates} {floors : List ℕ}
    (hf : RankFloor floors ys) (hlen : ys.length ≤ floors.length)
    (hpos : ∀ p ∈ floors, 1 < p)
    (hcap : (floors.map limitingIndex).prod *
      (early1155Base.map (fun x => index x.1 x.2)).prod ≤ 2)
    (hv : PrimeCoordinates (early1155Base ++ ys)) :
    ¬ (number (early1155Base ++ ys)).Abundant := by
  have hrat := floorIndex_upper hf hlen hpos
  have hupper : ((early1155Base ++ ys).map (fun x => index x.1 x.2)).prod ≤ 2 := by
    rw [List.map_append, List.prod_append, mul_comm]
    exact (mul_le_mul_of_nonneg_right hrat (coordinate_prod_nonneg _)).trans hcap
  rw [coordinate_index_eq, divisorSum_eq hv, ← Nat.abundancyIndex] at hupper
  exact fun ha => (Nat.abundant_iff_two_lt_abundancyIndex.mp ha).not_ge hupper

theorem anchor1155EarlyPairBounds {p q r s t : ℕ}
    (hp : 1151 ≤ p)
    (ht : TailFits 1151 [(p,1),(q,1),(r,1),(s,1),(t,1)])
    (hv : PrimeCoordinates (squarefree1155Coordinates p q r s t))
    (ha : (number (squarefree1155Coordinates p q r s t)).Abundant) :
    r < 3474 ∧ (q + 1144 < r → q < 1584) := by
  obtain ⟨_, _, _, _, _, htq⟩ := ht
  obtain ⟨hpq, _, _, _, _, htr⟩ := htq
  obtain ⟨hqr, _, _, _, _, hts⟩ := htr
  obtain ⟨hrs, _, _, _, _, htt⟩ := hts
  obtain ⟨hst, _, _, _, _, _⟩ := htt
  constructor
  · by_contra! hr
    have hf : RankFloor [1151,1153,3474,3474,3474] [(p,1),(q,1),(r,1),(s,1),(t,1)] :=
      ⟨hp,by omega,hr,by omega,by omega,trivial⟩
    exact early1155Floor_nonabundant hf (by simp)
      (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide)
      (by decide +kernel) hv ha
  · intro hgap
    by_contra! hq
    have hf : RankFloor [1151,1584,2729,2729,2729] [(p,1),(q,1),(r,1),(s,1),(t,1)] :=
      ⟨hp,hq,by omega,by omega,by omega,trivial⟩
    exact early1155Floor_nonabundant hf (by simp)
      (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide)
      (by decide +kernel) hv ha

end OddWeirdSubproblems
namespace OddWeirdSubproblems

def squarefree1155EarlyPairs (p : ℕ) : List (ℕ × ℕ) :=
  squarefree1155PrimeTable.flatMap fun (q,_,_) =>
    if p < q ∧ q < 1584 then
      squarefree1155PrimeTable.filterMap fun (r,u,v) =>
        if q < r ∧ r < 3474 ∧ (r < p + 12 ∨ q + 1144 < r) ∧
            squarefree1155PrefixOk p q r u v = true then
          some (q,r)
        else none
    else []

theorem squarefree1155EarlyPairs_complete {p q r s t : ℕ}
    (hp : 1151 ≤ p) (hpUpper : p < 1321)
    (hv : PrimeCoordinates (squarefree1155Coordinates p q r s t))
    (hab : (number (squarefree1155Coordinates p q r s t)).Abundant)
    (ht : TailFits 1151 [(p,1),(q,1),(r,1),(s,1),(t,1)])
    (houtside : r < p + 12 ∨ q + 1144 < r) :
    (q,r) ∈ squarefree1155EarlyPairs p := by
  obtain ⟨hrBound,hqOnGap⟩ := anchor1155EarlyPairBounds hp ht hv hab
  obtain ⟨_, _, _, _, _, htq⟩ := ht
  obtain ⟨hpq, _, hqPrime, hqOdd, _, htr⟩ := htq
  obtain ⟨hqr, _, hrPrime, hrOdd, _, htTail⟩ := htr
  have hqBound : q < 1584 := by
    rcases houtside with hshort | hgap
    · omega
    · exact hqOnGap hgap
  obtain ⟨q₄,q₅,hqMem,_⟩ :=
    squarefree1155PrimeTable_complete (by omega : 1151 ≤ q) (by omega : q < 3500) hqPrime hqOdd
  obtain ⟨r₄,r₅,hrMem,hrGaps⟩ :=
    squarefree1155PrimeTable_complete (by omega : 1151 ≤ r) (by omega : r < 3500) hrPrime hrOdd
  have hindex := squarefree1155PrefixOk_of_abundant hv hab htTail hrGaps
  unfold squarefree1155EarlyPairs
  refine List.mem_flatMap.mpr ⟨(q,q₄,q₅), hqMem, ?_⟩
  dsimp only
  rw [if_pos (show p < q ∧ q < 1584 from ⟨by omega,hqBound⟩)]
  refine List.mem_filterMap.mpr ⟨(r,r₄,r₅), hrMem, ?_⟩
  dsimp only
  rw [if_pos (show q < r ∧ r < 3474 ∧ (r < p + 12 ∨ q + 1144 < r) ∧
    squarefree1155PrefixOk p q r r₄ r₅ = true from ⟨by omega,hrBound,houtside,hindex⟩)]

end OddWeirdSubproblems
namespace OddWeirdSubproblems

private def earlyIntervalOk (p : ℕ) (window : Anchor1155MaskInterval) : Bool :=
  decide (p + 12 ≤ window.lower) &&
    anchor1155SeedMaskIntervalOk p window.secondPrime window.order window.lower window.upper

private def earlyIntervalHits (q r : ℕ) (window : Anchor1155MaskInterval) : Bool :=
  decide (window.secondPrime = q ∧ window.lower ≤ r ∧ r ≤ window.upper)

def squarefree1155EarlyPairsIn (p lower upper : ℕ) : List (ℕ × ℕ) :=
  squarefree1155PrimeTable.flatMap fun (q,_,_) =>
    if p < q ∧ q < 1584 then
      if lower ≤ q ∧ q < upper then
        squarefree1155PrimeTable.filterMap fun (r,u,v) =>
          if q < r ∧ r < 3474 ∧ (r < p + 12 ∨ q + 1144 < r) ∧
              squarefree1155PrefixOk p q r u v = true then some (q,r) else none
      else []
    else []

theorem squarefree1155EarlyPairsIn_complete {p q r lower upper : ℕ}
    (hmem : (q,r) ∈ squarefree1155EarlyPairs p)
    (hlo : lower ≤ q) (hhi : q < upper) :
    (q,r) ∈ squarefree1155EarlyPairsIn p lower upper := by
  unfold squarefree1155EarlyPairs at hmem
  obtain ⟨⟨second,u,v⟩,hsecond,hpair⟩ := List.mem_flatMap.mp hmem
  dsimp only at hpair
  split at hpair
  next hsecondBounds =>
    obtain ⟨⟨third,s,t⟩,hthird,hvalue⟩ := List.mem_filterMap.mp hpair
    dsimp only at hvalue
    split at hvalue
    next hvalid =>
      have hq : second = q := congrArg Prod.fst (Option.some.inj hvalue)
      subst second
      unfold squarefree1155EarlyPairsIn
      refine List.mem_flatMap.mpr ⟨(q,u,v),hsecond,?_⟩
      dsimp only
      rw [if_pos hsecondBounds, if_pos ⟨hlo,hhi⟩]
      exact List.mem_filterMap.mpr ⟨(third,s,t),hthird,by simpa [hvalid] using hvalue⟩
    next => simp at hvalue
  next => simp at hpair

def anchor1155EarlyTableOk (p lower upper : ℕ) (windows : List Anchor1155MaskInterval)
    (residual : List (ℕ × ℕ)) : Bool :=
  windows.all (earlyIntervalOk p) &&
    (squarefree1155EarlyPairsIn p lower upper).all (fun (q,r) =>
      windows.any (earlyIntervalHits q r) || decide ((q,r) ∈ residual))

theorem anchor1155EarlyTableOk_sound {p q r lower upper : ℕ}
    {windows : List Anchor1155MaskInterval} {residual : List (ℕ × ℕ)}
    (hok : anchor1155EarlyTableOk p lower upper windows residual = true)
    (hmem : (q,r) ∈ squarefree1155EarlyPairsIn p lower upper) :
    (p + 12 ≤ r ∧ anchor1155SeedMaskOk p q r = true) ∨ (q,r) ∈ residual := by
  unfold anchor1155EarlyTableOk at hok
  obtain ⟨hintervals,hpairs⟩ := Bool.and_eq_true_iff.mp hok
  have hin := List.all_eq_true.mp hpairs (q,r) hmem
  rcases Bool.or_eq_true_iff.mp hin with hhit | hr
  · obtain ⟨window,hwindow,hcase⟩ := List.any_eq_true.mp hhit
    have hm : window.secondPrime = q ∧ window.lower ≤ r ∧ r ≤ window.upper :=
      of_decide_eq_true hcase
    obtain ⟨heq,hlo,hhi⟩ := hm
    have hgood := List.all_eq_true.mp hintervals window hwindow
    unfold earlyIntervalOk at hgood
    obtain ⟨hspan,hcheck⟩ := Bool.and_eq_true_iff.mp hgood
    have hspan' : p + 12 ≤ window.lower := of_decide_eq_true hspan
    rw [heq] at hcheck
    exact Or.inl ⟨hspan'.trans hlo, anchor1155SeedMaskIntervalOk_sound hlo hhi hcheck⟩
  · exact Or.inr (of_decide_eq_true hr)

end OddWeirdSubproblems
namespace OddWeirdSubproblems

private def earlyTable1163Part1Windows : List Anchor1155MaskInterval :=
  [⟨1181,1,2355,3480⟩, ⟨1181,2,1200,2333⟩, ⟨1187,1,2361,3486⟩, ⟨1187,2,1206,2339⟩, ⟨1193,1,2367,3492⟩, ⟨1193,2,1212,2345⟩, ⟨1201,1,2375,3499⟩, ⟨1201,2,1220,2353⟩, ⟨1213,1,2387,3499⟩]

private def earlyTable1163Part1Residuals : List (ℕ × ℕ) :=
  [(1171,2333), (1171,2339), (1171,2341), (1171,2347), (1171,2351), (1171,2357), (1171,2371), (1171,2377), (1171,2381), (1171,2383), (1171,2389), (1171,2393), (1171,2399), (1171,2411), (1171,2417), (1171,2423), (1171,2437), (1171,2441), (1171,2447), (1171,2459), (1171,2467), (1171,2473), (1171,2477), (1171,2503), (1171,2521), (1171,2531), (1171,2539), (1171,2543), (1171,2549), (1171,2551), (1171,2557), (1171,2579), (1171,2591), (1171,2593), (1171,2609), (1171,2617), (1171,2621), (1171,2633), (1171,2647), (1171,2657), (1171,2659), (1171,2663), (1171,2671), (1171,2677), (1171,2683), (1171,2687), (1171,2689), (1171,2693), (1171,2699), (1171,2707), (1171,2711), (1171,2713), (1171,2719), (1171,2729), (1171,2731), (1171,2741), (1171,2749), (1171,2753), (1171,2767), (1171,2777), (1171,2789), (1171,2791), (1171,2797), (1171,2801), (1171,2803), (1171,2819), (1171,2833), (1171,2837), (1171,2843), (1171,2851), (1171,2857), (1171,2861), (1171,2879), (1171,2887), (1171,2897), (1171,2903), (1171,2909), (1171,2917), (1171,2927), (1171,2939), (1171,2953), (1171,2957), (1171,2963), (1171,2969), (1171,2971), (1171,2999), (1171,3001), (1171,3011), (1171,3019), (1171,3023), (1171,3037), (1171,3041), (1171,3049), (1171,3061), (1171,3067), (1171,3079), (1171,3083), (1171,3089), (1171,3109), (1171,3119), (1171,3121), (1171,3137), (1171,3163), (1171,3167), (1171,3169), (1171,3181), (1171,3187), (1171,3191), (1171,3203), (1171,3209), (1171,3217), (1171,3221), (1171,3229), (1171,3251), (1171,3253), (1171,3257), (1171,3259), (1171,3271), (1171,3299), (1171,3301), (1171,3307), (1171,3313), (1171,3319), (1171,3323), (1171,3329), (1171,3331), (1171,3343), (1171,3347), (1171,3359), (1171,3361), (1171,3371), (1181,2339), (1181,2341), (1181,2347), (1181,2351), (1187,2341), (1187,2347), (1187,2351), (1187,2357), (1193,2347), (1193,2351), (1193,2357), (1201,2357), (1201,2371), (1213,2371), (1213,2377), (1213,2381), (1213,2383)]

set_option maxRecDepth 8192 in
private theorem earlyTable1163Part1Ok :
    anchor1155EarlyTableOk 1163 1164 1217 earlyTable1163Part1Windows
      earlyTable1163Part1Residuals = true := by decide +kernel

private def earlyTable1163Part2Windows : List Anchor1155MaskInterval :=
  [⟨1217,1,2391,3499⟩, ⟨1223,1,2397,3499⟩, ⟨1223,2,1242,2375⟩, ⟨1229,1,2403,3499⟩, ⟨1229,2,1248,2381⟩, ⟨1231,1,2405,3499⟩, ⟨1231,2,1250,2383⟩, ⟨1237,1,2411,3499⟩, ⟨1237,2,1256,2389⟩, ⟨1249,1,2423,3499⟩, ⟨1249,2,1268,2401⟩, ⟨1259,1,2433,3499⟩, ⟨1259,2,1278,2411⟩, ⟨1277,1,2451,3499⟩, ⟨1277,2,1296,2429⟩]

private def earlyTable1163Part2Residuals : List (ℕ × ℕ) :=
  [(1217,2371), (1217,2377), (1217,2381), (1217,2383), (1217,2389), (1223,2377), (1223,2381), (1223,2383), (1223,2389), (1223,2393), (1229,2383), (1229,2389), (1229,2393), (1229,2399), (1231,2389), (1231,2393), (1231,2399), (1237,2393), (1237,2399), (1249,2411), (1249,2417), (1259,2417), (1259,2423), (1277,2437), (1277,2441), (1277,2447)]

set_option maxRecDepth 8192 in
private theorem earlyTable1163Part2Ok :
    anchor1155EarlyTableOk 1163 1217 1279 earlyTable1163Part2Windows
      earlyTable1163Part2Residuals = true := by decide +kernel

private def earlyTable1163Part3Windows : List Anchor1155MaskInterval :=
  [⟨1279,1,2453,3499⟩, ⟨1283,1,2457,3499⟩, ⟨1289,1,2463,3499⟩, ⟨1289,2,1308,2441⟩, ⟨1291,1,2465,3499⟩, ⟨1291,2,1310,2443⟩, ⟨1297,1,2471,3499⟩, ⟨1297,2,1316,2449⟩, ⟨1301,1,2475,3499⟩, ⟨1301,2,1320,2453⟩, ⟨1303,1,2477,3499⟩, ⟨1307,1,2481,3499⟩, ⟨1307,2,1326,2459⟩, ⟨1319,1,2493,3499⟩, ⟨1319,2,1338,2471⟩, ⟨1321,1,2495,3499⟩, ⟨1321,2,1340,2473⟩]

private def earlyTable1163Part3Residuals : List (ℕ × ℕ) :=
  [(1279,2437), (1279,2441), (1279,2447), (1283,2437), (1283,2441), (1283,2447), (1289,2447), (1289,2459), (1291,2447), (1291,2459), (1297,2459), (1297,2467), (1301,2459), (1301,2467), (1301,2473), (1303,2459), (1303,2467), (1303,2473), (1307,2467), (1307,2473), (1307,2477), (1319,2473), (1319,2477), (1321,2477)]

set_option maxRecDepth 8192 in
private theorem earlyTable1163Part3Ok :
    anchor1155EarlyTableOk 1163 1279 1327 earlyTable1163Part3Windows
      earlyTable1163Part3Residuals = true := by decide +kernel

private def earlyTable1163Part4Windows : List Anchor1155MaskInterval :=
  [⟨1327,1,2501,3499⟩, ⟨1327,2,1346,2479⟩, ⟨1361,1,2535,3499⟩, ⟨1367,1,2541,3499⟩, ⟨1373,1,2547,3499⟩, ⟨1373,2,1392,2525⟩, ⟨1381,1,2555,3499⟩, ⟨1381,2,1400,2533⟩, ⟨1399,1,2573,3499⟩, ⟨1399,2,1418,2551⟩, ⟨1409,1,2583,3499⟩, ⟨1409,2,1428,2561⟩, ⟨1423,1,2597,3499⟩, ⟨1427,1,2601,3499⟩, ⟨1427,2,1446,2579⟩, ⟨1429,1,2603,3499⟩, ⟨1429,2,1448,2581⟩, ⟨1433,1,2607,3499⟩, ⟨1433,2,1452,2585⟩, ⟨1439,1,2613,3499⟩, ⟨1439,2,1458,2591⟩, ⟨1447,1,2621,3499⟩, ⟨1447,2,1466,2599⟩, ⟨1451,1,2625,3499⟩, ⟨1453,1,2627,3499⟩, ⟨1459,1,2633,3499⟩, ⟨1459,2,1478,2611⟩, ⟨1471,1,2645,3499⟩, ⟨1471,2,1490,2623⟩, ⟨1481,1,2655,3499⟩, ⟨1481,2,1500,2633⟩]

private def earlyTable1163Part4Residuals : List (ℕ × ℕ) :=
  [(1361,2521), (1361,2531), (1367,2521), (1367,2531), (1367,2539), (1373,2531), (1373,2539), (1373,2543), (1381,2539), (1381,2543), (1381,2549), (1381,2551), (1399,2557), (1409,2579), (1423,2579), (1423,2591), (1423,2593), (1427,2591), (1427,2593), (1429,2591), (1429,2593), (1433,2591), (1433,2593), (1439,2593), (1439,2609), (1447,2609), (1447,2617), (1451,2609), (1451,2617), (1451,2621), (1453,2609), (1453,2617), (1453,2621), (1459,2617), (1459,2621), (1471,2633), (1481,2647)]

set_option maxRecDepth 8192 in
private theorem earlyTable1163Part4Ok :
    anchor1155EarlyTableOk 1163 1327 1483 earlyTable1163Part4Windows
      earlyTable1163Part4Residuals = true := by decide +kernel

private def earlyTable1163Part5Windows : List Anchor1155MaskInterval :=
  [⟨1483,1,2657,3499⟩, ⟨1483,2,1502,2635⟩, ⟨1487,1,2661,3499⟩, ⟨1487,2,1506,2639⟩, ⟨1489,1,2663,3499⟩, ⟨1493,1,2667,3499⟩, ⟨1499,1,2673,3499⟩, ⟨1499,2,1518,2651⟩, ⟨1511,1,2685,3499⟩, ⟨1511,2,1530,2663⟩, ⟨1523,1,2697,3499⟩, ⟨1523,2,1542,2675⟩, ⟨1531,1,2705,3499⟩, ⟨1531,2,1550,2683⟩, ⟨1543,1,2717,3499⟩, ⟨1543,2,1562,2695⟩, ⟨1549,1,2723,3499⟩, ⟨1549,2,1568,2701⟩, ⟨1553,2,1572,2705⟩, ⟨1559,2,1578,2711⟩]

private def earlyTable1163Part5Residuals : List (ℕ × ℕ) :=
  [(1483,2647), (1487,2647), (1487,2657), (1487,2659), (1489,2647), (1489,2657), (1489,2659), (1493,2647), (1493,2657), (1493,2659), (1493,2663), (1499,2657), (1499,2659), (1499,2663), (1499,2671), (1511,2671), (1511,2677), (1511,2683), (1523,2677), (1523,2683), (1523,2687), (1523,2689), (1523,2693), (1531,2687), (1531,2689), (1531,2693), (1531,2699), (1543,2699), (1543,2707), (1543,2711), (1543,2713), (1549,2707), (1549,2711), (1549,2713), (1549,2719), (1553,2707), (1553,2711), (1553,2713), (1553,2719), (1559,2713), (1559,2719)]

set_option maxRecDepth 8192 in
private theorem earlyTable1163Part5Ok :
    anchor1155EarlyTableOk 1163 1483 1584 earlyTable1163Part5Windows
      earlyTable1163Part5Residuals = true := by decide +kernel

def earlyResidualPairs1163 : List (ℕ × ℕ) :=
  earlyTable1163Part1Residuals ++ earlyTable1163Part2Residuals ++ earlyTable1163Part3Residuals ++ earlyTable1163Part4Residuals ++ earlyTable1163Part5Residuals

theorem anchor1155EarlyTablesAt1163 {q : ℕ} (hfirst : 1163 < q) (hcap : q < 1584) :
    ∃ lower upper windows residuals, lower ≤ q ∧ q < upper ∧
      anchor1155EarlyTableOk 1163 lower upper windows residuals = true ∧
      residuals ⊆ earlyResidualPairs1163 := by
  by_cases hpart1 : q < 1217
  · refine ⟨1164, 1217, earlyTable1163Part1Windows, earlyTable1163Part1Residuals, by omega, by omega, earlyTable1163Part1Ok, ?_⟩
    intro pair hpair
    simp [earlyResidualPairs1163, List.mem_append, hpair]
  by_cases hpart2 : q < 1279
  · refine ⟨1217, 1279, earlyTable1163Part2Windows, earlyTable1163Part2Residuals, by omega, by omega, earlyTable1163Part2Ok, ?_⟩
    intro pair hpair
    simp [earlyResidualPairs1163, List.mem_append, hpair]
  by_cases hpart3 : q < 1327
  · refine ⟨1279, 1327, earlyTable1163Part3Windows, earlyTable1163Part3Residuals, by omega, by omega, earlyTable1163Part3Ok, ?_⟩
    intro pair hpair
    simp [earlyResidualPairs1163, List.mem_append, hpair]
  by_cases hpart4 : q < 1483
  · refine ⟨1327, 1483, earlyTable1163Part4Windows, earlyTable1163Part4Residuals, by omega, by omega, earlyTable1163Part4Ok, ?_⟩
    intro pair hpair
    simp [earlyResidualPairs1163, List.mem_append, hpair]
  refine ⟨1483, 1584, earlyTable1163Part5Windows, earlyTable1163Part5Residuals, by omega, by omega, earlyTable1163Part5Ok, ?_⟩
  intro pair hpair
  simp [earlyResidualPairs1163, List.mem_append, hpair]


end OddWeirdSubproblems
namespace OddWeirdSubproblems

private def earlyResidual1163Group1 : List Anchor1155Residual :=
  [⟨1171,2333,21,3488,(.emptyWindow 4355)⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group1Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group1 = true := by
  decide +kernel

private def earlyResidual1163Group2 : List Anchor1155Residual :=
  [⟨1171,2339,21,3492,.filteredLow⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group2Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group2 = true := by
  decide +kernel

private def earlyResidual1163Group3 : List Anchor1155Residual :=
  [⟨1171,2341,21,3492,.allLow⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group3Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group3 = true := by
  decide +kernel

private def earlyResidual1163Group4 : List Anchor1155Residual :=
  [⟨1171,2347,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group4Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group4 = true := by
  decide +kernel

private def earlyResidual1163Group5 : List Anchor1155Residual :=
  [⟨1171,2351,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group5Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group5 = true := by
  decide +kernel

private def earlyResidual1163Group6 : List Anchor1155Residual :=
  [⟨1171,2357,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group6Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group6 = true := by
  decide +kernel

private def earlyResidual1163Group7 : List Anchor1155Residual :=
  [⟨1171,2371,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group7Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group7 = true := by
  decide +kernel

private def earlyResidual1163Group8 : List Anchor1155Residual :=
  [⟨1171,2377,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group8Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group8 = true := by
  decide +kernel

private def earlyResidual1163Group9 : List Anchor1155Residual :=
  [⟨1171,2381,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group9Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group9 = true := by
  decide +kernel

private def earlyResidual1163Group10 : List Anchor1155Residual :=
  [⟨1171,2383,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group10Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group10 = true := by
  decide +kernel

private def earlyResidual1163Group11 : List Anchor1155Residual :=
  [⟨1171,2389,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group11Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group11 = true := by
  decide +kernel

private def earlyResidual1163Group12 : List Anchor1155Residual :=
  [⟨1171,2393,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group12Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group12 = true := by
  decide +kernel

private def earlyResidual1163Group13 : List Anchor1155Residual :=
  [⟨1171,2399,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group13Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group13 = true := by
  decide +kernel

private def earlyResidual1163Group14 : List Anchor1155Residual :=
  [⟨1171,2411,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group14Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group14 = true := by
  decide +kernel

private def earlyResidual1163Group15 : List Anchor1155Residual :=
  [⟨1171,2417,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group15Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group15 = true := by
  decide +kernel

private def earlyResidual1163Group16 : List Anchor1155Residual :=
  [⟨1171,2423,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group16Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group16 = true := by
  decide +kernel

private def earlyResidual1163Group17 : List Anchor1155Residual :=
  [⟨1171,2437,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group17Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group17 = true := by
  decide +kernel

private def earlyResidual1163Group18 : List Anchor1155Residual :=
  [⟨1171,2441,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group18Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group18 = true := by
  decide +kernel

private def earlyResidual1163Group19 : List Anchor1155Residual :=
  [⟨1171,2447,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group19Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group19 = true := by
  decide +kernel

private def earlyResidual1163Group20 : List Anchor1155Residual :=
  [⟨1171,2459,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group20Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group20 = true := by
  decide +kernel

private def earlyResidual1163Group21 : List Anchor1155Residual :=
  [⟨1171,2467,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group21Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group21 = true := by
  decide +kernel

private def earlyResidual1163Group22 : List Anchor1155Residual :=
  [⟨1171,2473,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group22Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group22 = true := by
  decide +kernel

private def earlyResidual1163Group23 : List Anchor1155Residual :=
  [⟨1171,2477,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group23Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group23 = true := by
  decide +kernel

private def earlyResidual1163Group24 : List Anchor1155Residual :=
  [⟨1171,2503,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group24Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group24 = true := by
  decide +kernel

private def earlyResidual1163Group25 : List Anchor1155Residual :=
  [⟨1171,2521,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group25Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group25 = true := by
  decide +kernel

private def earlyResidual1163Group26 : List Anchor1155Residual :=
  [⟨1171,2531,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group26Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group26 = true := by
  decide +kernel

private def earlyResidual1163Group27 : List Anchor1155Residual :=
  [⟨1171,2539,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group27Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group27 = true := by
  decide +kernel

private def earlyResidual1163Group28 : List Anchor1155Residual :=
  [⟨1171,2543,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group28Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group28 = true := by
  decide +kernel

private def earlyResidual1163Group29 : List Anchor1155Residual :=
  [⟨1171,2549,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group29Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group29 = true := by
  decide +kernel

private def earlyResidual1163Group30 : List Anchor1155Residual :=
  [⟨1171,2551,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group30Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group30 = true := by
  decide +kernel

private def earlyResidual1163Group31 : List Anchor1155Residual :=
  [⟨1171,2557,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group31Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group31 = true := by
  decide +kernel

private def earlyResidual1163Group32 : List Anchor1155Residual :=
  [⟨1171,2579,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group32Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group32 = true := by
  decide +kernel

private def earlyResidual1163Group33 : List Anchor1155Residual :=
  [⟨1171,2591,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group33Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group33 = true := by
  decide +kernel

private def earlyResidual1163Group34 : List Anchor1155Residual :=
  [⟨1171,2593,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group34Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group34 = true := by
  decide +kernel

private def earlyResidual1163Group35 : List Anchor1155Residual :=
  [⟨1171,2609,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group35Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group35 = true := by
  decide +kernel

private def earlyResidual1163Group36 : List Anchor1155Residual :=
  [⟨1171,2617,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group36Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group36 = true := by
  decide +kernel

private def earlyResidual1163Group37 : List Anchor1155Residual :=
  [⟨1171,2621,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group37Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group37 = true := by
  decide +kernel

private def earlyResidual1163Group38 : List Anchor1155Residual :=
  [⟨1171,2633,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group38Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group38 = true := by
  decide +kernel

private def earlyResidual1163Group39 : List Anchor1155Residual :=
  [⟨1171,2647,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group39Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group39 = true := by
  decide +kernel

private def earlyResidual1163Group40 : List Anchor1155Residual :=
  [⟨1171,2657,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group40Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group40 = true := by
  decide +kernel

private def earlyResidual1163Group41 : List Anchor1155Residual :=
  [⟨1171,2659,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group41Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group41 = true := by
  decide +kernel

private def earlyResidual1163Group42 : List Anchor1155Residual :=
  [⟨1171,2663,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group42Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group42 = true := by
  decide +kernel

private def earlyResidual1163Group43 : List Anchor1155Residual :=
  [⟨1171,2671,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group43Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group43 = true := by
  decide +kernel

private def earlyResidual1163Group44 : List Anchor1155Residual :=
  [⟨1171,2677,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group44Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group44 = true := by
  decide +kernel

private def earlyResidual1163Group45 : List Anchor1155Residual :=
  [⟨1171,2683,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group45Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group45 = true := by
  decide +kernel

private def earlyResidual1163Group46 : List Anchor1155Residual :=
  [⟨1171,2687,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group46Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group46 = true := by
  decide +kernel

private def earlyResidual1163Group47 : List Anchor1155Residual :=
  [⟨1171,2689,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group47Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group47 = true := by
  decide +kernel

private def earlyResidual1163Group48 : List Anchor1155Residual :=
  [⟨1171,2693,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group48Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group48 = true := by
  decide +kernel

private def earlyResidual1163Group49 : List Anchor1155Residual :=
  [⟨1171,2699,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group49Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group49 = true := by
  decide +kernel

private def earlyResidual1163Group50 : List Anchor1155Residual :=
  [⟨1171,2707,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group50Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group50 = true := by
  decide +kernel

private def earlyResidual1163Group51 : List Anchor1155Residual :=
  [⟨1171,2711,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group51Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group51 = true := by
  decide +kernel

private def earlyResidual1163Group52 : List Anchor1155Residual :=
  [⟨1171,2713,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group52Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group52 = true := by
  decide +kernel

private def earlyResidual1163Group53 : List Anchor1155Residual :=
  [⟨1171,2719,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group53Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group53 = true := by
  decide +kernel

private def earlyResidual1163Group54 : List Anchor1155Residual :=
  [⟨1171,2729,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group54Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group54 = true := by
  decide +kernel

private def earlyResidual1163Group55 : List Anchor1155Residual :=
  [⟨1171,2731,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group55Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group55 = true := by
  decide +kernel

private def earlyResidual1163Group56 : List Anchor1155Residual :=
  [⟨1171,2741,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group56Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group56 = true := by
  decide +kernel

private def earlyResidual1163Group57 : List Anchor1155Residual :=
  [⟨1171,2749,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group57Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group57 = true := by
  decide +kernel

private def earlyResidual1163Group58 : List Anchor1155Residual :=
  [⟨1171,2753,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group58Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group58 = true := by
  decide +kernel

private def earlyResidual1163Group59 : List Anchor1155Residual :=
  [⟨1171,2767,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group59Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group59 = true := by
  decide +kernel

private def earlyResidual1163Group60 : List Anchor1155Residual :=
  [⟨1171,2777,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group60Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group60 = true := by
  decide +kernel

private def earlyResidual1163Group61 : List Anchor1155Residual :=
  [⟨1171,2789,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group61Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group61 = true := by
  decide +kernel

private def earlyResidual1163Group62 : List Anchor1155Residual :=
  [⟨1171,2791,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group62Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group62 = true := by
  decide +kernel

private def earlyResidual1163Group63 : List Anchor1155Residual :=
  [⟨1171,2797,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group63Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group63 = true := by
  decide +kernel

private def earlyResidual1163Group64 : List Anchor1155Residual :=
  [⟨1171,2801,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group64Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group64 = true := by
  decide +kernel

private def earlyResidual1163Group65 : List Anchor1155Residual :=
  [⟨1171,2803,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group65Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group65 = true := by
  decide +kernel

private def earlyResidual1163Group66 : List Anchor1155Residual :=
  [⟨1171,2819,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group66Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group66 = true := by
  decide +kernel

private def earlyResidual1163Group67 : List Anchor1155Residual :=
  [⟨1171,2833,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group67Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group67 = true := by
  decide +kernel

private def earlyResidual1163Group68 : List Anchor1155Residual :=
  [⟨1171,2837,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group68Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group68 = true := by
  decide +kernel

private def earlyResidual1163Group69 : List Anchor1155Residual :=
  [⟨1171,2843,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group69Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group69 = true := by
  decide +kernel

private def earlyResidual1163Group70 : List Anchor1155Residual :=
  [⟨1171,2851,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group70Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group70 = true := by
  decide +kernel

private def earlyResidual1163Group71 : List Anchor1155Residual :=
  [⟨1171,2857,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group71Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group71 = true := by
  decide +kernel

private def earlyResidual1163Group72 : List Anchor1155Residual :=
  [⟨1171,2861,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group72Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group72 = true := by
  decide +kernel

private def earlyResidual1163Group73 : List Anchor1155Residual :=
  [⟨1171,2879,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group73Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group73 = true := by
  decide +kernel

private def earlyResidual1163Group74 : List Anchor1155Residual :=
  [⟨1171,2887,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group74Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group74 = true := by
  decide +kernel

private def earlyResidual1163Group75 : List Anchor1155Residual :=
  [⟨1171,2897,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group75Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group75 = true := by
  decide +kernel

private def earlyResidual1163Group76 : List Anchor1155Residual :=
  [⟨1171,2903,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group76Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group76 = true := by
  decide +kernel

private def earlyResidual1163Group77 : List Anchor1155Residual :=
  [⟨1171,2909,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group77Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group77 = true := by
  decide +kernel

private def earlyResidual1163Group78 : List Anchor1155Residual :=
  [⟨1171,2917,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group78Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group78 = true := by
  decide +kernel

private def earlyResidual1163Group79 : List Anchor1155Residual :=
  [⟨1171,2927,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group79Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group79 = true := by
  decide +kernel

private def earlyResidual1163Group80 : List Anchor1155Residual :=
  [⟨1171,2939,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group80Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group80 = true := by
  decide +kernel

private def earlyResidual1163Group81 : List Anchor1155Residual :=
  [⟨1171,2953,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group81Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group81 = true := by
  decide +kernel

private def earlyResidual1163Group82 : List Anchor1155Residual :=
  [⟨1171,2957,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group82Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group82 = true := by
  decide +kernel

private def earlyResidual1163Group83 : List Anchor1155Residual :=
  [⟨1171,2963,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group83Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group83 = true := by
  decide +kernel

private def earlyResidual1163Group84 : List Anchor1155Residual :=
  [⟨1171,2969,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group84Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group84 = true := by
  decide +kernel

private def earlyResidual1163Group85 : List Anchor1155Residual :=
  [⟨1171,2971,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group85Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group85 = true := by
  decide +kernel

private def earlyResidual1163Group86 : List Anchor1155Residual :=
  [⟨1171,2999,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group86Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group86 = true := by
  decide +kernel

private def earlyResidual1163Group87 : List Anchor1155Residual :=
  [⟨1171,3001,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group87Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group87 = true := by
  decide +kernel

private def earlyResidual1163Group88 : List Anchor1155Residual :=
  [⟨1171,3011,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group88Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group88 = true := by
  decide +kernel

private def earlyResidual1163Group89 : List Anchor1155Residual :=
  [⟨1171,3019,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group89Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group89 = true := by
  decide +kernel

private def earlyResidual1163Group90 : List Anchor1155Residual :=
  [⟨1171,3023,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group90Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group90 = true := by
  decide +kernel

private def earlyResidual1163Group91 : List Anchor1155Residual :=
  [⟨1171,3037,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group91Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group91 = true := by
  decide +kernel

private def earlyResidual1163Group92 : List Anchor1155Residual :=
  [⟨1171,3041,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group92Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group92 = true := by
  decide +kernel

private def earlyResidual1163Group93 : List Anchor1155Residual :=
  [⟨1171,3049,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group93Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group93 = true := by
  decide +kernel

private def earlyResidual1163Group94 : List Anchor1155Residual :=
  [⟨1171,3061,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group94Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group94 = true := by
  decide +kernel

private def earlyResidual1163Group95 : List Anchor1155Residual :=
  [⟨1171,3067,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group95Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group95 = true := by
  decide +kernel

private def earlyResidual1163Group96 : List Anchor1155Residual :=
  [⟨1171,3079,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group96Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group96 = true := by
  decide +kernel

private def earlyResidual1163Group97 : List Anchor1155Residual :=
  [⟨1171,3083,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group97Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group97 = true := by
  decide +kernel

private def earlyResidual1163Group98 : List Anchor1155Residual :=
  [⟨1171,3089,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group98Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group98 = true := by
  decide +kernel

private def earlyResidual1163Group99 : List Anchor1155Residual :=
  [⟨1171,3109,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group99Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group99 = true := by
  decide +kernel

private def earlyResidual1163Group100 : List Anchor1155Residual :=
  [⟨1171,3119,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group100Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group100 = true := by
  decide +kernel

private def earlyResidual1163Group101 : List Anchor1155Residual :=
  [⟨1171,3121,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group101Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group101 = true := by
  decide +kernel

private def earlyResidual1163Group102 : List Anchor1155Residual :=
  [⟨1171,3137,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group102Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group102 = true := by
  decide +kernel

private def earlyResidual1163Group103 : List Anchor1155Residual :=
  [⟨1171,3163,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group103Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group103 = true := by
  decide +kernel

private def earlyResidual1163Group104 : List Anchor1155Residual :=
  [⟨1171,3167,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group104Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group104 = true := by
  decide +kernel

private def earlyResidual1163Group105 : List Anchor1155Residual :=
  [⟨1171,3169,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group105Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group105 = true := by
  decide +kernel

private def earlyResidual1163Group106 : List Anchor1155Residual :=
  [⟨1171,3181,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group106Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group106 = true := by
  decide +kernel

private def earlyResidual1163Group107 : List Anchor1155Residual :=
  [⟨1171,3187,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group107Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group107 = true := by
  decide +kernel

private def earlyResidual1163Group108 : List Anchor1155Residual :=
  [⟨1171,3191,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group108Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group108 = true := by
  decide +kernel

private def earlyResidual1163Group109 : List Anchor1155Residual :=
  [⟨1171,3203,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group109Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group109 = true := by
  decide +kernel

private def earlyResidual1163Group110 : List Anchor1155Residual :=
  [⟨1171,3209,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group110Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group110 = true := by
  decide +kernel

private def earlyResidual1163Group111 : List Anchor1155Residual :=
  [⟨1171,3217,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group111Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group111 = true := by
  decide +kernel

private def earlyResidual1163Group112 : List Anchor1155Residual :=
  [⟨1171,3221,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group112Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group112 = true := by
  decide +kernel

private def earlyResidual1163Group113 : List Anchor1155Residual :=
  [⟨1171,3229,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group113Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group113 = true := by
  decide +kernel

private def earlyResidual1163Group114 : List Anchor1155Residual :=
  [⟨1171,3251,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group114Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group114 = true := by
  decide +kernel

private def earlyResidual1163Group115 : List Anchor1155Residual :=
  [⟨1171,3253,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group115Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group115 = true := by
  decide +kernel

private def earlyResidual1163Group116 : List Anchor1155Residual :=
  [⟨1171,3257,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group116Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group116 = true := by
  decide +kernel

private def earlyResidual1163Group117 : List Anchor1155Residual :=
  [⟨1171,3259,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group117Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group117 = true := by
  decide +kernel

private def earlyResidual1163Group118 : List Anchor1155Residual :=
  [⟨1171,3271,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group118Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group118 = true := by
  decide +kernel

private def earlyResidual1163Group119 : List Anchor1155Residual :=
  [⟨1171,3299,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group119Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group119 = true := by
  decide +kernel

private def earlyResidual1163Group120 : List Anchor1155Residual :=
  [⟨1171,3301,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group120Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group120 = true := by
  decide +kernel

private def earlyResidual1163Group121 : List Anchor1155Residual :=
  [⟨1171,3307,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group121Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group121 = true := by
  decide +kernel

private def earlyResidual1163Group122 : List Anchor1155Residual :=
  [⟨1171,3313,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group122Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group122 = true := by
  decide +kernel

private def earlyResidual1163Group123 : List Anchor1155Residual :=
  [⟨1171,3319,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group123Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group123 = true := by
  decide +kernel

private def earlyResidual1163Group124 : List Anchor1155Residual :=
  [⟨1171,3323,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group124Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group124 = true := by
  decide +kernel

private def earlyResidual1163Group125 : List Anchor1155Residual :=
  [⟨1171,3329,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group125Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group125 = true := by
  decide +kernel

private def earlyResidual1163Group126 : List Anchor1155Residual :=
  [⟨1171,3331,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group126Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group126 = true := by
  decide +kernel

private def earlyResidual1163Group127 : List Anchor1155Residual :=
  [⟨1171,3343,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group127Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group127 = true := by
  decide +kernel

private def earlyResidual1163Group128 : List Anchor1155Residual :=
  [⟨1171,3347,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group128Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group128 = true := by
  decide +kernel

private def earlyResidual1163Group129 : List Anchor1155Residual :=
  [⟨1171,3359,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group129Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group129 = true := by
  decide +kernel

private def earlyResidual1163Group130 : List Anchor1155Residual :=
  [⟨1171,3361,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group130Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group130 = true := by
  decide +kernel

private def earlyResidual1163Group131 : List Anchor1155Residual :=
  [⟨1171,3371,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group131Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group131 = true := by
  decide +kernel

private def earlyResidual1163Group132 : List Anchor1155Residual :=
  [⟨1181,2339,21,3492,.allLow⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group132Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group132 = true := by
  decide +kernel

private def earlyResidual1163Group133 : List Anchor1155Residual :=
  [⟨1181,2341,21,3492,.allLow⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group133Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group133 = true := by
  decide +kernel

private def earlyResidual1163Group134 : List Anchor1155Residual :=
  [⟨1181,2347,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group134Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group134 = true := by
  decide +kernel

private def earlyResidual1163Group135 : List Anchor1155Residual :=
  [⟨1181,2351,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group135Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group135 = true := by
  decide +kernel

private def earlyResidual1163Group136 : List Anchor1155Residual :=
  [⟨1187,2341,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group136Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group136 = true := by
  decide +kernel

private def earlyResidual1163Group137 : List Anchor1155Residual :=
  [⟨1187,2347,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group137Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group137 = true := by
  decide +kernel

private def earlyResidual1163Group138 : List Anchor1155Residual :=
  [⟨1187,2351,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group138Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group138 = true := by
  decide +kernel

private def earlyResidual1163Group139 : List Anchor1155Residual :=
  [⟨1187,2357,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group139Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group139 = true := by
  decide +kernel

private def earlyResidual1163Group140 : List Anchor1155Residual :=
  [⟨1193,2347,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group140Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group140 = true := by
  decide +kernel

private def earlyResidual1163Group141 : List Anchor1155Residual :=
  [⟨1193,2351,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group141Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group141 = true := by
  decide +kernel

private def earlyResidual1163Group142 : List Anchor1155Residual :=
  [⟨1193,2357,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group142Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group142 = true := by
  decide +kernel

private def earlyResidual1163Group143 : List Anchor1155Residual :=
  [⟨1201,2357,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group143Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group143 = true := by
  decide +kernel

private def earlyResidual1163Group144 : List Anchor1155Residual :=
  [⟨1201,2371,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group144Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group144 = true := by
  decide +kernel

private def earlyResidual1163Group145 : List Anchor1155Residual :=
  [⟨1213,2371,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group145Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group145 = true := by
  decide +kernel

private def earlyResidual1163Group146 : List Anchor1155Residual :=
  [⟨1213,2377,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group146Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group146 = true := by
  decide +kernel

private def earlyResidual1163Group147 : List Anchor1155Residual :=
  [⟨1213,2381,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group147Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group147 = true := by
  decide +kernel

private def earlyResidual1163Group148 : List Anchor1155Residual :=
  [⟨1213,2383,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group148Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group148 = true := by
  decide +kernel

private def earlyResidual1163Group149 : List Anchor1155Residual :=
  [⟨1217,2371,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group149Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group149 = true := by
  decide +kernel

private def earlyResidual1163Group150 : List Anchor1155Residual :=
  [⟨1217,2377,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group150Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group150 = true := by
  decide +kernel

private def earlyResidual1163Group151 : List Anchor1155Residual :=
  [⟨1217,2381,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group151Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group151 = true := by
  decide +kernel

private def earlyResidual1163Group152 : List Anchor1155Residual :=
  [⟨1217,2383,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group152Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group152 = true := by
  decide +kernel

private def earlyResidual1163Group153 : List Anchor1155Residual :=
  [⟨1217,2389,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group153Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group153 = true := by
  decide +kernel

private def earlyResidual1163Group154 : List Anchor1155Residual :=
  [⟨1223,2377,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group154Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group154 = true := by
  decide +kernel

private def earlyResidual1163Group155 : List Anchor1155Residual :=
  [⟨1223,2381,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group155Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group155 = true := by
  decide +kernel

private def earlyResidual1163Group156 : List Anchor1155Residual :=
  [⟨1223,2383,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group156Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group156 = true := by
  decide +kernel

private def earlyResidual1163Group157 : List Anchor1155Residual :=
  [⟨1223,2389,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group157Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group157 = true := by
  decide +kernel

private def earlyResidual1163Group158 : List Anchor1155Residual :=
  [⟨1223,2393,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group158Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group158 = true := by
  decide +kernel

private def earlyResidual1163Group159 : List Anchor1155Residual :=
  [⟨1229,2383,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group159Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group159 = true := by
  decide +kernel

private def earlyResidual1163Group160 : List Anchor1155Residual :=
  [⟨1229,2389,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group160Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group160 = true := by
  decide +kernel

private def earlyResidual1163Group161 : List Anchor1155Residual :=
  [⟨1229,2393,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group161Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group161 = true := by
  decide +kernel

private def earlyResidual1163Group162 : List Anchor1155Residual :=
  [⟨1229,2399,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group162Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group162 = true := by
  decide +kernel

private def earlyResidual1163Group163 : List Anchor1155Residual :=
  [⟨1231,2389,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group163Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group163 = true := by
  decide +kernel

private def earlyResidual1163Group164 : List Anchor1155Residual :=
  [⟨1231,2393,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group164Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group164 = true := by
  decide +kernel

private def earlyResidual1163Group165 : List Anchor1155Residual :=
  [⟨1231,2399,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group165Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group165 = true := by
  decide +kernel

private def earlyResidual1163Group166 : List Anchor1155Residual :=
  [⟨1237,2393,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group166Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group166 = true := by
  decide +kernel

private def earlyResidual1163Group167 : List Anchor1155Residual :=
  [⟨1237,2399,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group167Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group167 = true := by
  decide +kernel

private def earlyResidual1163Group168 : List Anchor1155Residual :=
  [⟨1249,2411,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group168Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group168 = true := by
  decide +kernel

private def earlyResidual1163Group169 : List Anchor1155Residual :=
  [⟨1249,2417,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group169Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group169 = true := by
  decide +kernel

private def earlyResidual1163Group170 : List Anchor1155Residual :=
  [⟨1259,2417,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group170Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group170 = true := by
  decide +kernel

private def earlyResidual1163Group171 : List Anchor1155Residual :=
  [⟨1259,2423,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group171Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group171 = true := by
  decide +kernel

private def earlyResidual1163Group172 : List Anchor1155Residual :=
  [⟨1277,2437,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group172Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group172 = true := by
  decide +kernel

private def earlyResidual1163Group173 : List Anchor1155Residual :=
  [⟨1277,2441,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group173Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group173 = true := by
  decide +kernel

private def earlyResidual1163Group174 : List Anchor1155Residual :=
  [⟨1277,2447,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group174Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group174 = true := by
  decide +kernel

private def earlyResidual1163Group175 : List Anchor1155Residual :=
  [⟨1279,2437,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group175Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group175 = true := by
  decide +kernel

private def earlyResidual1163Group176 : List Anchor1155Residual :=
  [⟨1279,2441,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group176Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group176 = true := by
  decide +kernel

private def earlyResidual1163Group177 : List Anchor1155Residual :=
  [⟨1279,2447,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group177Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group177 = true := by
  decide +kernel

private def earlyResidual1163Group178 : List Anchor1155Residual :=
  [⟨1283,2437,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group178Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group178 = true := by
  decide +kernel

private def earlyResidual1163Group179 : List Anchor1155Residual :=
  [⟨1283,2441,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group179Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group179 = true := by
  decide +kernel

private def earlyResidual1163Group180 : List Anchor1155Residual :=
  [⟨1283,2447,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group180Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group180 = true := by
  decide +kernel

private def earlyResidual1163Group181 : List Anchor1155Residual :=
  [⟨1289,2447,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group181Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group181 = true := by
  decide +kernel

private def earlyResidual1163Group182 : List Anchor1155Residual :=
  [⟨1289,2459,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group182Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group182 = true := by
  decide +kernel

private def earlyResidual1163Group183 : List Anchor1155Residual :=
  [⟨1291,2447,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group183Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group183 = true := by
  decide +kernel

private def earlyResidual1163Group184 : List Anchor1155Residual :=
  [⟨1291,2459,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group184Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group184 = true := by
  decide +kernel

private def earlyResidual1163Group185 : List Anchor1155Residual :=
  [⟨1297,2459,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group185Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group185 = true := by
  decide +kernel

private def earlyResidual1163Group186 : List Anchor1155Residual :=
  [⟨1297,2467,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group186Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group186 = true := by
  decide +kernel

private def earlyResidual1163Group187 : List Anchor1155Residual :=
  [⟨1301,2459,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group187Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group187 = true := by
  decide +kernel

private def earlyResidual1163Group188 : List Anchor1155Residual :=
  [⟨1301,2467,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group188Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group188 = true := by
  decide +kernel

private def earlyResidual1163Group189 : List Anchor1155Residual :=
  [⟨1301,2473,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group189Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group189 = true := by
  decide +kernel

private def earlyResidual1163Group190 : List Anchor1155Residual :=
  [⟨1303,2459,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group190Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group190 = true := by
  decide +kernel

private def earlyResidual1163Group191 : List Anchor1155Residual :=
  [⟨1303,2467,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group191Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group191 = true := by
  decide +kernel

private def earlyResidual1163Group192 : List Anchor1155Residual :=
  [⟨1303,2473,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group192Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group192 = true := by
  decide +kernel

private def earlyResidual1163Group193 : List Anchor1155Residual :=
  [⟨1307,2467,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group193Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group193 = true := by
  decide +kernel

private def earlyResidual1163Group194 : List Anchor1155Residual :=
  [⟨1307,2473,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group194Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group194 = true := by
  decide +kernel

private def earlyResidual1163Group195 : List Anchor1155Residual :=
  [⟨1307,2477,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group195Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group195 = true := by
  decide +kernel

private def earlyResidual1163Group196 : List Anchor1155Residual :=
  [⟨1319,2473,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group196Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group196 = true := by
  decide +kernel

private def earlyResidual1163Group197 : List Anchor1155Residual :=
  [⟨1319,2477,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group197Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group197 = true := by
  decide +kernel

private def earlyResidual1163Group198 : List Anchor1155Residual :=
  [⟨1321,2477,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group198Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group198 = true := by
  decide +kernel

private def earlyResidual1163Group199 : List Anchor1155Residual :=
  [⟨1361,2521,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group199Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group199 = true := by
  decide +kernel

private def earlyResidual1163Group200 : List Anchor1155Residual :=
  [⟨1361,2531,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group200Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group200 = true := by
  decide +kernel

private def earlyResidual1163Group201 : List Anchor1155Residual :=
  [⟨1367,2521,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group201Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group201 = true := by
  decide +kernel

private def earlyResidual1163Group202 : List Anchor1155Residual :=
  [⟨1367,2531,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group202Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group202 = true := by
  decide +kernel

private def earlyResidual1163Group203 : List Anchor1155Residual :=
  [⟨1367,2539,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group203Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group203 = true := by
  decide +kernel

private def earlyResidual1163Group204 : List Anchor1155Residual :=
  [⟨1373,2531,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group204Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group204 = true := by
  decide +kernel

private def earlyResidual1163Group205 : List Anchor1155Residual :=
  [⟨1373,2539,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group205Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group205 = true := by
  decide +kernel

private def earlyResidual1163Group206 : List Anchor1155Residual :=
  [⟨1373,2543,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group206Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group206 = true := by
  decide +kernel

private def earlyResidual1163Group207 : List Anchor1155Residual :=
  [⟨1381,2539,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group207Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group207 = true := by
  decide +kernel

private def earlyResidual1163Group208 : List Anchor1155Residual :=
  [⟨1381,2543,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group208Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group208 = true := by
  decide +kernel

private def earlyResidual1163Group209 : List Anchor1155Residual :=
  [⟨1381,2549,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group209Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group209 = true := by
  decide +kernel

private def earlyResidual1163Group210 : List Anchor1155Residual :=
  [⟨1381,2551,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group210Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group210 = true := by
  decide +kernel

private def earlyResidual1163Group211 : List Anchor1155Residual :=
  [⟨1399,2557,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group211Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group211 = true := by
  decide +kernel

private def earlyResidual1163Group212 : List Anchor1155Residual :=
  [⟨1409,2579,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group212Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group212 = true := by
  decide +kernel

private def earlyResidual1163Group213 : List Anchor1155Residual :=
  [⟨1423,2579,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group213Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group213 = true := by
  decide +kernel

private def earlyResidual1163Group214 : List Anchor1155Residual :=
  [⟨1423,2591,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group214Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group214 = true := by
  decide +kernel

private def earlyResidual1163Group215 : List Anchor1155Residual :=
  [⟨1423,2593,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group215Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group215 = true := by
  decide +kernel

private def earlyResidual1163Group216 : List Anchor1155Residual :=
  [⟨1427,2591,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group216Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group216 = true := by
  decide +kernel

private def earlyResidual1163Group217 : List Anchor1155Residual :=
  [⟨1427,2593,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group217Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group217 = true := by
  decide +kernel

private def earlyResidual1163Group218 : List Anchor1155Residual :=
  [⟨1429,2591,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group218Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group218 = true := by
  decide +kernel

private def earlyResidual1163Group219 : List Anchor1155Residual :=
  [⟨1429,2593,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group219Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group219 = true := by
  decide +kernel

private def earlyResidual1163Group220 : List Anchor1155Residual :=
  [⟨1433,2591,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group220Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group220 = true := by
  decide +kernel

private def earlyResidual1163Group221 : List Anchor1155Residual :=
  [⟨1433,2593,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group221Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group221 = true := by
  decide +kernel

private def earlyResidual1163Group222 : List Anchor1155Residual :=
  [⟨1439,2593,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group222Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group222 = true := by
  decide +kernel

private def earlyResidual1163Group223 : List Anchor1155Residual :=
  [⟨1439,2609,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group223Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group223 = true := by
  decide +kernel

private def earlyResidual1163Group224 : List Anchor1155Residual :=
  [⟨1447,2609,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group224Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group224 = true := by
  decide +kernel

private def earlyResidual1163Group225 : List Anchor1155Residual :=
  [⟨1447,2617,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group225Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group225 = true := by
  decide +kernel

private def earlyResidual1163Group226 : List Anchor1155Residual :=
  [⟨1451,2609,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group226Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group226 = true := by
  decide +kernel

private def earlyResidual1163Group227 : List Anchor1155Residual :=
  [⟨1451,2617,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group227Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group227 = true := by
  decide +kernel

private def earlyResidual1163Group228 : List Anchor1155Residual :=
  [⟨1451,2621,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group228Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group228 = true := by
  decide +kernel

private def earlyResidual1163Group229 : List Anchor1155Residual :=
  [⟨1453,2609,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group229Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group229 = true := by
  decide +kernel

private def earlyResidual1163Group230 : List Anchor1155Residual :=
  [⟨1453,2617,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group230Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group230 = true := by
  decide +kernel

private def earlyResidual1163Group231 : List Anchor1155Residual :=
  [⟨1453,2621,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group231Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group231 = true := by
  decide +kernel

private def earlyResidual1163Group232 : List Anchor1155Residual :=
  [⟨1459,2617,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group232Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group232 = true := by
  decide +kernel

private def earlyResidual1163Group233 : List Anchor1155Residual :=
  [⟨1459,2621,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group233Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group233 = true := by
  decide +kernel

private def earlyResidual1163Group234 : List Anchor1155Residual :=
  [⟨1471,2633,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group234Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group234 = true := by
  decide +kernel

private def earlyResidual1163Group235 : List Anchor1155Residual :=
  [⟨1481,2647,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group235Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group235 = true := by
  decide +kernel

private def earlyResidual1163Group236 : List Anchor1155Residual :=
  [⟨1483,2647,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group236Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group236 = true := by
  decide +kernel

private def earlyResidual1163Group237 : List Anchor1155Residual :=
  [⟨1487,2647,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group237Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group237 = true := by
  decide +kernel

private def earlyResidual1163Group238 : List Anchor1155Residual :=
  [⟨1487,2657,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group238Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group238 = true := by
  decide +kernel

private def earlyResidual1163Group239 : List Anchor1155Residual :=
  [⟨1487,2659,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group239Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group239 = true := by
  decide +kernel

private def earlyResidual1163Group240 : List Anchor1155Residual :=
  [⟨1489,2647,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group240Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group240 = true := by
  decide +kernel

private def earlyResidual1163Group241 : List Anchor1155Residual :=
  [⟨1489,2657,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group241Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group241 = true := by
  decide +kernel

private def earlyResidual1163Group242 : List Anchor1155Residual :=
  [⟨1489,2659,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group242Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group242 = true := by
  decide +kernel

private def earlyResidual1163Group243 : List Anchor1155Residual :=
  [⟨1493,2647,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group243Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group243 = true := by
  decide +kernel

private def earlyResidual1163Group244 : List Anchor1155Residual :=
  [⟨1493,2657,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group244Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group244 = true := by
  decide +kernel

private def earlyResidual1163Group245 : List Anchor1155Residual :=
  [⟨1493,2659,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group245Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group245 = true := by
  decide +kernel

private def earlyResidual1163Group246 : List Anchor1155Residual :=
  [⟨1493,2663,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group246Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group246 = true := by
  decide +kernel

private def earlyResidual1163Group247 : List Anchor1155Residual :=
  [⟨1499,2657,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group247Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group247 = true := by
  decide +kernel

private def earlyResidual1163Group248 : List Anchor1155Residual :=
  [⟨1499,2659,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group248Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group248 = true := by
  decide +kernel

private def earlyResidual1163Group249 : List Anchor1155Residual :=
  [⟨1499,2663,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group249Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group249 = true := by
  decide +kernel

private def earlyResidual1163Group250 : List Anchor1155Residual :=
  [⟨1499,2671,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group250Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group250 = true := by
  decide +kernel

private def earlyResidual1163Group251 : List Anchor1155Residual :=
  [⟨1511,2671,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group251Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group251 = true := by
  decide +kernel

private def earlyResidual1163Group252 : List Anchor1155Residual :=
  [⟨1511,2677,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group252Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group252 = true := by
  decide +kernel

private def earlyResidual1163Group253 : List Anchor1155Residual :=
  [⟨1511,2683,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group253Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group253 = true := by
  decide +kernel

private def earlyResidual1163Group254 : List Anchor1155Residual :=
  [⟨1523,2677,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group254Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group254 = true := by
  decide +kernel

private def earlyResidual1163Group255 : List Anchor1155Residual :=
  [⟨1523,2683,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group255Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group255 = true := by
  decide +kernel

private def earlyResidual1163Group256 : List Anchor1155Residual :=
  [⟨1523,2687,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group256Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group256 = true := by
  decide +kernel

private def earlyResidual1163Group257 : List Anchor1155Residual :=
  [⟨1523,2689,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group257Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group257 = true := by
  decide +kernel

private def earlyResidual1163Group258 : List Anchor1155Residual :=
  [⟨1523,2693,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group258Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group258 = true := by
  decide +kernel

private def earlyResidual1163Group259 : List Anchor1155Residual :=
  [⟨1531,2687,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group259Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group259 = true := by
  decide +kernel

private def earlyResidual1163Group260 : List Anchor1155Residual :=
  [⟨1531,2689,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group260Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group260 = true := by
  decide +kernel

private def earlyResidual1163Group261 : List Anchor1155Residual :=
  [⟨1531,2693,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group261Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group261 = true := by
  decide +kernel

private def earlyResidual1163Group262 : List Anchor1155Residual :=
  [⟨1531,2699,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group262Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group262 = true := by
  decide +kernel

private def earlyResidual1163Group263 : List Anchor1155Residual :=
  [⟨1543,2699,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group263Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group263 = true := by
  decide +kernel

private def earlyResidual1163Group264 : List Anchor1155Residual :=
  [⟨1543,2707,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group264Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group264 = true := by
  decide +kernel

private def earlyResidual1163Group265 : List Anchor1155Residual :=
  [⟨1543,2711,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group265Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group265 = true := by
  decide +kernel

private def earlyResidual1163Group266 : List Anchor1155Residual :=
  [⟨1543,2713,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group266Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group266 = true := by
  decide +kernel

private def earlyResidual1163Group267 : List Anchor1155Residual :=
  [⟨1549,2707,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group267Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group267 = true := by
  decide +kernel

private def earlyResidual1163Group268 : List Anchor1155Residual :=
  [⟨1549,2711,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group268Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group268 = true := by
  decide +kernel

private def earlyResidual1163Group269 : List Anchor1155Residual :=
  [⟨1549,2713,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group269Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group269 = true := by
  decide +kernel

private def earlyResidual1163Group270 : List Anchor1155Residual :=
  [⟨1549,2719,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group270Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group270 = true := by
  decide +kernel

private def earlyResidual1163Group271 : List Anchor1155Residual :=
  [⟨1553,2707,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group271Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group271 = true := by
  decide +kernel

private def earlyResidual1163Group272 : List Anchor1155Residual :=
  [⟨1553,2711,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group272Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group272 = true := by
  decide +kernel

private def earlyResidual1163Group273 : List Anchor1155Residual :=
  [⟨1553,2713,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group273Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group273 = true := by
  decide +kernel

private def earlyResidual1163Group274 : List Anchor1155Residual :=
  [⟨1553,2719,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group274Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group274 = true := by
  decide +kernel

private def earlyResidual1163Group275 : List Anchor1155Residual :=
  [⟨1559,2713,19,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group275Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group275 = true := by
  decide +kernel

private def earlyResidual1163Group276 : List Anchor1155Residual :=
  [⟨1559,2719,20,1158,.baseInterval⟩]

set_option maxRecDepth 8192 in
private theorem earlyResidual1163Group276Ok : anchor1155ResidualListOk 1163 earlyResidual1163Group276 = true := by
  decide +kernel

private def earlyResidual1163Batch1 : List Anchor1155Residual :=
  earlyResidual1163Group1 ++ earlyResidual1163Group2 ++ earlyResidual1163Group3 ++ earlyResidual1163Group4 ++ earlyResidual1163Group5 ++ earlyResidual1163Group6 ++ earlyResidual1163Group7 ++ earlyResidual1163Group8 ++ earlyResidual1163Group9 ++ earlyResidual1163Group10 ++ earlyResidual1163Group11 ++ earlyResidual1163Group12 ++ earlyResidual1163Group13 ++ earlyResidual1163Group14 ++ earlyResidual1163Group15 ++ earlyResidual1163Group16

private theorem earlyResidual1163Batch1Ok : anchor1155ResidualListOk 1163 earlyResidual1163Batch1 = true := by
  unfold earlyResidual1163Batch1
  simp only [anchor1155ResidualListOk, List.all_append, Bool.and_true, Bool.true_and]
  have hgroup1 := earlyResidual1163Group1Ok
  simp only [anchor1155ResidualListOk] at hgroup1
  have hgroup2 := earlyResidual1163Group2Ok
  simp only [anchor1155ResidualListOk] at hgroup2
  have hgroup3 := earlyResidual1163Group3Ok
  simp only [anchor1155ResidualListOk] at hgroup3
  have hgroup4 := earlyResidual1163Group4Ok
  simp only [anchor1155ResidualListOk] at hgroup4
  have hgroup5 := earlyResidual1163Group5Ok
  simp only [anchor1155ResidualListOk] at hgroup5
  have hgroup6 := earlyResidual1163Group6Ok
  simp only [anchor1155ResidualListOk] at hgroup6
  have hgroup7 := earlyResidual1163Group7Ok
  simp only [anchor1155ResidualListOk] at hgroup7
  have hgroup8 := earlyResidual1163Group8Ok
  simp only [anchor1155ResidualListOk] at hgroup8
  have hgroup9 := earlyResidual1163Group9Ok
  simp only [anchor1155ResidualListOk] at hgroup9
  have hgroup10 := earlyResidual1163Group10Ok
  simp only [anchor1155ResidualListOk] at hgroup10
  have hgroup11 := earlyResidual1163Group11Ok
  simp only [anchor1155ResidualListOk] at hgroup11
  have hgroup12 := earlyResidual1163Group12Ok
  simp only [anchor1155ResidualListOk] at hgroup12
  have hgroup13 := earlyResidual1163Group13Ok
  simp only [anchor1155ResidualListOk] at hgroup13
  have hgroup14 := earlyResidual1163Group14Ok
  simp only [anchor1155ResidualListOk] at hgroup14
  have hgroup15 := earlyResidual1163Group15Ok
  simp only [anchor1155ResidualListOk] at hgroup15
  have hgroup16 := earlyResidual1163Group16Ok
  simp only [anchor1155ResidualListOk] at hgroup16
  simp only [hgroup1, hgroup2, hgroup3, hgroup4, hgroup5, hgroup6, hgroup7, hgroup8, hgroup9, hgroup10, hgroup11, hgroup12, hgroup13, hgroup14, hgroup15, hgroup16, Bool.and_true, Bool.true_and]

private def earlyResidual1163Batch2 : List Anchor1155Residual :=
  earlyResidual1163Group17 ++ earlyResidual1163Group18 ++ earlyResidual1163Group19 ++ earlyResidual1163Group20 ++ earlyResidual1163Group21 ++ earlyResidual1163Group22 ++ earlyResidual1163Group23 ++ earlyResidual1163Group24 ++ earlyResidual1163Group25 ++ earlyResidual1163Group26 ++ earlyResidual1163Group27 ++ earlyResidual1163Group28 ++ earlyResidual1163Group29 ++ earlyResidual1163Group30 ++ earlyResidual1163Group31 ++ earlyResidual1163Group32

private theorem earlyResidual1163Batch2Ok : anchor1155ResidualListOk 1163 earlyResidual1163Batch2 = true := by
  unfold earlyResidual1163Batch2
  simp only [anchor1155ResidualListOk, List.all_append, Bool.and_true, Bool.true_and]
  have hgroup1 := earlyResidual1163Group17Ok
  simp only [anchor1155ResidualListOk] at hgroup1
  have hgroup2 := earlyResidual1163Group18Ok
  simp only [anchor1155ResidualListOk] at hgroup2
  have hgroup3 := earlyResidual1163Group19Ok
  simp only [anchor1155ResidualListOk] at hgroup3
  have hgroup4 := earlyResidual1163Group20Ok
  simp only [anchor1155ResidualListOk] at hgroup4
  have hgroup5 := earlyResidual1163Group21Ok
  simp only [anchor1155ResidualListOk] at hgroup5
  have hgroup6 := earlyResidual1163Group22Ok
  simp only [anchor1155ResidualListOk] at hgroup6
  have hgroup7 := earlyResidual1163Group23Ok
  simp only [anchor1155ResidualListOk] at hgroup7
  have hgroup8 := earlyResidual1163Group24Ok
  simp only [anchor1155ResidualListOk] at hgroup8
  have hgroup9 := earlyResidual1163Group25Ok
  simp only [anchor1155ResidualListOk] at hgroup9
  have hgroup10 := earlyResidual1163Group26Ok
  simp only [anchor1155ResidualListOk] at hgroup10
  have hgroup11 := earlyResidual1163Group27Ok
  simp only [anchor1155ResidualListOk] at hgroup11
  have hgroup12 := earlyResidual1163Group28Ok
  simp only [anchor1155ResidualListOk] at hgroup12
  have hgroup13 := earlyResidual1163Group29Ok
  simp only [anchor1155ResidualListOk] at hgroup13
  have hgroup14 := earlyResidual1163Group30Ok
  simp only [anchor1155ResidualListOk] at hgroup14
  have hgroup15 := earlyResidual1163Group31Ok
  simp only [anchor1155ResidualListOk] at hgroup15
  have hgroup16 := earlyResidual1163Group32Ok
  simp only [anchor1155ResidualListOk] at hgroup16
  simp only [hgroup1, hgroup2, hgroup3, hgroup4, hgroup5, hgroup6, hgroup7, hgroup8, hgroup9, hgroup10, hgroup11, hgroup12, hgroup13, hgroup14, hgroup15, hgroup16, Bool.and_true, Bool.true_and]

private def earlyResidual1163Batch3 : List Anchor1155Residual :=
  earlyResidual1163Group33 ++ earlyResidual1163Group34 ++ earlyResidual1163Group35 ++ earlyResidual1163Group36 ++ earlyResidual1163Group37 ++ earlyResidual1163Group38 ++ earlyResidual1163Group39 ++ earlyResidual1163Group40 ++ earlyResidual1163Group41 ++ earlyResidual1163Group42 ++ earlyResidual1163Group43 ++ earlyResidual1163Group44 ++ earlyResidual1163Group45 ++ earlyResidual1163Group46 ++ earlyResidual1163Group47 ++ earlyResidual1163Group48

private theorem earlyResidual1163Batch3Ok : anchor1155ResidualListOk 1163 earlyResidual1163Batch3 = true := by
  unfold earlyResidual1163Batch3
  simp only [anchor1155ResidualListOk, List.all_append, Bool.and_true, Bool.true_and]
  have hgroup1 := earlyResidual1163Group33Ok
  simp only [anchor1155ResidualListOk] at hgroup1
  have hgroup2 := earlyResidual1163Group34Ok
  simp only [anchor1155ResidualListOk] at hgroup2
  have hgroup3 := earlyResidual1163Group35Ok
  simp only [anchor1155ResidualListOk] at hgroup3
  have hgroup4 := earlyResidual1163Group36Ok
  simp only [anchor1155ResidualListOk] at hgroup4
  have hgroup5 := earlyResidual1163Group37Ok
  simp only [anchor1155ResidualListOk] at hgroup5
  have hgroup6 := earlyResidual1163Group38Ok
  simp only [anchor1155ResidualListOk] at hgroup6
  have hgroup7 := earlyResidual1163Group39Ok
  simp only [anchor1155ResidualListOk] at hgroup7
  have hgroup8 := earlyResidual1163Group40Ok
  simp only [anchor1155ResidualListOk] at hgroup8
  have hgroup9 := earlyResidual1163Group41Ok
  simp only [anchor1155ResidualListOk] at hgroup9
  have hgroup10 := earlyResidual1163Group42Ok
  simp only [anchor1155ResidualListOk] at hgroup10
  have hgroup11 := earlyResidual1163Group43Ok
  simp only [anchor1155ResidualListOk] at hgroup11
  have hgroup12 := earlyResidual1163Group44Ok
  simp only [anchor1155ResidualListOk] at hgroup12
  have hgroup13 := earlyResidual1163Group45Ok
  simp only [anchor1155ResidualListOk] at hgroup13
  have hgroup14 := earlyResidual1163Group46Ok
  simp only [anchor1155ResidualListOk] at hgroup14
  have hgroup15 := earlyResidual1163Group47Ok
  simp only [anchor1155ResidualListOk] at hgroup15
  have hgroup16 := earlyResidual1163Group48Ok
  simp only [anchor1155ResidualListOk] at hgroup16
  simp only [hgroup1, hgroup2, hgroup3, hgroup4, hgroup5, hgroup6, hgroup7, hgroup8, hgroup9, hgroup10, hgroup11, hgroup12, hgroup13, hgroup14, hgroup15, hgroup16, Bool.and_true, Bool.true_and]

private def earlyResidual1163Batch4 : List Anchor1155Residual :=
  earlyResidual1163Group49 ++ earlyResidual1163Group50 ++ earlyResidual1163Group51 ++ earlyResidual1163Group52 ++ earlyResidual1163Group53 ++ earlyResidual1163Group54 ++ earlyResidual1163Group55 ++ earlyResidual1163Group56 ++ earlyResidual1163Group57 ++ earlyResidual1163Group58 ++ earlyResidual1163Group59 ++ earlyResidual1163Group60 ++ earlyResidual1163Group61 ++ earlyResidual1163Group62 ++ earlyResidual1163Group63 ++ earlyResidual1163Group64

private theorem earlyResidual1163Batch4Ok : anchor1155ResidualListOk 1163 earlyResidual1163Batch4 = true := by
  unfold earlyResidual1163Batch4
  simp only [anchor1155ResidualListOk, List.all_append, Bool.and_true, Bool.true_and]
  have hgroup1 := earlyResidual1163Group49Ok
  simp only [anchor1155ResidualListOk] at hgroup1
  have hgroup2 := earlyResidual1163Group50Ok
  simp only [anchor1155ResidualListOk] at hgroup2
  have hgroup3 := earlyResidual1163Group51Ok
  simp only [anchor1155ResidualListOk] at hgroup3
  have hgroup4 := earlyResidual1163Group52Ok
  simp only [anchor1155ResidualListOk] at hgroup4
  have hgroup5 := earlyResidual1163Group53Ok
  simp only [anchor1155ResidualListOk] at hgroup5
  have hgroup6 := earlyResidual1163Group54Ok
  simp only [anchor1155ResidualListOk] at hgroup6
  have hgroup7 := earlyResidual1163Group55Ok
  simp only [anchor1155ResidualListOk] at hgroup7
  have hgroup8 := earlyResidual1163Group56Ok
  simp only [anchor1155ResidualListOk] at hgroup8
  have hgroup9 := earlyResidual1163Group57Ok
  simp only [anchor1155ResidualListOk] at hgroup9
  have hgroup10 := earlyResidual1163Group58Ok
  simp only [anchor1155ResidualListOk] at hgroup10
  have hgroup11 := earlyResidual1163Group59Ok
  simp only [anchor1155ResidualListOk] at hgroup11
  have hgroup12 := earlyResidual1163Group60Ok
  simp only [anchor1155ResidualListOk] at hgroup12
  have hgroup13 := earlyResidual1163Group61Ok
  simp only [anchor1155ResidualListOk] at hgroup13
  have hgroup14 := earlyResidual1163Group62Ok
  simp only [anchor1155ResidualListOk] at hgroup14
  have hgroup15 := earlyResidual1163Group63Ok
  simp only [anchor1155ResidualListOk] at hgroup15
  have hgroup16 := earlyResidual1163Group64Ok
  simp only [anchor1155ResidualListOk] at hgroup16
  simp only [hgroup1, hgroup2, hgroup3, hgroup4, hgroup5, hgroup6, hgroup7, hgroup8, hgroup9, hgroup10, hgroup11, hgroup12, hgroup13, hgroup14, hgroup15, hgroup16, Bool.and_true, Bool.true_and]

private def earlyResidual1163Batch5 : List Anchor1155Residual :=
  earlyResidual1163Group65 ++ earlyResidual1163Group66 ++ earlyResidual1163Group67 ++ earlyResidual1163Group68 ++ earlyResidual1163Group69 ++ earlyResidual1163Group70 ++ earlyResidual1163Group71 ++ earlyResidual1163Group72 ++ earlyResidual1163Group73 ++ earlyResidual1163Group74 ++ earlyResidual1163Group75 ++ earlyResidual1163Group76 ++ earlyResidual1163Group77 ++ earlyResidual1163Group78 ++ earlyResidual1163Group79 ++ earlyResidual1163Group80

private theorem earlyResidual1163Batch5Ok : anchor1155ResidualListOk 1163 earlyResidual1163Batch5 = true := by
  unfold earlyResidual1163Batch5
  simp only [anchor1155ResidualListOk, List.all_append, Bool.and_true, Bool.true_and]
  have hgroup1 := earlyResidual1163Group65Ok
  simp only [anchor1155ResidualListOk] at hgroup1
  have hgroup2 := earlyResidual1163Group66Ok
  simp only [anchor1155ResidualListOk] at hgroup2
  have hgroup3 := earlyResidual1163Group67Ok
  simp only [anchor1155ResidualListOk] at hgroup3
  have hgroup4 := earlyResidual1163Group68Ok
  simp only [anchor1155ResidualListOk] at hgroup4
  have hgroup5 := earlyResidual1163Group69Ok
  simp only [anchor1155ResidualListOk] at hgroup5
  have hgroup6 := earlyResidual1163Group70Ok
  simp only [anchor1155ResidualListOk] at hgroup6
  have hgroup7 := earlyResidual1163Group71Ok
  simp only [anchor1155ResidualListOk] at hgroup7
  have hgroup8 := earlyResidual1163Group72Ok
  simp only [anchor1155ResidualListOk] at hgroup8
  have hgroup9 := earlyResidual1163Group73Ok
  simp only [anchor1155ResidualListOk] at hgroup9
  have hgroup10 := earlyResidual1163Group74Ok
  simp only [anchor1155ResidualListOk] at hgroup10
  have hgroup11 := earlyResidual1163Group75Ok
  simp only [anchor1155ResidualListOk] at hgroup11
  have hgroup12 := earlyResidual1163Group76Ok
  simp only [anchor1155ResidualListOk] at hgroup12
  have hgroup13 := earlyResidual1163Group77Ok
  simp only [anchor1155ResidualListOk] at hgroup13
  have hgroup14 := earlyResidual1163Group78Ok
  simp only [anchor1155ResidualListOk] at hgroup14
  have hgroup15 := earlyResidual1163Group79Ok
  simp only [anchor1155ResidualListOk] at hgroup15
  have hgroup16 := earlyResidual1163Group80Ok
  simp only [anchor1155ResidualListOk] at hgroup16
  simp only [hgroup1, hgroup2, hgroup3, hgroup4, hgroup5, hgroup6, hgroup7, hgroup8, hgroup9, hgroup10, hgroup11, hgroup12, hgroup13, hgroup14, hgroup15, hgroup16, Bool.and_true, Bool.true_and]

private def earlyResidual1163Batch6 : List Anchor1155Residual :=
  earlyResidual1163Group81 ++ earlyResidual1163Group82 ++ earlyResidual1163Group83 ++ earlyResidual1163Group84 ++ earlyResidual1163Group85 ++ earlyResidual1163Group86 ++ earlyResidual1163Group87 ++ earlyResidual1163Group88 ++ earlyResidual1163Group89 ++ earlyResidual1163Group90 ++ earlyResidual1163Group91 ++ earlyResidual1163Group92 ++ earlyResidual1163Group93 ++ earlyResidual1163Group94 ++ earlyResidual1163Group95 ++ earlyResidual1163Group96

private theorem earlyResidual1163Batch6Ok : anchor1155ResidualListOk 1163 earlyResidual1163Batch6 = true := by
  unfold earlyResidual1163Batch6
  simp only [anchor1155ResidualListOk, List.all_append, Bool.and_true, Bool.true_and]
  have hgroup1 := earlyResidual1163Group81Ok
  simp only [anchor1155ResidualListOk] at hgroup1
  have hgroup2 := earlyResidual1163Group82Ok
  simp only [anchor1155ResidualListOk] at hgroup2
  have hgroup3 := earlyResidual1163Group83Ok
  simp only [anchor1155ResidualListOk] at hgroup3
  have hgroup4 := earlyResidual1163Group84Ok
  simp only [anchor1155ResidualListOk] at hgroup4
  have hgroup5 := earlyResidual1163Group85Ok
  simp only [anchor1155ResidualListOk] at hgroup5
  have hgroup6 := earlyResidual1163Group86Ok
  simp only [anchor1155ResidualListOk] at hgroup6
  have hgroup7 := earlyResidual1163Group87Ok
  simp only [anchor1155ResidualListOk] at hgroup7
  have hgroup8 := earlyResidual1163Group88Ok
  simp only [anchor1155ResidualListOk] at hgroup8
  have hgroup9 := earlyResidual1163Group89Ok
  simp only [anchor1155ResidualListOk] at hgroup9
  have hgroup10 := earlyResidual1163Group90Ok
  simp only [anchor1155ResidualListOk] at hgroup10
  have hgroup11 := earlyResidual1163Group91Ok
  simp only [anchor1155ResidualListOk] at hgroup11
  have hgroup12 := earlyResidual1163Group92Ok
  simp only [anchor1155ResidualListOk] at hgroup12
  have hgroup13 := earlyResidual1163Group93Ok
  simp only [anchor1155ResidualListOk] at hgroup13
  have hgroup14 := earlyResidual1163Group94Ok
  simp only [anchor1155ResidualListOk] at hgroup14
  have hgroup15 := earlyResidual1163Group95Ok
  simp only [anchor1155ResidualListOk] at hgroup15
  have hgroup16 := earlyResidual1163Group96Ok
  simp only [anchor1155ResidualListOk] at hgroup16
  simp only [hgroup1, hgroup2, hgroup3, hgroup4, hgroup5, hgroup6, hgroup7, hgroup8, hgroup9, hgroup10, hgroup11, hgroup12, hgroup13, hgroup14, hgroup15, hgroup16, Bool.and_true, Bool.true_and]

private def earlyResidual1163Batch7 : List Anchor1155Residual :=
  earlyResidual1163Group97 ++ earlyResidual1163Group98 ++ earlyResidual1163Group99 ++ earlyResidual1163Group100 ++ earlyResidual1163Group101 ++ earlyResidual1163Group102 ++ earlyResidual1163Group103 ++ earlyResidual1163Group104 ++ earlyResidual1163Group105 ++ earlyResidual1163Group106 ++ earlyResidual1163Group107 ++ earlyResidual1163Group108 ++ earlyResidual1163Group109 ++ earlyResidual1163Group110 ++ earlyResidual1163Group111 ++ earlyResidual1163Group112

private theorem earlyResidual1163Batch7Ok : anchor1155ResidualListOk 1163 earlyResidual1163Batch7 = true := by
  unfold earlyResidual1163Batch7
  simp only [anchor1155ResidualListOk, List.all_append, Bool.and_true, Bool.true_and]
  have hgroup1 := earlyResidual1163Group97Ok
  simp only [anchor1155ResidualListOk] at hgroup1
  have hgroup2 := earlyResidual1163Group98Ok
  simp only [anchor1155ResidualListOk] at hgroup2
  have hgroup3 := earlyResidual1163Group99Ok
  simp only [anchor1155ResidualListOk] at hgroup3
  have hgroup4 := earlyResidual1163Group100Ok
  simp only [anchor1155ResidualListOk] at hgroup4
  have hgroup5 := earlyResidual1163Group101Ok
  simp only [anchor1155ResidualListOk] at hgroup5
  have hgroup6 := earlyResidual1163Group102Ok
  simp only [anchor1155ResidualListOk] at hgroup6
  have hgroup7 := earlyResidual1163Group103Ok
  simp only [anchor1155ResidualListOk] at hgroup7
  have hgroup8 := earlyResidual1163Group104Ok
  simp only [anchor1155ResidualListOk] at hgroup8
  have hgroup9 := earlyResidual1163Group105Ok
  simp only [anchor1155ResidualListOk] at hgroup9
  have hgroup10 := earlyResidual1163Group106Ok
  simp only [anchor1155ResidualListOk] at hgroup10
  have hgroup11 := earlyResidual1163Group107Ok
  simp only [anchor1155ResidualListOk] at hgroup11
  have hgroup12 := earlyResidual1163Group108Ok
  simp only [anchor1155ResidualListOk] at hgroup12
  have hgroup13 := earlyResidual1163Group109Ok
  simp only [anchor1155ResidualListOk] at hgroup13
  have hgroup14 := earlyResidual1163Group110Ok
  simp only [anchor1155ResidualListOk] at hgroup14
  have hgroup15 := earlyResidual1163Group111Ok
  simp only [anchor1155ResidualListOk] at hgroup15
  have hgroup16 := earlyResidual1163Group112Ok
  simp only [anchor1155ResidualListOk] at hgroup16
  simp only [hgroup1, hgroup2, hgroup3, hgroup4, hgroup5, hgroup6, hgroup7, hgroup8, hgroup9, hgroup10, hgroup11, hgroup12, hgroup13, hgroup14, hgroup15, hgroup16, Bool.and_true, Bool.true_and]

private def earlyResidual1163Batch8 : List Anchor1155Residual :=
  earlyResidual1163Group113 ++ earlyResidual1163Group114 ++ earlyResidual1163Group115 ++ earlyResidual1163Group116 ++ earlyResidual1163Group117 ++ earlyResidual1163Group118 ++ earlyResidual1163Group119 ++ earlyResidual1163Group120 ++ earlyResidual1163Group121 ++ earlyResidual1163Group122 ++ earlyResidual1163Group123 ++ earlyResidual1163Group124 ++ earlyResidual1163Group125 ++ earlyResidual1163Group126 ++ earlyResidual1163Group127 ++ earlyResidual1163Group128

private theorem earlyResidual1163Batch8Ok : anchor1155ResidualListOk 1163 earlyResidual1163Batch8 = true := by
  unfold earlyResidual1163Batch8
  simp only [anchor1155ResidualListOk, List.all_append, Bool.and_true, Bool.true_and]
  have hgroup1 := earlyResidual1163Group113Ok
  simp only [anchor1155ResidualListOk] at hgroup1
  have hgroup2 := earlyResidual1163Group114Ok
  simp only [anchor1155ResidualListOk] at hgroup2
  have hgroup3 := earlyResidual1163Group115Ok
  simp only [anchor1155ResidualListOk] at hgroup3
  have hgroup4 := earlyResidual1163Group116Ok
  simp only [anchor1155ResidualListOk] at hgroup4
  have hgroup5 := earlyResidual1163Group117Ok
  simp only [anchor1155ResidualListOk] at hgroup5
  have hgroup6 := earlyResidual1163Group118Ok
  simp only [anchor1155ResidualListOk] at hgroup6
  have hgroup7 := earlyResidual1163Group119Ok
  simp only [anchor1155ResidualListOk] at hgroup7
  have hgroup8 := earlyResidual1163Group120Ok
  simp only [anchor1155ResidualListOk] at hgroup8
  have hgroup9 := earlyResidual1163Group121Ok
  simp only [anchor1155ResidualListOk] at hgroup9
  have hgroup10 := earlyResidual1163Group122Ok
  simp only [anchor1155ResidualListOk] at hgroup10
  have hgroup11 := earlyResidual1163Group123Ok
  simp only [anchor1155ResidualListOk] at hgroup11
  have hgroup12 := earlyResidual1163Group124Ok
  simp only [anchor1155ResidualListOk] at hgroup12
  have hgroup13 := earlyResidual1163Group125Ok
  simp only [anchor1155ResidualListOk] at hgroup13
  have hgroup14 := earlyResidual1163Group126Ok
  simp only [anchor1155ResidualListOk] at hgroup14
  have hgroup15 := earlyResidual1163Group127Ok
  simp only [anchor1155ResidualListOk] at hgroup15
  have hgroup16 := earlyResidual1163Group128Ok
  simp only [anchor1155ResidualListOk] at hgroup16
  simp only [hgroup1, hgroup2, hgroup3, hgroup4, hgroup5, hgroup6, hgroup7, hgroup8, hgroup9, hgroup10, hgroup11, hgroup12, hgroup13, hgroup14, hgroup15, hgroup16, Bool.and_true, Bool.true_and]

private def earlyResidual1163Batch9 : List Anchor1155Residual :=
  earlyResidual1163Group129 ++ earlyResidual1163Group130 ++ earlyResidual1163Group131 ++ earlyResidual1163Group132 ++ earlyResidual1163Group133 ++ earlyResidual1163Group134 ++ earlyResidual1163Group135 ++ earlyResidual1163Group136 ++ earlyResidual1163Group137 ++ earlyResidual1163Group138 ++ earlyResidual1163Group139 ++ earlyResidual1163Group140 ++ earlyResidual1163Group141 ++ earlyResidual1163Group142 ++ earlyResidual1163Group143 ++ earlyResidual1163Group144

private theorem earlyResidual1163Batch9Ok : anchor1155ResidualListOk 1163 earlyResidual1163Batch9 = true := by
  unfold earlyResidual1163Batch9
  simp only [anchor1155ResidualListOk, List.all_append, Bool.and_true, Bool.true_and]
  have hgroup1 := earlyResidual1163Group129Ok
  simp only [anchor1155ResidualListOk] at hgroup1
  have hgroup2 := earlyResidual1163Group130Ok
  simp only [anchor1155ResidualListOk] at hgroup2
  have hgroup3 := earlyResidual1163Group131Ok
  simp only [anchor1155ResidualListOk] at hgroup3
  have hgroup4 := earlyResidual1163Group132Ok
  simp only [anchor1155ResidualListOk] at hgroup4
  have hgroup5 := earlyResidual1163Group133Ok
  simp only [anchor1155ResidualListOk] at hgroup5
  have hgroup6 := earlyResidual1163Group134Ok
  simp only [anchor1155ResidualListOk] at hgroup6
  have hgroup7 := earlyResidual1163Group135Ok
  simp only [anchor1155ResidualListOk] at hgroup7
  have hgroup8 := earlyResidual1163Group136Ok
  simp only [anchor1155ResidualListOk] at hgroup8
  have hgroup9 := earlyResidual1163Group137Ok
  simp only [anchor1155ResidualListOk] at hgroup9
  have hgroup10 := earlyResidual1163Group138Ok
  simp only [anchor1155ResidualListOk] at hgroup10
  have hgroup11 := earlyResidual1163Group139Ok
  simp only [anchor1155ResidualListOk] at hgroup11
  have hgroup12 := earlyResidual1163Group140Ok
  simp only [anchor1155ResidualListOk] at hgroup12
  have hgroup13 := earlyResidual1163Group141Ok
  simp only [anchor1155ResidualListOk] at hgroup13
  have hgroup14 := earlyResidual1163Group142Ok
  simp only [anchor1155ResidualListOk] at hgroup14
  have hgroup15 := earlyResidual1163Group143Ok
  simp only [anchor1155ResidualListOk] at hgroup15
  have hgroup16 := earlyResidual1163Group144Ok
  simp only [anchor1155ResidualListOk] at hgroup16
  simp only [hgroup1, hgroup2, hgroup3, hgroup4, hgroup5, hgroup6, hgroup7, hgroup8, hgroup9, hgroup10, hgroup11, hgroup12, hgroup13, hgroup14, hgroup15, hgroup16, Bool.and_true, Bool.true_and]

private def earlyResidual1163Batch10 : List Anchor1155Residual :=
  earlyResidual1163Group145 ++ earlyResidual1163Group146 ++ earlyResidual1163Group147 ++ earlyResidual1163Group148 ++ earlyResidual1163Group149 ++ earlyResidual1163Group150 ++ earlyResidual1163Group151 ++ earlyResidual1163Group152 ++ earlyResidual1163Group153 ++ earlyResidual1163Group154 ++ earlyResidual1163Group155 ++ earlyResidual1163Group156 ++ earlyResidual1163Group157 ++ earlyResidual1163Group158 ++ earlyResidual1163Group159 ++ earlyResidual1163Group160

private theorem earlyResidual1163Batch10Ok : anchor1155ResidualListOk 1163 earlyResidual1163Batch10 = true := by
  unfold earlyResidual1163Batch10
  simp only [anchor1155ResidualListOk, List.all_append, Bool.and_true, Bool.true_and]
  have hgroup1 := earlyResidual1163Group145Ok
  simp only [anchor1155ResidualListOk] at hgroup1
  have hgroup2 := earlyResidual1163Group146Ok
  simp only [anchor1155ResidualListOk] at hgroup2
  have hgroup3 := earlyResidual1163Group147Ok
  simp only [anchor1155ResidualListOk] at hgroup3
  have hgroup4 := earlyResidual1163Group148Ok
  simp only [anchor1155ResidualListOk] at hgroup4
  have hgroup5 := earlyResidual1163Group149Ok
  simp only [anchor1155ResidualListOk] at hgroup5
  have hgroup6 := earlyResidual1163Group150Ok
  simp only [anchor1155ResidualListOk] at hgroup6
  have hgroup7 := earlyResidual1163Group151Ok
  simp only [anchor1155ResidualListOk] at hgroup7
  have hgroup8 := earlyResidual1163Group152Ok
  simp only [anchor1155ResidualListOk] at hgroup8
  have hgroup9 := earlyResidual1163Group153Ok
  simp only [anchor1155ResidualListOk] at hgroup9
  have hgroup10 := earlyResidual1163Group154Ok
  simp only [anchor1155ResidualListOk] at hgroup10
  have hgroup11 := earlyResidual1163Group155Ok
  simp only [anchor1155ResidualListOk] at hgroup11
  have hgroup12 := earlyResidual1163Group156Ok
  simp only [anchor1155ResidualListOk] at hgroup12
  have hgroup13 := earlyResidual1163Group157Ok
  simp only [anchor1155ResidualListOk] at hgroup13
  have hgroup14 := earlyResidual1163Group158Ok
  simp only [anchor1155ResidualListOk] at hgroup14
  have hgroup15 := earlyResidual1163Group159Ok
  simp only [anchor1155ResidualListOk] at hgroup15
  have hgroup16 := earlyResidual1163Group160Ok
  simp only [anchor1155ResidualListOk] at hgroup16
  simp only [hgroup1, hgroup2, hgroup3, hgroup4, hgroup5, hgroup6, hgroup7, hgroup8, hgroup9, hgroup10, hgroup11, hgroup12, hgroup13, hgroup14, hgroup15, hgroup16, Bool.and_true, Bool.true_and]

private def earlyResidual1163Batch11 : List Anchor1155Residual :=
  earlyResidual1163Group161 ++ earlyResidual1163Group162 ++ earlyResidual1163Group163 ++ earlyResidual1163Group164 ++ earlyResidual1163Group165 ++ earlyResidual1163Group166 ++ earlyResidual1163Group167 ++ earlyResidual1163Group168 ++ earlyResidual1163Group169 ++ earlyResidual1163Group170 ++ earlyResidual1163Group171 ++ earlyResidual1163Group172 ++ earlyResidual1163Group173 ++ earlyResidual1163Group174 ++ earlyResidual1163Group175 ++ earlyResidual1163Group176

private theorem earlyResidual1163Batch11Ok : anchor1155ResidualListOk 1163 earlyResidual1163Batch11 = true := by
  unfold earlyResidual1163Batch11
  simp only [anchor1155ResidualListOk, List.all_append, Bool.and_true, Bool.true_and]
  have hgroup1 := earlyResidual1163Group161Ok
  simp only [anchor1155ResidualListOk] at hgroup1
  have hgroup2 := earlyResidual1163Group162Ok
  simp only [anchor1155ResidualListOk] at hgroup2
  have hgroup3 := earlyResidual1163Group163Ok
  simp only [anchor1155ResidualListOk] at hgroup3
  have hgroup4 := earlyResidual1163Group164Ok
  simp only [anchor1155ResidualListOk] at hgroup4
  have hgroup5 := earlyResidual1163Group165Ok
  simp only [anchor1155ResidualListOk] at hgroup5
  have hgroup6 := earlyResidual1163Group166Ok
  simp only [anchor1155ResidualListOk] at hgroup6
  have hgroup7 := earlyResidual1163Group167Ok
  simp only [anchor1155ResidualListOk] at hgroup7
  have hgroup8 := earlyResidual1163Group168Ok
  simp only [anchor1155ResidualListOk] at hgroup8
  have hgroup9 := earlyResidual1163Group169Ok
  simp only [anchor1155ResidualListOk] at hgroup9
  have hgroup10 := earlyResidual1163Group170Ok
  simp only [anchor1155ResidualListOk] at hgroup10
  have hgroup11 := earlyResidual1163Group171Ok
  simp only [anchor1155ResidualListOk] at hgroup11
  have hgroup12 := earlyResidual1163Group172Ok
  simp only [anchor1155ResidualListOk] at hgroup12
  have hgroup13 := earlyResidual1163Group173Ok
  simp only [anchor1155ResidualListOk] at hgroup13
  have hgroup14 := earlyResidual1163Group174Ok
  simp only [anchor1155ResidualListOk] at hgroup14
  have hgroup15 := earlyResidual1163Group175Ok
  simp only [anchor1155ResidualListOk] at hgroup15
  have hgroup16 := earlyResidual1163Group176Ok
  simp only [anchor1155ResidualListOk] at hgroup16
  simp only [hgroup1, hgroup2, hgroup3, hgroup4, hgroup5, hgroup6, hgroup7, hgroup8, hgroup9, hgroup10, hgroup11, hgroup12, hgroup13, hgroup14, hgroup15, hgroup16, Bool.and_true, Bool.true_and]

private def earlyResidual1163Batch12 : List Anchor1155Residual :=
  earlyResidual1163Group177 ++ earlyResidual1163Group178 ++ earlyResidual1163Group179 ++ earlyResidual1163Group180 ++ earlyResidual1163Group181 ++ earlyResidual1163Group182 ++ earlyResidual1163Group183 ++ earlyResidual1163Group184 ++ earlyResidual1163Group185 ++ earlyResidual1163Group186 ++ earlyResidual1163Group187 ++ earlyResidual1163Group188 ++ earlyResidual1163Group189 ++ earlyResidual1163Group190 ++ earlyResidual1163Group191 ++ earlyResidual1163Group192

private theorem earlyResidual1163Batch12Ok : anchor1155ResidualListOk 1163 earlyResidual1163Batch12 = true := by
  unfold earlyResidual1163Batch12
  simp only [anchor1155ResidualListOk, List.all_append, Bool.and_true, Bool.true_and]
  have hgroup1 := earlyResidual1163Group177Ok
  simp only [anchor1155ResidualListOk] at hgroup1
  have hgroup2 := earlyResidual1163Group178Ok
  simp only [anchor1155ResidualListOk] at hgroup2
  have hgroup3 := earlyResidual1163Group179Ok
  simp only [anchor1155ResidualListOk] at hgroup3
  have hgroup4 := earlyResidual1163Group180Ok
  simp only [anchor1155ResidualListOk] at hgroup4
  have hgroup5 := earlyResidual1163Group181Ok
  simp only [anchor1155ResidualListOk] at hgroup5
  have hgroup6 := earlyResidual1163Group182Ok
  simp only [anchor1155ResidualListOk] at hgroup6
  have hgroup7 := earlyResidual1163Group183Ok
  simp only [anchor1155ResidualListOk] at hgroup7
  have hgroup8 := earlyResidual1163Group184Ok
  simp only [anchor1155ResidualListOk] at hgroup8
  have hgroup9 := earlyResidual1163Group185Ok
  simp only [anchor1155ResidualListOk] at hgroup9
  have hgroup10 := earlyResidual1163Group186Ok
  simp only [anchor1155ResidualListOk] at hgroup10
  have hgroup11 := earlyResidual1163Group187Ok
  simp only [anchor1155ResidualListOk] at hgroup11
  have hgroup12 := earlyResidual1163Group188Ok
  simp only [anchor1155ResidualListOk] at hgroup12
  have hgroup13 := earlyResidual1163Group189Ok
  simp only [anchor1155ResidualListOk] at hgroup13
  have hgroup14 := earlyResidual1163Group190Ok
  simp only [anchor1155ResidualListOk] at hgroup14
  have hgroup15 := earlyResidual1163Group191Ok
  simp only [anchor1155ResidualListOk] at hgroup15
  have hgroup16 := earlyResidual1163Group192Ok
  simp only [anchor1155ResidualListOk] at hgroup16
  simp only [hgroup1, hgroup2, hgroup3, hgroup4, hgroup5, hgroup6, hgroup7, hgroup8, hgroup9, hgroup10, hgroup11, hgroup12, hgroup13, hgroup14, hgroup15, hgroup16, Bool.and_true, Bool.true_and]

private def earlyResidual1163Batch13 : List Anchor1155Residual :=
  earlyResidual1163Group193 ++ earlyResidual1163Group194 ++ earlyResidual1163Group195 ++ earlyResidual1163Group196 ++ earlyResidual1163Group197 ++ earlyResidual1163Group198 ++ earlyResidual1163Group199 ++ earlyResidual1163Group200 ++ earlyResidual1163Group201 ++ earlyResidual1163Group202 ++ earlyResidual1163Group203 ++ earlyResidual1163Group204 ++ earlyResidual1163Group205 ++ earlyResidual1163Group206 ++ earlyResidual1163Group207 ++ earlyResidual1163Group208

private theorem earlyResidual1163Batch13Ok : anchor1155ResidualListOk 1163 earlyResidual1163Batch13 = true := by
  unfold earlyResidual1163Batch13
  simp only [anchor1155ResidualListOk, List.all_append, Bool.and_true, Bool.true_and]
  have hgroup1 := earlyResidual1163Group193Ok
  simp only [anchor1155ResidualListOk] at hgroup1
  have hgroup2 := earlyResidual1163Group194Ok
  simp only [anchor1155ResidualListOk] at hgroup2
  have hgroup3 := earlyResidual1163Group195Ok
  simp only [anchor1155ResidualListOk] at hgroup3
  have hgroup4 := earlyResidual1163Group196Ok
  simp only [anchor1155ResidualListOk] at hgroup4
  have hgroup5 := earlyResidual1163Group197Ok
  simp only [anchor1155ResidualListOk] at hgroup5
  have hgroup6 := earlyResidual1163Group198Ok
  simp only [anchor1155ResidualListOk] at hgroup6
  have hgroup7 := earlyResidual1163Group199Ok
  simp only [anchor1155ResidualListOk] at hgroup7
  have hgroup8 := earlyResidual1163Group200Ok
  simp only [anchor1155ResidualListOk] at hgroup8
  have hgroup9 := earlyResidual1163Group201Ok
  simp only [anchor1155ResidualListOk] at hgroup9
  have hgroup10 := earlyResidual1163Group202Ok
  simp only [anchor1155ResidualListOk] at hgroup10
  have hgroup11 := earlyResidual1163Group203Ok
  simp only [anchor1155ResidualListOk] at hgroup11
  have hgroup12 := earlyResidual1163Group204Ok
  simp only [anchor1155ResidualListOk] at hgroup12
  have hgroup13 := earlyResidual1163Group205Ok
  simp only [anchor1155ResidualListOk] at hgroup13
  have hgroup14 := earlyResidual1163Group206Ok
  simp only [anchor1155ResidualListOk] at hgroup14
  have hgroup15 := earlyResidual1163Group207Ok
  simp only [anchor1155ResidualListOk] at hgroup15
  have hgroup16 := earlyResidual1163Group208Ok
  simp only [anchor1155ResidualListOk] at hgroup16
  simp only [hgroup1, hgroup2, hgroup3, hgroup4, hgroup5, hgroup6, hgroup7, hgroup8, hgroup9, hgroup10, hgroup11, hgroup12, hgroup13, hgroup14, hgroup15, hgroup16, Bool.and_true, Bool.true_and]

private def earlyResidual1163Batch14 : List Anchor1155Residual :=
  earlyResidual1163Group209 ++ earlyResidual1163Group210 ++ earlyResidual1163Group211 ++ earlyResidual1163Group212 ++ earlyResidual1163Group213 ++ earlyResidual1163Group214 ++ earlyResidual1163Group215 ++ earlyResidual1163Group216 ++ earlyResidual1163Group217 ++ earlyResidual1163Group218 ++ earlyResidual1163Group219 ++ earlyResidual1163Group220 ++ earlyResidual1163Group221 ++ earlyResidual1163Group222 ++ earlyResidual1163Group223 ++ earlyResidual1163Group224

private theorem earlyResidual1163Batch14Ok : anchor1155ResidualListOk 1163 earlyResidual1163Batch14 = true := by
  unfold earlyResidual1163Batch14
  simp only [anchor1155ResidualListOk, List.all_append, Bool.and_true, Bool.true_and]
  have hgroup1 := earlyResidual1163Group209Ok
  simp only [anchor1155ResidualListOk] at hgroup1
  have hgroup2 := earlyResidual1163Group210Ok
  simp only [anchor1155ResidualListOk] at hgroup2
  have hgroup3 := earlyResidual1163Group211Ok
  simp only [anchor1155ResidualListOk] at hgroup3
  have hgroup4 := earlyResidual1163Group212Ok
  simp only [anchor1155ResidualListOk] at hgroup4
  have hgroup5 := earlyResidual1163Group213Ok
  simp only [anchor1155ResidualListOk] at hgroup5
  have hgroup6 := earlyResidual1163Group214Ok
  simp only [anchor1155ResidualListOk] at hgroup6
  have hgroup7 := earlyResidual1163Group215Ok
  simp only [anchor1155ResidualListOk] at hgroup7
  have hgroup8 := earlyResidual1163Group216Ok
  simp only [anchor1155ResidualListOk] at hgroup8
  have hgroup9 := earlyResidual1163Group217Ok
  simp only [anchor1155ResidualListOk] at hgroup9
  have hgroup10 := earlyResidual1163Group218Ok
  simp only [anchor1155ResidualListOk] at hgroup10
  have hgroup11 := earlyResidual1163Group219Ok
  simp only [anchor1155ResidualListOk] at hgroup11
  have hgroup12 := earlyResidual1163Group220Ok
  simp only [anchor1155ResidualListOk] at hgroup12
  have hgroup13 := earlyResidual1163Group221Ok
  simp only [anchor1155ResidualListOk] at hgroup13
  have hgroup14 := earlyResidual1163Group222Ok
  simp only [anchor1155ResidualListOk] at hgroup14
  have hgroup15 := earlyResidual1163Group223Ok
  simp only [anchor1155ResidualListOk] at hgroup15
  have hgroup16 := earlyResidual1163Group224Ok
  simp only [anchor1155ResidualListOk] at hgroup16
  simp only [hgroup1, hgroup2, hgroup3, hgroup4, hgroup5, hgroup6, hgroup7, hgroup8, hgroup9, hgroup10, hgroup11, hgroup12, hgroup13, hgroup14, hgroup15, hgroup16, Bool.and_true, Bool.true_and]

private def earlyResidual1163Batch15 : List Anchor1155Residual :=
  earlyResidual1163Group225 ++ earlyResidual1163Group226 ++ earlyResidual1163Group227 ++ earlyResidual1163Group228 ++ earlyResidual1163Group229 ++ earlyResidual1163Group230 ++ earlyResidual1163Group231 ++ earlyResidual1163Group232 ++ earlyResidual1163Group233 ++ earlyResidual1163Group234 ++ earlyResidual1163Group235 ++ earlyResidual1163Group236 ++ earlyResidual1163Group237 ++ earlyResidual1163Group238 ++ earlyResidual1163Group239 ++ earlyResidual1163Group240

private theorem earlyResidual1163Batch15Ok : anchor1155ResidualListOk 1163 earlyResidual1163Batch15 = true := by
  unfold earlyResidual1163Batch15
  simp only [anchor1155ResidualListOk, List.all_append, Bool.and_true, Bool.true_and]
  have hgroup1 := earlyResidual1163Group225Ok
  simp only [anchor1155ResidualListOk] at hgroup1
  have hgroup2 := earlyResidual1163Group226Ok
  simp only [anchor1155ResidualListOk] at hgroup2
  have hgroup3 := earlyResidual1163Group227Ok
  simp only [anchor1155ResidualListOk] at hgroup3
  have hgroup4 := earlyResidual1163Group228Ok
  simp only [anchor1155ResidualListOk] at hgroup4
  have hgroup5 := earlyResidual1163Group229Ok
  simp only [anchor1155ResidualListOk] at hgroup5
  have hgroup6 := earlyResidual1163Group230Ok
  simp only [anchor1155ResidualListOk] at hgroup6
  have hgroup7 := earlyResidual1163Group231Ok
  simp only [anchor1155ResidualListOk] at hgroup7
  have hgroup8 := earlyResidual1163Group232Ok
  simp only [anchor1155ResidualListOk] at hgroup8
  have hgroup9 := earlyResidual1163Group233Ok
  simp only [anchor1155ResidualListOk] at hgroup9
  have hgroup10 := earlyResidual1163Group234Ok
  simp only [anchor1155ResidualListOk] at hgroup10
  have hgroup11 := earlyResidual1163Group235Ok
  simp only [anchor1155ResidualListOk] at hgroup11
  have hgroup12 := earlyResidual1163Group236Ok
  simp only [anchor1155ResidualListOk] at hgroup12
  have hgroup13 := earlyResidual1163Group237Ok
  simp only [anchor1155ResidualListOk] at hgroup13
  have hgroup14 := earlyResidual1163Group238Ok
  simp only [anchor1155ResidualListOk] at hgroup14
  have hgroup15 := earlyResidual1163Group239Ok
  simp only [anchor1155ResidualListOk] at hgroup15
  have hgroup16 := earlyResidual1163Group240Ok
  simp only [anchor1155ResidualListOk] at hgroup16
  simp only [hgroup1, hgroup2, hgroup3, hgroup4, hgroup5, hgroup6, hgroup7, hgroup8, hgroup9, hgroup10, hgroup11, hgroup12, hgroup13, hgroup14, hgroup15, hgroup16, Bool.and_true, Bool.true_and]

private def earlyResidual1163Batch16 : List Anchor1155Residual :=
  earlyResidual1163Group241 ++ earlyResidual1163Group242 ++ earlyResidual1163Group243 ++ earlyResidual1163Group244 ++ earlyResidual1163Group245 ++ earlyResidual1163Group246 ++ earlyResidual1163Group247 ++ earlyResidual1163Group248 ++ earlyResidual1163Group249 ++ earlyResidual1163Group250 ++ earlyResidual1163Group251 ++ earlyResidual1163Group252 ++ earlyResidual1163Group253 ++ earlyResidual1163Group254 ++ earlyResidual1163Group255 ++ earlyResidual1163Group256

private theorem earlyResidual1163Batch16Ok : anchor1155ResidualListOk 1163 earlyResidual1163Batch16 = true := by
  unfold earlyResidual1163Batch16
  simp only [anchor1155ResidualListOk, List.all_append, Bool.and_true, Bool.true_and]
  have hgroup1 := earlyResidual1163Group241Ok
  simp only [anchor1155ResidualListOk] at hgroup1
  have hgroup2 := earlyResidual1163Group242Ok
  simp only [anchor1155ResidualListOk] at hgroup2
  have hgroup3 := earlyResidual1163Group243Ok
  simp only [anchor1155ResidualListOk] at hgroup3
  have hgroup4 := earlyResidual1163Group244Ok
  simp only [anchor1155ResidualListOk] at hgroup4
  have hgroup5 := earlyResidual1163Group245Ok
  simp only [anchor1155ResidualListOk] at hgroup5
  have hgroup6 := earlyResidual1163Group246Ok
  simp only [anchor1155ResidualListOk] at hgroup6
  have hgroup7 := earlyResidual1163Group247Ok
  simp only [anchor1155ResidualListOk] at hgroup7
  have hgroup8 := earlyResidual1163Group248Ok
  simp only [anchor1155ResidualListOk] at hgroup8
  have hgroup9 := earlyResidual1163Group249Ok
  simp only [anchor1155ResidualListOk] at hgroup9
  have hgroup10 := earlyResidual1163Group250Ok
  simp only [anchor1155ResidualListOk] at hgroup10
  have hgroup11 := earlyResidual1163Group251Ok
  simp only [anchor1155ResidualListOk] at hgroup11
  have hgroup12 := earlyResidual1163Group252Ok
  simp only [anchor1155ResidualListOk] at hgroup12
  have hgroup13 := earlyResidual1163Group253Ok
  simp only [anchor1155ResidualListOk] at hgroup13
  have hgroup14 := earlyResidual1163Group254Ok
  simp only [anchor1155ResidualListOk] at hgroup14
  have hgroup15 := earlyResidual1163Group255Ok
  simp only [anchor1155ResidualListOk] at hgroup15
  have hgroup16 := earlyResidual1163Group256Ok
  simp only [anchor1155ResidualListOk] at hgroup16
  simp only [hgroup1, hgroup2, hgroup3, hgroup4, hgroup5, hgroup6, hgroup7, hgroup8, hgroup9, hgroup10, hgroup11, hgroup12, hgroup13, hgroup14, hgroup15, hgroup16, Bool.and_true, Bool.true_and]

private def earlyResidual1163Batch17 : List Anchor1155Residual :=
  earlyResidual1163Group257 ++ earlyResidual1163Group258 ++ earlyResidual1163Group259 ++ earlyResidual1163Group260 ++ earlyResidual1163Group261 ++ earlyResidual1163Group262 ++ earlyResidual1163Group263 ++ earlyResidual1163Group264 ++ earlyResidual1163Group265 ++ earlyResidual1163Group266 ++ earlyResidual1163Group267 ++ earlyResidual1163Group268 ++ earlyResidual1163Group269 ++ earlyResidual1163Group270 ++ earlyResidual1163Group271 ++ earlyResidual1163Group272

private theorem earlyResidual1163Batch17Ok : anchor1155ResidualListOk 1163 earlyResidual1163Batch17 = true := by
  unfold earlyResidual1163Batch17
  simp only [anchor1155ResidualListOk, List.all_append, Bool.and_true, Bool.true_and]
  have hgroup1 := earlyResidual1163Group257Ok
  simp only [anchor1155ResidualListOk] at hgroup1
  have hgroup2 := earlyResidual1163Group258Ok
  simp only [anchor1155ResidualListOk] at hgroup2
  have hgroup3 := earlyResidual1163Group259Ok
  simp only [anchor1155ResidualListOk] at hgroup3
  have hgroup4 := earlyResidual1163Group260Ok
  simp only [anchor1155ResidualListOk] at hgroup4
  have hgroup5 := earlyResidual1163Group261Ok
  simp only [anchor1155ResidualListOk] at hgroup5
  have hgroup6 := earlyResidual1163Group262Ok
  simp only [anchor1155ResidualListOk] at hgroup6
  have hgroup7 := earlyResidual1163Group263Ok
  simp only [anchor1155ResidualListOk] at hgroup7
  have hgroup8 := earlyResidual1163Group264Ok
  simp only [anchor1155ResidualListOk] at hgroup8
  have hgroup9 := earlyResidual1163Group265Ok
  simp only [anchor1155ResidualListOk] at hgroup9
  have hgroup10 := earlyResidual1163Group266Ok
  simp only [anchor1155ResidualListOk] at hgroup10
  have hgroup11 := earlyResidual1163Group267Ok
  simp only [anchor1155ResidualListOk] at hgroup11
  have hgroup12 := earlyResidual1163Group268Ok
  simp only [anchor1155ResidualListOk] at hgroup12
  have hgroup13 := earlyResidual1163Group269Ok
  simp only [anchor1155ResidualListOk] at hgroup13
  have hgroup14 := earlyResidual1163Group270Ok
  simp only [anchor1155ResidualListOk] at hgroup14
  have hgroup15 := earlyResidual1163Group271Ok
  simp only [anchor1155ResidualListOk] at hgroup15
  have hgroup16 := earlyResidual1163Group272Ok
  simp only [anchor1155ResidualListOk] at hgroup16
  simp only [hgroup1, hgroup2, hgroup3, hgroup4, hgroup5, hgroup6, hgroup7, hgroup8, hgroup9, hgroup10, hgroup11, hgroup12, hgroup13, hgroup14, hgroup15, hgroup16, Bool.and_true, Bool.true_and]

private def earlyResidual1163Batch18 : List Anchor1155Residual :=
  earlyResidual1163Group273 ++ earlyResidual1163Group274 ++ earlyResidual1163Group275 ++ earlyResidual1163Group276

private theorem earlyResidual1163Batch18Ok : anchor1155ResidualListOk 1163 earlyResidual1163Batch18 = true := by
  unfold earlyResidual1163Batch18
  simp only [anchor1155ResidualListOk, List.all_append, Bool.and_true, Bool.true_and]
  have hgroup1 := earlyResidual1163Group273Ok
  simp only [anchor1155ResidualListOk] at hgroup1
  have hgroup2 := earlyResidual1163Group274Ok
  simp only [anchor1155ResidualListOk] at hgroup2
  have hgroup3 := earlyResidual1163Group275Ok
  simp only [anchor1155ResidualListOk] at hgroup3
  have hgroup4 := earlyResidual1163Group276Ok
  simp only [anchor1155ResidualListOk] at hgroup4
  simp only [hgroup1, hgroup2, hgroup3, hgroup4, Bool.and_true, Bool.true_and]

private def earlyResidualCertificates1163 : List Anchor1155Residual :=
  earlyResidual1163Batch1 ++ earlyResidual1163Batch2 ++ earlyResidual1163Batch3 ++ earlyResidual1163Batch4 ++ earlyResidual1163Batch5 ++ earlyResidual1163Batch6 ++ earlyResidual1163Batch7 ++ earlyResidual1163Batch8 ++ earlyResidual1163Batch9 ++ earlyResidual1163Batch10 ++ earlyResidual1163Batch11 ++ earlyResidual1163Batch12 ++ earlyResidual1163Batch13 ++ earlyResidual1163Batch14 ++ earlyResidual1163Batch15 ++ earlyResidual1163Batch16 ++ earlyResidual1163Batch17 ++ earlyResidual1163Batch18

private theorem earlyResidualCertificates1163Ok : anchor1155ResidualListOk 1163 earlyResidualCertificates1163 = true := by
  unfold earlyResidualCertificates1163
  simp only [anchor1155ResidualListOk, List.all_append, Bool.and_true, Bool.true_and]
  have hbatch1 := earlyResidual1163Batch1Ok
  simp only [anchor1155ResidualListOk] at hbatch1
  have hbatch2 := earlyResidual1163Batch2Ok
  simp only [anchor1155ResidualListOk] at hbatch2
  have hbatch3 := earlyResidual1163Batch3Ok
  simp only [anchor1155ResidualListOk] at hbatch3
  have hbatch4 := earlyResidual1163Batch4Ok
  simp only [anchor1155ResidualListOk] at hbatch4
  have hbatch5 := earlyResidual1163Batch5Ok
  simp only [anchor1155ResidualListOk] at hbatch5
  have hbatch6 := earlyResidual1163Batch6Ok
  simp only [anchor1155ResidualListOk] at hbatch6
  have hbatch7 := earlyResidual1163Batch7Ok
  simp only [anchor1155ResidualListOk] at hbatch7
  have hbatch8 := earlyResidual1163Batch8Ok
  simp only [anchor1155ResidualListOk] at hbatch8
  have hbatch9 := earlyResidual1163Batch9Ok
  simp only [anchor1155ResidualListOk] at hbatch9
  have hbatch10 := earlyResidual1163Batch10Ok
  simp only [anchor1155ResidualListOk] at hbatch10
  have hbatch11 := earlyResidual1163Batch11Ok
  simp only [anchor1155ResidualListOk] at hbatch11
  have hbatch12 := earlyResidual1163Batch12Ok
  simp only [anchor1155ResidualListOk] at hbatch12
  have hbatch13 := earlyResidual1163Batch13Ok
  simp only [anchor1155ResidualListOk] at hbatch13
  have hbatch14 := earlyResidual1163Batch14Ok
  simp only [anchor1155ResidualListOk] at hbatch14
  have hbatch15 := earlyResidual1163Batch15Ok
  simp only [anchor1155ResidualListOk] at hbatch15
  have hbatch16 := earlyResidual1163Batch16Ok
  simp only [anchor1155ResidualListOk] at hbatch16
  have hbatch17 := earlyResidual1163Batch17Ok
  simp only [anchor1155ResidualListOk] at hbatch17
  have hbatch18 := earlyResidual1163Batch18Ok
  simp only [anchor1155ResidualListOk] at hbatch18
  simp only [hbatch1, hbatch2, hbatch3, hbatch4, hbatch5, hbatch6, hbatch7, hbatch8, hbatch9, hbatch10, hbatch11, hbatch12, hbatch13, hbatch14, hbatch15, hbatch16, hbatch17, hbatch18, Bool.and_true, Bool.true_and]

set_option maxRecDepth 8192 in
private theorem earlyResidualCertificates1163Pairs :
    anchor1155ResidualPairs earlyResidualCertificates1163 = earlyResidualPairs1163 := by
  rfl

theorem anchor1155EarlyResidualsAt1163 :
    ∃ residual, earlyResidualPairs1163 ⊆ anchor1155ResidualPairs residual ∧
      anchor1155ResidualListOk 1163 residual = true := by
  refine ⟨earlyResidualCertificates1163, ?_, earlyResidualCertificates1163Ok⟩
  intro pair hpair
  simpa only [earlyResidualCertificates1163Pairs] using hpair


end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private def early_anchor1155Coordinates : Coordinates := [(3,1),(5,1),(7,1),(11,1)]

private def early_anchor1155Slots : List Slot :=
  [⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩]

private theorem early_anchor1155Slots_fits {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits early_anchor1155Slots xs) : xs = early_anchor1155Coordinates := by
  change List.Forall₂ Slot.Fits [⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩] xs at h
  simp only [List.forall₂_cons_left_iff, List.forall₂_nil_left_iff] at h
  obtain ⟨x₁, _, h₁, h, rfl⟩ := h
  obtain ⟨x₂, _, h₂, h, rfl⟩ := h
  obtain ⟨x₃, _, h₃, h, rfl⟩ := h
  obtain ⟨x₄, _, h₄, rfl, rfl⟩ := h
  have fit (p : ℕ) {x : ℕ × ℕ} (hx : Slot.Fits ⟨p,1,true⟩ x) : x = (p,1) :=
    Prod.ext hx.2.1.symm (hx.2.2.2 rfl).symm
  rw [fit 3 h₁, fit 5 h₂, fit 7 h₃, fit 11 h₄]
  rfl

private theorem early_uniformFloor_pow_sum {lo cutoff : ℕ} {ys : Coordinates}
    (hlo : lo ≤ cutoff) (ht : TailFits cutoff ys) :
    lo ^ (ys.map Prod.snd).sum ≤ number ys := by
  induction ys generalizing cutoff with
  | nil => rfl
  | cons x ys ih =>
    obtain ⟨p,a⟩ := x
    obtain ⟨hp, _, _, _, _, ht'⟩ := ht
    change lo ^ (a + (ys.map Prod.snd).sum) ≤ p ^ a * number ys
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (hlo.trans hp) _)
      (ih (by omega) ht')

private theorem anchor1155Early_sum_exponents {lo : ℕ} {ys : Coordinates}
    (hlo : 1151 ≤ lo) (ht : TailFits lo ys)
    (hsize : number (early_anchor1155Coordinates ++ ys) < 10^21) :
    (ys.map Prod.snd).sum ≤ 5 := by
  by_contra! h
  have hfloor := early_uniformFloor_pow_sum hlo ht
  have hpow : 1151^6 ≤ 1151^(ys.map Prod.snd).sum :=
    Nat.pow_le_pow_right (by decide : 0 < 1151) h
  rw [number_append, show number early_anchor1155Coordinates = 1155 by decide] at hsize
  exact hsize.not_ge ((by decide : 10^21 ≤ 1155*1151^6).trans
    (Nat.mul_le_mul_left _ (hpow.trans hfloor)))

private theorem early_fresh_notDvd_anchor {p : ℕ} (hp : p.Prime) (hl : 1151 ≤ p) :
    ¬ p ∣ (1155 : ℕ) := by
  rw [show (1155 : ℕ) = 105*11 by decide, hp.dvd_mul]
  rintro (h|h)
  · have := Nat.le_of_dvd (by decide : 0 < 105) h; omega
  · have := Nat.le_of_dvd (by decide : 0 < 11) h; omega

private theorem early_number_odd_of_mem {xs : Coordinates}
    (h : ∀ x ∈ xs, Odd x.1) : Odd (number xs) := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [number_cons]
    exact ((h x (by simp)).pow).mul (ih fun w hw => h w (List.mem_cons_of_mem _ hw))

def anchor1155EarlyCoverageOn (pairs : ℕ → List (ℕ × ℕ)) (lo hi : ℕ) : Prop :=
  ∀ ⦃p q r : ℕ⦄, lo ≤ p → p < hi → p.Prime → p < q → q < 1584 →
    (q,r) ∈ squarefree1155EarlyPairs p →
    (p + 12 ≤ r ∧ anchor1155SeedMaskOk p q r = true) ∨ (q,r) ∈ pairs p

def anchor1155EarlyResidualsCompleteOn (pairs : ℕ → List (ℕ × ℕ)) (lo hi : ℕ) : Prop :=
  ∀ p : ℕ, lo ≤ p → p < hi → p.Prime →
    ∃ residual, pairs p ⊆ anchor1155ResidualPairs residual ∧
      anchor1155ResidualListOk p residual = true

theorem anchor1155EarlyBand_ofTables {pairs : ℕ → List (ℕ × ℕ)} {lo hi : ℕ}
    (hlo : 1151 ≤ lo) (hhi : hi ≤ 1321)
    (hcoverage : anchor1155EarlyCoverageOn pairs lo hi)
    (hcerts : anchor1155EarlyResidualsCompleteOn pairs lo hi) :
    fangFifthBandClosed early_anchor1155Slots lo hi 4 (10^21) := by
  intro xs p a ys hpHi ⟨hslots,ht,hy⟩ hv hsize hw hproper
  have hxs := early_anchor1155Slots_fits hslots
  subst xs
  rcases ys with _ | ⟨⟨q,b⟩,ys⟩
  · simp at hy
  rcases ys with _ | ⟨⟨r,c⟩,ys⟩
  · simp at hy
  rcases ys with _ | ⟨⟨s,d⟩,ys⟩
  · simp at hy
  rcases ys with _ | ⟨⟨t,e⟩,ys⟩
  · simp at hy
  have hyrest : ys = [] := by simpa using hy
  subst ys
  have hsum := anchor1155Early_sum_exponents hlo ht hsize
  change a + (b + (c + (d + (e + 0)))) ≤ 5 at hsum
  obtain ⟨hpl, hptwo, hp, hpo, ha, htq⟩ := ht
  change lo ≤ p at hpl
  have hplEarly := hlo.trans hpl
  have htail : TailFits 1151 [(p,a),(q,b),(r,c),(s,d),(t,e)] :=
    ⟨hplEarly, hptwo, hp, hpo, ha, htq⟩
  obtain ⟨hpq, _, hq, hqo, hb, htr⟩ := htq
  obtain ⟨hqr, _, hr, hro, hc, hts⟩ := htr
  have htailTwo := hts
  obtain ⟨hrs, _, hsp, hso, hd, htt⟩ := hts
  obtain ⟨hst, _, htp, hto, he, _⟩ := htt
  have aa : a = 1 := by omega
  have ab : b = 1 := by omega
  have ac : c = 1 := by omega
  have ad : d = 1 := by omega
  have ae : e = 1 := by omega
  subst a; subst b; subst c; subst d; subst e
  have hupper : p < 1321 := hpHi.trans_le hhi
  have ⟨hrBound, hqOnGap⟩ := anchor1155EarlyPairBounds hplEarly htail hv hw.1
  have hqhi := squarefree1155_second_le_2293 hv hw.1 htail
  have hpFresh := early_fresh_notDvd_anchor hp (by omega)
  have hqFresh : ¬ q ∣ (1155 : ℕ)*p := by
    rw [hq.dvd_mul]
    exact fun h => h.elim (early_fresh_notDvd_anchor hq (by omega)) (fun hdvd =>
      (not_le_of_gt (by omega : p < q)) (Nat.le_of_dvd hp.pos hdvd))
  have hrFresh : ¬ r ∣ (1155 : ℕ)*p*q := by
    rw [hr.dvd_mul, hr.dvd_mul]
    rintro ((h|h)|h)
    · exact early_fresh_notDvd_anchor hr (by omega) h
    · exact (not_le_of_gt (by omega : p < r)) (Nat.le_of_dvd hp.pos h)
    · exact (not_le_of_gt (by omega : q < r)) (Nat.le_of_dvd hq.pos h)
  have hodd : Odd (number (early_anchor1155Coordinates ++ [(p,1),(q,1),(r,1),(s,1),(t,1)])) := by
    apply early_number_odd_of_mem
    intro x hx
    simp only [early_anchor1155Coordinates, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | assumption | decide
  have hclose (hspan : p + 12 ≤ r) (hmask : anchor1155SeedMaskOk p q r = true) :
      False := by
    exact anchor1155LowerTriple_notWeird hp hq hr hpFresh hqFresh hrFresh (by omega) (by omega)
      (by omega) hqhi (by omega) hmask hspan (cutoff := r+2) (by omega) htailTwo
      ⟨by omega, by omega, trivial⟩ rfl hv hsize hodd hw
  by_cases hchain : p + 12 ≤ r ∧ r ≤ q + 1144
  · exact hclose hchain.1 (anchor1155SeedMaskOk_of_firstChain
      (by omega) (by omega) (by omega) hqhi hchain.2 hchain.1)
  have hdisj : r < p + 12 ∨ q + 1144 < r := by omega
  have hmem := squarefree1155EarlyPairs_complete hplEarly hupper hv hw.1 htail hdisj
  have hqcap : q < 1584 := by
    rcases hdisj with hshort | hgap
    · omega
    · exact hqOnGap hgap
  rcases hcoverage hpl hpHi hp (by omega) hqcap hmem with
    ⟨hspan,hmask⟩ | hcase
  · exact hclose hspan hmask
  · obtain ⟨residual, hsubset, hchecked⟩ := hcerts p hpl hpHi hp
    exact anchor1155ResidualListOk_sound hchecked (hsubset hcase)
      hp hq hr hpFresh hqFresh hrFresh (by omega) (by omega) (by omega)
      htailTwo hv hsize hodd hw

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def bandResiduals (_ : ℕ) := earlyResidualPairs1163

private theorem bandCoverage : anchor1155EarlyCoverageOn bandResiduals 1163 1171 := by
  intro p q r hlo hhi hp hfirst hcap hmem
  by_cases he1163 : p = 1163
  · subst p
    obtain ⟨lo, hi, windows, residuals, hlow, hupp, htable, hsubset⟩ :=
      anchor1155EarlyTablesAt1163 hfirst hcap
    have hpart := squarefree1155EarlyPairsIn_complete hmem hlow hupp
    exact (anchor1155EarlyTableOk_sound htable hpart).imp_right (fun h => hsubset h)
  exact False.elim (no_prime_of_gapOk (lo := 1164) (hi := 1171)
    (by decide +kernel) (by omega) hhi hp)

private theorem bandCertificates : anchor1155EarlyResidualsCompleteOn bandResiduals 1163 1171 := by
  intro p hlo hhi hp
  by_cases he1163 : p = 1163
  · subst p
    exact anchor1155EarlyResidualsAt1163
  exact False.elim (no_prime_of_gapOk (lo := 1164) (hi := 1171)
    (by decide +kernel) (by omega) hhi hp)

theorem bandClosed :
    fangFifthBandClosed [⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩]
      1163 1171 4 (10^21) :=
  anchor1155EarlyBand_ofTables (by decide) (by decide) bandCoverage bandCertificates

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def rawFangClosedBelow (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) : Prop :=
  ∀ xs ys : List (ℕ × ℕ),
    List.Forall₂ (fun s x =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
    (ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) next) ∧ ys.length = remaining →
    ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
    let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
    n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

private theorem rawTail_eq (ys : Coordinates) (next : ℕ) :
    ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) next = TailFits next ys := by
  induction ys generalizing next with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    simp only [List.foldr_cons, TailFits, ih]

theorem box_closedBelow_iff_raw {slots : List (ℕ × ℕ × Bool)} {next remaining bound : ℕ} :
    (⟨slots.map (fun s => ⟨s.1, s.2.1, s.2.2⟩), next, remaining⟩ : Box).ClosedBelow bound ↔
      rawFangClosedBelow slots next remaining bound := by
  simp only [Box.ClosedBelow, Box.Matches, Slot.Fits, PrimeCoordinates, number,
    rawFangClosedBelow, List.forall₂_map_left_iff, rawTail_eq] <;> rfl

end OddWeirdSubproblems
namespace OddWeirdSubproblems

def rawFangFirstBand (slots : List (ℕ × ℕ × Bool)) (next upper remaining bound : ℕ) : Prop :=
  ∀ xs ys : List (ℕ × ℕ),
    (upper = 0 ∨ ∀ x ∈ ys.head?, x.1 < upper) →
    List.Forall₂ (fun s x =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
    (ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) next) ∧ ys.length = remaining →
    ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
    let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
    n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

theorem fangBand_iff_raw {slots : List (ℕ × ℕ × Bool)} {lo hi remaining bound : ℕ} (hi0 : hi ≠ 0) :
    fangFifthBandClosed (slots.map fun s => ⟨s.1, s.2.1, s.2.2⟩) lo hi remaining bound ↔
      rawFangFirstBand slots lo hi (remaining + 1) bound := by
  simp only [fangFifthBandClosed, rawFangFirstBand, Box.Matches, Slot.Fits, PrimeCoordinates,
    number, List.forall₂_map_left_iff, rawTail_eq, hi0, false_or]
  constructor
  · intro h xs ys hu hm hp hlt hw hd
    cases ys with
    | nil => have hr := hm.2.2; simp at hr
    | cons y ys =>
      obtain ⟨p, e⟩ := y
      exact h xs p e ys (hu (p, e) (by simp)) hm hp hlt hw hd
  · intro h xs p e ys hu hm hp hlt hw hd
    exact h xs ((p, e) :: ys) (by simpa using hu) hm hp hlt hw hd

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  change rawFangFirstBand [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true)] 1163 1171 5 (10^21)
  exact (fangBand_iff_raw (hi := 1171) (by decide)).mp bandClosed
