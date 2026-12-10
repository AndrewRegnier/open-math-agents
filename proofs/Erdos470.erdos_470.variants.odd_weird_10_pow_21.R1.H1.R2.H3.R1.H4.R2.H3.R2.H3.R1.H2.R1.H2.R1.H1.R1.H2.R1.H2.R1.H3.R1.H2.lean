import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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

def Slot.minimum (s : Slot) : ℕ × ℕ := (s.prime, s.exponent)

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

theorem slot_index_le {s : Slot} {x : ℕ × ℕ} (h : s.Fits x) :
    index x.1 x.2 ≤ s.upper := by
  obtain ⟨hp, hs, _, he⟩ := h
  cases hf : s.fixed
  · simpa [Slot.upper, hf, hs] using (index_le_limitingIndex (e := x.2) hp.one_lt)
  · simp [Slot.upper, hf, hs, he hf]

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

theorem slot_prod_upper {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ (ss.map Slot.upper).prod := by
  induction h with
  | nil => simp
  | cons h₁ _ ih =>
    simp only [List.map_cons, List.prod_cons]
    refine mul_le_mul (slot_index_le h₁) ih ?_ ((index_nonneg _ _).trans (slot_index_le h₁))
    exact coordinate_prod_nonneg _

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

theorem deficient_iff_divisorSum_lt {xs : Coordinates} (hs : PrimeCoordinates xs) :
    (number xs).Deficient ↔ divisorSum xs < 2 * number xs := by
  rw [divisorSum_eq hs, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient
  omega

theorem slot_fits_split {s : Slot} {x : ℕ × ℕ} (h : s.Fits x) (hf : s.fixed = false) :
    ({s with fixed := true} : Slot).Fits x ∨ ({s with exponent := s.exponent + 1} : Slot).Fits x := by
  obtain ⟨hp, hq, he, _⟩ := h
  by_cases eq : s.exponent = x.2
  · exact Or.inl ⟨hp, hq, he, fun _ => eq⟩
  · exact Or.inr ⟨hp, hq, by dsimp; omega, by simp [hf]⟩

theorem minimum_dvd {ss : List Slot} {xs : Coordinates} (h : List.Forall₂ Slot.Fits ss xs) :
    number (ss.map Slot.minimum) ∣ number xs := by
  induction h with
  | nil => exact dvd_rfl
  | @cons s x ss xs hfit _ ih =>
    simp only [List.map_cons, number_cons, Slot.minimum, hfit.2.1]
    exact Nat.mul_dvd_mul (pow_dvd_pow _ hfit.2.2.1) ih

theorem exists_fit_of_mem {s : Slot} {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hm : s ∈ ss) : ∃ x ∈ xs, s.Fits x := by
  induction h with
  | nil => simp at hm
  | @cons t x ts xs hfit ht ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨x, by simp, hfit⟩
    · obtain ⟨y, hy, hsy⟩ := ih hm
      exact ⟨y, List.mem_cons_of_mem _ hy, hsy⟩

theorem minimum_valid {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hxs : PrimeCoordinates xs) :
    PrimeCoordinates (ss.map Slot.minimum) := by
  induction h with
  | nil => simp [PrimeCoordinates]
  | @cons s x ss xs hfit ht ih =>
    obtain ⟨hp, hpw⟩ := hxs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hpw
    obtain ⟨htp, htw⟩ := ih ⟨fun y hy => hp y (List.mem_cons_of_mem _ hy), htail⟩
    constructor
    · simp only [List.map_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨by simpa only [Slot.minimum, hfit.2.1] using hfit.1, htp⟩
    · simp only [List.map_cons, List.pairwise_cons]
      refine ⟨?_, htw⟩
      intro y hy
      obtain ⟨t, htmem, rfl⟩ := List.mem_map.mp hy
      obtain ⟨z, hzmem, hzfit⟩ := exists_fit_of_mem ht htmem
      simpa only [Slot.minimum, hfit.2.1, hzfit.2.1] using horder z hzmem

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

def Box.minimum (b : Box) : Coordinates := b.slots.map Slot.minimum

def Box.upper (b : Box) : ℚ := (b.slots.map Slot.upper).prod * tailUpper b.next b.remaining

def Slot.upperNum (s : Slot) : ℕ :=
  if s.fixed then powerSum s.prime s.exponent else s.prime

def Slot.upperDen (s : Slot) : ℕ :=
  if s.fixed then s.prime ^ s.exponent else s.prime - 1

def tailNum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => p * tailNum (p + 2) r

def tailDen : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => (p - 1) * tailDen (p + 2) r

def Box.upperNum (b : Box) : ℕ := (b.slots.map Slot.upperNum).prod * tailNum b.next b.remaining

def Box.upperDen (b : Box) : ℕ := (b.slots.map Slot.upperDen).prod * tailDen b.next b.remaining

theorem Slot.upper_eq (s : Slot) (hp : 1 < s.prime) :
    s.upper = (s.upperNum : ℚ) / (s.upperDen : ℚ) := by
  cases hs : s.fixed
  · have h : 1 ≤ s.prime := by omega
    simp [Slot.upper, Slot.upperNum, Slot.upperDen, hs, limitingIndex, Nat.cast_sub h]
  · simp [Slot.upper, Slot.upperNum, Slot.upperDen, hs, index]

theorem slot_upper_eq {ss : List Slot} (h : ∀ s ∈ ss, 1 < s.prime) :
    (ss.map Slot.upper).prod = ((ss.map Slot.upperNum).prod : ℚ) /
      ((ss.map Slot.upperDen).prod : ℚ) := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [s.upper_eq (h s (by simp)), ih (fun t ht => h t (by simp [ht])), div_mul_div_comm]

theorem Slot.upperDen_pos (s : Slot) (hp : 1 < s.prime) : 0 < s.upperDen := by
  unfold Slot.upperDen
  split
  · exact pow_pos (by omega) _
  · omega

theorem slot_den_pos {ss : List Slot} (h : ∀ s ∈ ss, 1 < s.prime) :
    0 < (ss.map Slot.upperDen).prod := by
  induction ss with
  | nil => decide
  | cons s ss ih =>
    exact Nat.mul_pos (s.upperDen_pos (h s (by simp))) (ih (fun t ht => h t (by simp [ht])))

theorem primeCoordinates_left {xs ys : Coordinates} (h : PrimeCoordinates (xs ++ ys)) :
    PrimeCoordinates xs :=
  ⟨fun x hx => h.1 x (List.mem_append_left _ hx), (List.pairwise_append.mp h.2).1⟩

theorem close_at_nondeficient_minimum {b : Box}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (hpoint : ¬ (number b.minimum).Abundant ∨ (number b.minimum).Pseudoperfect ∨
      ∃ d ∈ (number b.minimum).properDivisors, ¬ d.Deficient) :
    b.Closed := by
  intro xs ys ⟨hfit, _, _⟩ hvalid hw hprimitive
  have hdvd : number b.minimum ∣ number (xs ++ ys) := by
    rw [number_append]
    exact dvd_mul_of_dvd_left (minimum_dvd hfit) _
  have hmin : PrimeCoordinates b.minimum := minimum_valid hfit (primeCoordinates_left hvalid)
  have hnd : ¬ (number b.minimum).Deficient :=
    fun h => (deficient_iff_divisorSum_lt hmin).mp h |>.not_ge hnondef
  obtain hlt | heq := lt_or_eq_of_le (Nat.le_of_dvd hw.1.pos hdvd)
  · exact hnd (hprimitive _ (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))
  · rw [heq] at hpoint
    rcases hpoint with h | h | ⟨d, hd, h⟩
    · exact h hw.1
    · exact hw.2 h
    · exact h (hprimitive d hd)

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

theorem pseudoperfect_of_excess_list {n : ℕ} {ds : List ℕ}
    (hn : 0 < n) (hnodup : ds.Nodup) (hdivs : ∀ d ∈ ds, d ∣ n ∧ d < n)
    (hsum : ∑ d ∈ n.divisors, d = 2 * n + ds.sum) : n.Pseudoperfect := by
  have hds : ∑ d ∈ ds.toFinset, d = ds.sum := by
    clear hsum hdivs
    induction ds with
    | nil => simp
    | cons d ds ih =>
      obtain ⟨hd, hnd⟩ := List.nodup_cons.mp hnodup
      have hd' : d ∉ ds.toFinset := by simpa using hd
      rw [List.toFinset_cons, sum_insert hd', List.sum_cons, ih hnd]
  have hsub : ds.toFinset ⊆ n.properDivisors := by
    intro d hd
    exact Nat.mem_properDivisors.mpr (hdivs d (List.mem_toFinset.mp hd))
  refine ⟨hn, n.properDivisors \ ds.toFinset, sdiff_subset, ?_⟩
  have hdiff := sum_sdiff (f := fun d : ℕ => d) hsub
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsum
  omega

theorem close_minimum_eq_two {b : Box}
    (h : divisorSum b.minimum = 2 * number b.minimum) : b.Closed := by
  intro xs ys hmatch hvalid hw hproper
  have hv : PrimeCoordinates b.minimum := minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hp : ¬ (number b.minimum).Abundant := by
    rw [Nat.abundant_iff_sum_divisors, ← divisorSum_eq hv, h]
    exact lt_irrefl _
  exact close_at_nondeficient_minimum h.ge (Or.inl hp) xs ys hmatch hvalid hw hproper

theorem close_minimum_witness {b : Box} {ds : List ℕ}
    (hnodup : ds.Nodup) (hdivs : ∀ d ∈ ds, d ∣ number b.minimum ∧ d < number b.minimum)
    (hsum : divisorSum b.minimum = 2 * number b.minimum + ds.sum) : b.Closed := by
  intro xs ys hmatch hvalid hw hproper
  have hv : PrimeCoordinates b.minimum := minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hnondef : 2 * number b.minimum ≤ divisorSum b.minimum := by omega
  have h : (number b.minimum).Pseudoperfect := pseudoperfect_of_excess_list
    (number_pos hv.1) hnodup hdivs (divisorSum_eq hv ▸ hsum)
  exact close_at_nondeficient_minimum hnondef (Or.inr (Or.inl h)) xs ys hmatch hvalid hw hproper

theorem close_minimum_has_nondeficient_divisor {b : Box} {d : ℕ}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (hdvd : d ∣ number b.minimum) (hdlt : d < number b.minimum) (hd : ¬ d.Deficient) :
    b.Closed :=
  close_at_nondeficient_minimum hnondef (Or.inr (Or.inr
    ⟨d, Nat.mem_properDivisors.mpr ⟨hdvd, hdlt⟩, hd⟩))

theorem forall₂_slot_split {ss : List Slot} {xs : Coordinates} {i : ℕ} {s : Slot}
    (h : List.Forall₂ Slot.Fits ss xs) (hi : ss[i]? = some s) (hf : s.fixed = false) :
    List.Forall₂ Slot.Fits (ss.set i {s with fixed := true}) xs ∨
    List.Forall₂ Slot.Fits (ss.set i {s with exponent := s.exponent + 1}) xs := by
  induction h generalizing i with
  | nil => simp at hi
  | @cons t x ss xs hfit _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst t
      rcases slot_fits_split hfit hf with h | h
      · exact Or.inl (.cons h (by assumption))
      · exact Or.inr (.cons h (by assumption))
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      rcases ih hi with h | h
      · exact Or.inl (.cons hfit h)
      · exact Or.inr (.cons hfit h)

theorem number_gt_one_of_tail {p : ℕ} {ys : Coordinates} (h : TailFits p ys)
    (hne : ys ≠ []) : 1 < number ys := by
  induction ys generalizing p with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨_, hq, hprime, _, he, ht⟩ := h
    have hpow : 1 < q ^ e := one_lt_pow₀ (by omega) he.ne'
    rw [number_cons]
    change 1 < q ^ e * number ys
    by_cases hnil : ys = []
    · simpa [hnil, number] using hpow
    · exact hpow.trans_le (Nat.le_mul_of_pos_right _ (ih ht hnil).pos)

theorem close_minimum_with_tail {b : Box} (hr : 0 < b.remaining)
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum) : b.Closed := by
  intro xs ys ⟨hfit, htail, hylen⟩ hvalid hw hprimitive
  have hne : ys ≠ [] := by
    rintro rfl
    simp at hylen
    omega
  have hlarge := number_gt_one_of_tail htail hne
  have hxs : 0 < number xs := number_pos (primeCoordinates_left hvalid).1
  have hdvd := minimum_dvd hfit
  have hlt : number b.minimum < number (xs ++ ys) := by
    rw [number_append]
    exact (Nat.le_of_dvd hxs hdvd).trans_lt (by
      simpa using (Nat.mul_lt_mul_of_pos_left hlarge hxs))
  have hmem : number b.minimum ∈ (number (xs ++ ys)).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨by
      rw [number_append]
      exact dvd_mul_of_dvd_left hdvd _, hlt⟩
  have hv : PrimeCoordinates b.minimum := minimum_valid hfit (primeCoordinates_left hvalid)
  exact (deficient_iff_divisorSum_lt hv).mp (hprimitive _ hmem) |>.not_ge hnondef

def decrement : Coordinates → ℕ → Coordinates
  | [], _ => []
  | (p, e) :: xs, 0 => (p, e - 1) :: xs
  | x :: xs, i + 1 => x :: decrement xs i

theorem decrement_primes (xs : Coordinates) (i : ℕ) :
    (decrement xs i).map Prod.fst = xs.map Prod.fst := by
  induction xs generalizing i with
  | nil => simp [decrement]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    cases i with
    | zero => rfl
    | succ i => simp [decrement, ih i]

theorem decrement_coordinates {xs : Coordinates} (h : PrimeCoordinates xs) (i : ℕ) :
    PrimeCoordinates (decrement xs i) := by
  have hprime (ls : Coordinates) :
      (∀ x ∈ ls, Nat.Prime x.1) ↔ ∀ p ∈ ls.map Prod.fst, Nat.Prime p := by simp
  have hordered (ls : Coordinates) :
      ls.Pairwise (fun x y => x.1 < y.1) ↔ (ls.map Prod.fst).Pairwise (· < ·) :=
    List.pairwise_map.symm
  rw [PrimeCoordinates, hprime, hordered, decrement_primes]
  exact ⟨(hprime xs).mp h.1, (hordered xs).mp h.2⟩

theorem decrement_dvd (xs : Coordinates) (i : ℕ) :
    number (decrement xs i) ∣ number xs := by
  induction xs generalizing i with
  | nil => simp [decrement]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    cases i with
    | zero =>
      simp only [decrement, number_cons]
      exact Nat.mul_dvd_mul (pow_dvd_pow p (Nat.sub_le e 1)) dvd_rfl
    | succ i =>
      exact Nat.mul_dvd_mul dvd_rfl (ih i)

theorem close_minimum_decrement {b : Box} {i : ℕ}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (hlt : number (decrement b.minimum i) < number b.minimum)
    (hdec : 2 * number (decrement b.minimum i) ≤ divisorSum (decrement b.minimum i)) :
    b.Closed := by
  intro xs ys hfit hvalid hw hprim
  have hv : PrimeCoordinates b.minimum := minimum_valid hfit.1 (primeCoordinates_left hvalid)
  have hd : ¬ (number (decrement b.minimum i)).Deficient :=
    fun h => (deficient_iff_divisorSum_lt (decrement_coordinates hv i)).mp h |>.not_ge hdec
  exact close_minimum_has_nondeficient_divisor hnondef (decrement_dvd b.minimum i)
    hlt hd xs ys hfit hvalid hw hprim

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def witnessOk (n s : ℕ) (ds : List ℕ) : Bool :=
  ds.all (fun d => decide (d ∣ n ∧ d < n)) && tightlySorted ds && decide (s = 2 * n + ds.sum)

theorem witnessOk_closes {b : Box} {ds : List ℕ}
    (h : witnessOk (number b.minimum) (divisorSum b.minimum) ds = true) :
    b.Closed := by
  simp only [witnessOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact close_minimum_witness (tightlySorted_nodup h.1.2) (by simpa using h.1.1) h.2

def decrementOk (fs : Coordinates) (i : ℕ) : Bool :=
  let ds := decrement fs i
  decide (number ds < number fs ∧ 2 * number ds ≤ divisorSum ds)

def minimumOk (witness : ℕ → List ℕ) (b : Box) : Bool :=
  let n := number b.minimum
  let s := divisorSum b.minimum
  decide (0 < b.remaining) || decide (s = 2 * n) ||
    (List.range b.slots.length).any (decrementOk b.minimum) || witnessOk n s (witness n)

theorem minimumOk_closes {witness : ℕ → List ℕ} {b : Box}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (h : minimumOk witness b = true) : b.Closed := by
  simp only [minimumOk, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  rcases h with ((h | h) | h) | h
  · exact close_minimum_with_tail h hnondef
  · exact close_minimum_eq_two h
  · obtain ⟨i, _, hi⟩ := h
    simp only [decrementOk, decide_eq_true_eq] at hi
    exact close_minimum_decrement hnondef hi.1 hi.2
  · exact witnessOk_closes h

def slotEqual (a b : Slot) : Bool :=
  decide ((a.prime, a.exponent, a.fixed) = (b.prime, b.exponent, b.fixed))

theorem slotEqual_iff_eq (a b : Slot) : slotEqual a b = true ↔ a = b := by
  cases a; cases b; simp [slotEqual, Slot.mk.injEq]

def slotsEqual : List Slot → List Slot → Bool
  | [], [] => true
  | a :: as, b :: bs => slotEqual a b && slotsEqual as bs
  | _, _ => false

theorem slotsEqual_iff_eq (as bs : List Slot) : slotsEqual as bs = true ↔ as = bs := by
  induction as generalizing bs <;> cases bs <;>
    simp [slotsEqual, slotEqual_iff_eq, *]

def boxEqual (a b : Box) : Bool :=
  slotsEqual a.slots b.slots && decide (a.next = b.next) && decide (a.remaining = b.remaining)

theorem boxEqual_iff_eq (a b : Box) : boxEqual a b = true ↔ a = b := by
  cases a; cases b; simp [boxEqual, slotsEqual_iff_eq, Box.mk.injEq, and_assoc]

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def Box.ClosedBelow (b : Box) (B : ℕ) : Prop :=
  ∀ xs ys, b.Matches xs ys → PrimeCoordinates (xs ++ ys) →
    number (xs ++ ys) < B → (number (xs ++ ys)).Weird →
    (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) → False

theorem closedBelow_of_closed {b : Box} (h : b.Closed) (B : ℕ) : b.ClosedBelow B :=
  fun xs ys hm hv _ hw hp => h xs ys hm hv hw hp

theorem closeBelow_split_slot {b : Box} {B i : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hf : s.fixed = false)
    (h₁ : ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B)
    (h₂ : ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).ClosedBelow B) :
    b.ClosedBelow B := by
  intro xs ys ⟨hf₂, ht, hr⟩ hp hlt hw hprim
  rcases forall₂_slot_split hf₂ hi hf with h | h
  · exact h₁ xs ys ⟨h, ht, hr⟩ hp hlt hw hprim
  · exact h₂ xs ys ⟨h, ht, hr⟩ hp hlt hw hprim

theorem closeBelow_split_next {ss : List Slot} {B p r : ℕ} (hodd : Odd p)
    (hskip : (⟨ss, p + 2, r + 1⟩ : Box).ClosedBelow B)
    (htake : p.Prime → (⟨ss ++ [⟨p, 1, false⟩], p + 2, r⟩ : Box).ClosedBelow B) :
    (⟨ss, p, r + 1⟩ : Box).ClosedBelow B := by
  intro xs ys ⟨hx, hy, hlen⟩ hcoord hlt hw hprim
  cases ys with
  | nil => simp at hlen
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, hqlo, hq, hqodd, he, ht⟩ := hy
    change p ≤ q at hpq
    by_cases heq : q = p
    · subst q
      have hfit : Slot.Fits ⟨p, 1, false⟩ (p, e) := ⟨hq, rfl, he, by simp⟩
      have eq : xs ++ (p, e) :: ys = (xs ++ [(p, e)]) ++ ys := by simp [List.append_assoc]
      rw [eq] at hcoord hlt hw hprim
      exact htake hq (xs ++ [(p, e)]) ys
        ⟨List.rel_append hx (.cons hfit .nil), ht, by simpa using hlen⟩ hcoord hlt hw hprim
    · have hqmin : p + 2 ≤ q := by
        obtain ⟨a, ha⟩ := hodd
        obtain ⟨b, hb⟩ := hqodd
        omega
      exact hskip xs ((q, e) :: ys) ⟨hx, ⟨hqmin, hqlo, hq, hqodd, he, ht⟩, hlen⟩
        hcoord hlt hw hprim

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def RankFloor : List ℕ → Coordinates → Prop
  | [], _ => True
  | _ :: _, [] => True
  | p :: ps, x :: xs => p ≤ x.1 ∧ RankFloor ps xs

theorem tailFits_weaken {p q : ℕ} {xs : Coordinates} (hp : p ≤ q) (h : TailFits q xs) :
    TailFits p xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨r, e⟩ := x
    obtain ⟨hlo, hpos, hprime, hodd, he, ht⟩ := h
    exact ⟨hp.trans hlo, hpos, hprime, hodd, he, ht⟩

theorem number_ge_floor_product {ps : List ℕ} {xs : Coordinates}
    (hr : RankFloor ps xs) (hlen : ps.length ≤ xs.length)
    (hp : ∀ x ∈ xs, x.1.Prime ∧ 0 < x.2) : ps.prod ≤ number xs := by
  induction ps generalizing xs with
  | nil => exact number_pos (fun x hx => (hp x hx).1)
  | cons p ps ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hle, ht⟩ := hr
      obtain ⟨hq, he⟩ := hp (q, e) (by simp)
      have hpq : p ≤ q ^ e := hle.trans (by
        simpa using Nat.pow_le_pow_right hq.pos (show 1 ≤ e by omega))
      exact Nat.mul_le_mul hpq
        (ih ht (by simpa using hlen) (fun y hy => hp y (List.mem_cons_of_mem _ hy)))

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

theorem squarefreeExcess {m q s : ℕ} (hq : q.Prime) (hfresh : ¬ q ∣ m)
    (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m) :
    (∑ d ∈ (m * q).divisors, d) + (2 * m - s) * q = 2 * (m * q) + s := by
  have hc : m.Coprime q := (hq.coprime_iff_not_dvd.mpr hfresh).symm
  have hqsum : (∑ d ∈ q.divisors, d) = 1 + q := by
    rw [hq.divisors]
    simp [hq.ne_one.symm]
  have hadd := congrArg (· * q) (Nat.sub_add_cancel hdef)
  rw [Nat.add_mul, Nat.mul_assoc] at hadd
  rw [hc.sum_divisors_mul, hs, hqsum, Nat.mul_add, Nat.mul_one]
  omega

theorem squarefreePseudoperfectOfSubset {m q s h : ℕ} (hq : q.Prime) (hfresh : ¬ q ∣ m)
    (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ h ∈ m.properDivisors) {t : Finset ℕ} (ht : t ⊆ m.divisors)
    (htsum : (∑ d ∈ t, d) + (2 * m - s + h) * q = s) :
    (m * q).Pseudoperfect := by
  have hm : 0 < m := Nat.pos_of_ne_zero (fun hm => hfresh (hm ▸ dvd_zero q))
  have hmq : 0 < m * q := Nat.mul_pos hm hq.pos
  have hltmq : m < m * q := by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hm
  have heq := squarefreeExcess hq hfresh hs hdef
  rw [Nat.add_mul] at htsum
  have hbase : t ⊆ (m * q).properDivisors := by
    intro d hd
    have hdvd := (Nat.mem_divisors.mp (ht hd)).1
    exact Nat.mem_properDivisors.mpr
      ⟨hdvd.trans (dvd_mul_right m q),
        (Nat.le_of_dvd hm hdvd).trans_lt hltmq⟩
  suffices hex : ∃ u ⊆ (m * q).properDivisors, ∑ d ∈ u, d = (∑ d ∈ t, d) + h * q by
    obtain ⟨u, hu, hus⟩ := hex
    refine ⟨hmq, (m * q).properDivisors \ u, Finset.sdiff_subset, ?_⟩
    have hc := Finset.sum_sdiff (f := fun d : ℕ => d) hu
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at heq
    omega
  rcases hh with rfl | hh
  · exact ⟨t, hbase, by simp⟩
  · obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hh
    have hmem : h * q ∈ (m * q).properDivisors := Nat.mem_properDivisors.mpr
      ⟨Nat.mul_dvd_mul_right hdiv q, Nat.mul_lt_mul_of_pos_right hlt hq.pos⟩
    have hnot : h * q ∉ t := fun htq =>
      hfresh ((dvd_mul_left q h).trans (Nat.mem_divisors.mp (ht htq)).1)
    refine ⟨insert (h * q) t, Finset.insert_subset hmem hbase, ?_⟩
    rw [Finset.sum_insert hnot, Nat.add_comm]

theorem squarefreePseudoperfectOfInterval {m q s h a b : ℕ} (hq : q.Prime)
    (hfresh : ¬ q ∣ m) (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ h ∈ m.properDivisors)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.divisors, ∑ d ∈ t, d = x)
    (hlo : a + (2 * m - s + h) * q ≤ s)
    (hhi : s ≤ b + (2 * m - s + h) * q) : (m * q).Pseudoperfect := by
  obtain ⟨t, ht, hsum⟩ := hcover (s - (2 * m - s + h) * q) (by omega) (by omega)
  exact squarefreePseudoperfectOfSubset hq hfresh hs hdef hh ht (by omega)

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

theorem squarefreePseudoperfectOfProperInterval {m q s h a b c : ℕ} (hq : q.Prime)
    (hfresh : ¬ q ∣ m) (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ h ∈ m.properDivisors) (hc : c = 0 ∨ c = m)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.properDivisors, ∑ d ∈ t, d = x)
    (hlo : a + c + (2 * m - s + h) * q ≤ s)
    (hhi : s ≤ b + c + (2 * m - s + h) * q) : (m * q).Pseudoperfect := by
  refine squarefreePseudoperfectOfInterval hq hfresh hs hdef hh ?_ hlo hhi
  intro x hx hy
  have hm : m ≠ 0 := fun hm => hfresh (hm ▸ dvd_zero q)
  obtain ⟨t, ht, hsum⟩ := hcover (x - c) (by omega) (by omega)
  have hbase : t ⊆ m.divisors := fun d hd =>
    Nat.mem_divisors.mpr ⟨(Nat.mem_properDivisors.mp (ht hd)).1, hm⟩
  rcases hc with hz | he
  · subst c
    exact ⟨t, hbase, by simpa using hsum⟩
  · subst c
    have hnot : m ∉ t := fun h => (lt_irrefl m) (Nat.mem_properDivisors.mp (ht h)).2
    refine ⟨insert m t, Finset.insert_subset (Nat.mem_divisors.mpr ⟨dvd_rfl, hm⟩) hbase, ?_⟩
    rw [Finset.sum_insert hnot, hsum]
    omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem close_squarefree_interval
    {ss : List Slot} {q next : ℕ} {m s h a b c : ℕ}
    (hm : number (ss.map Slot.minimum) = m)
    (hs : divisorSum (ss.map Slot.minimum) = s)
    (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ (h ∣ m ∧ h < m)) (hc : c = 0 ∨ c = m)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.properDivisors, ∑ d ∈ t, d = x)
    (hlo : a + c + (2 * m - s + h) * q ≤ s)
    (hhi : s ≤ b + c + (2 * m - s + h) * q)
    (hnd : (2 * m - s) * q ≤ s) :
    (⟨ss ++ [⟨q, 1, false⟩], next, 0⟩ : Box).Closed := by
  let box : Box := ⟨ss ++ [⟨q, 1, false⟩], next, 0⟩
  intro xs ys hmatch hvalid hw hprim
  have hminimum : PrimeCoordinates box.minimum :=
    minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hcoords : box.minimum = ss.map Slot.minimum ++ [(q, 1)] := by
    simp [box, Box.minimum, Slot.minimum]
  rw [hcoords] at hminimum
  have hq : q.Prime := hminimum.1 (q, 1) (by simp)
  have hqcop : q.Coprime m := by
    rw [← hm]
    apply Nat.coprime_list_prod_right_iff.mpr
    intro w hw
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
    have hyq := (List.pairwise_append.mp hminimum.2).2.2 y hy (q, 1) (by simp)
    rw [← pow_one q]
    exact Nat.coprime_pow_primes _ _ hq (hminimum.1 y (List.mem_append_left _ hy)) (Ne.symm hyq.ne)
  have hsum : ∑ d ∈ m.divisors, d = s := by
    rw [← hm, ← divisorSum_eq (primeCoordinates_left hminimum), hs]
  have hnot : ¬ q ∣ m := hq.coprime_iff_not_dvd.mp hqcop
  have hpp : (m * q).Pseudoperfect := squarefreePseudoperfectOfProperInterval hq hnot
    hsum hdef (hh.imp_right Nat.mem_properDivisors.mpr) hc hcover hlo hhi
  have hn : number box.minimum = m * q := by
    rw [hcoords, number_append, hm]
    simp [number]
  have hd : 2 * number box.minimum ≤ divisorSum box.minimum := by
    rw [divisorSum_eq (hcoords.symm ▸ hminimum), hn]
    have he := squarefreeExcess hq hnot hsum hdef
    omega
  exact close_at_nondeficient_minimum hd (Or.inr (Or.inl (hn.symm ▸ hpp)))
    xs ys hmatch hvalid hw hprim

theorem close_nondeficient_squarefree_prefix {ss : List Slot} {q next r : ℕ}
    (hr : 0 < r)
    (hnondef : 2 * number (ss.map Slot.minimum) * q ≤
      divisorSum (ss.map Slot.minimum) * (1 + q)) :
    (⟨ss ++ [⟨q, 1, false⟩], next, r⟩ : Box).Closed := by
  apply close_minimum_with_tail (b := ⟨ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)], next, r⟩) hr
  change 2 * number ((ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)]).map Slot.minimum) ≤
    divisorSum ((ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)]).map Slot.minimum)
  rw [List.map_append, number_append, divisorSum_append, ← Nat.mul_assoc]
  simpa [Slot.minimum, number, divisorSum, powerSum] using hnondef

def HeadRangeClosed (ss : List Slot) (r lo hi : ℕ) : Prop :=
  ∀ q, lo ≤ q → q < hi → q.Prime → Odd q →
    (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).Closed

theorem headRange_join {ss : List Slot} {r lo mid hi : ℕ}
    (h₁ : HeadRangeClosed ss r lo mid) (h₂ : HeadRangeClosed ss r mid hi) :
    HeadRangeClosed ss r lo hi := by
  intro q hqlo hqhi hp ho
  by_cases h : q < mid
  · exact h₁ q hqlo h hp ho
  · exact h₂ q (Nat.le_of_not_gt h) hqhi hp ho

theorem headRange_single {ss : List Slot} {r q : ℕ}
    (h : q.Prime → Odd q → (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).Closed) :
    HeadRangeClosed ss r q (q + 1) := by
  intro p hlo hhi hp ho
  have e : p = q := by omega
  subst p
  exact h hp ho

theorem headRange_squarefree {ss : List Slot} {m s h a b c lo hi : ℕ}
    (hm : number (ss.map Slot.minimum) = m)
    (hs : divisorSum (ss.map Slot.minimum) = s)
    (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ (h ∣ m ∧ h < m)) (hc : c = 0 ∨ c = m)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.properDivisors, ∑ d ∈ t, d = x)
    (hlow : s ≤ b + c + (2 * m - s + h) * lo)
    (hhigh : a + c + (2 * m - s + h) * (hi - 1) ≤ s) :
    HeadRangeClosed ss 0 lo hi := by
  intro q hqlo hqhi _ _
  have hu : q ≤ hi - 1 := by omega
  have ha := Nat.mul_le_mul_left (2 * m - s + h) hu
  have hb := Nat.mul_le_mul_left (2 * m - s + h) hqlo
  have hc' := Nat.mul_le_mul_right q (show 2 * m - s ≤ 2 * m - s + h by omega)
  exact close_squarefree_interval hm hs hdef hh hc hcover (by omega) (by omega) (by omega)

theorem decrement_append_left {xs ys : Coordinates} {i : ℕ} (hi : i < xs.length) :
    decrement (xs ++ ys) i = decrement xs i ++ ys := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    cases i with
    | zero => rfl
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      simp [decrement, ih hi']

theorem product_after_head (ss : List Slot) (q : ℕ) :
    number ((ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)]).map Slot.minimum)
    = number (ss.map Slot.minimum) * q := by
  rw [List.map_append, number_append]
  simp [number, Slot.minimum]

theorem headRange_decrement_nondeficient {ss : List Slot} {r lo hi i z t : ℕ}
    (hi' : i < ss.length)
    (hz : number (decrement (ss.map Slot.minimum) i) = z)
    (ht : divisorSum (decrement (ss.map Slot.minimum) i) = t)
    (hzlt : z < number (ss.map Slot.minimum))
    (hcut : (2 * z - t) * (hi - 1) ≤ t) :
    HeadRangeClosed ss r lo hi := by
  intro q _ hqhi hq _
  let b : Box := ⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩
  intro xs ys hfit hcoord hw hprim
  have hv : PrimeCoordinates b.minimum :=
    minimum_valid hfit.1 (primeCoordinates_left hcoord)
  have hminimum : b.minimum = ss.map Slot.minimum ++ [(q, 1)] := by
    simp [b, Box.minimum, Slot.minimum]
  have hcut' : 2 * (z * q) ≤ t * (1 + q) := by
    have hq' : q ≤ hi - 1 := by omega
    have h₁ := (Nat.mul_le_mul_left (2 * z - t) hq').trans hcut
    have h₂ := Nat.mul_le_mul_right q (show 2 * z ≤ 2 * z - t + t by omega)
    rw [Nat.add_mul] at h₂
    rw [← Nat.mul_assoc, Nat.mul_add]
    simp only [Nat.mul_one]
    omega
  have hdcoords : decrement b.minimum i = decrement (ss.map Slot.minimum) i ++ [(q, 1)] := by
    rw [hminimum, decrement_append_left (by simpa using hi')]
  have hdn : number (decrement b.minimum i) = z * q := by
    rw [hdcoords, number_append, hz]
    simp [number]
  have hds : divisorSum (decrement b.minimum i) = t * (1 + q) := by
    rw [hdcoords, divisorSum_append, ht]
    simp [divisorSum, powerSum]
  have hdnd : ¬ (number (decrement b.minimum i)).Deficient := by
    rw [deficient_iff_divisorSum_lt (decrement_coordinates hv i), hdn, hds]
    exact hcut'.not_gt
  have hdnlt : number (decrement b.minimum i) < number b.minimum := by
    rw [hdn, show number b.minimum = _ from product_after_head ss q]
    exact Nat.mul_lt_mul_of_pos_right hzlt hq.pos
  have hminDvd : number b.minimum ∣ number (xs ++ ys) := by
    rw [number_append]
    exact dvd_mul_of_dvd_left (minimum_dvd hfit.1) _
  have hdvd := (decrement_dvd b.minimum i).trans hminDvd
  have hlt := hdnlt.trans_le (Nat.le_of_dvd hw.1.pos hminDvd)
  exact hdnd (hprim _ (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem closeBelow_jump_next {ss : List Slot} {B p stop r : ℕ}
    (hskip : (⟨ss, stop, r + 1⟩ : Box).ClosedBelow B)
    (htake : ∀ q, p ≤ q → q < stop → q.Prime → Odd q →
      (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).ClosedBelow B) :
    (⟨ss, p, r + 1⟩ : Box).ClosedBelow B := by
  intro xs ys ⟨hx, hy, hlen⟩ hcoord hsize hw hprim
  cases ys with
  | nil => simp at hlen
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, hqlo, hq, hqodd, he, ht⟩ := hy
    by_cases hqcut : q < stop
    · have hfit : Slot.Fits ⟨q, 1, false⟩ (q, e) := ⟨hq, rfl, he, by simp⟩
      have hsplit : xs ++ (q, e) :: ys = (xs ++ [(q, e)]) ++ ys := by simp [List.append_assoc]
      rw [hsplit] at hcoord hsize hw hprim
      exact htake q hpq hqcut hq hqodd (xs ++ [(q, e)]) ys
        ⟨List.rel_append hx (.cons hfit .nil), ht, by simpa using hlen⟩ hcoord hsize hw hprim
    · exact hskip xs ((q, e) :: ys)
        ⟨hx, ⟨Nat.le_of_not_gt hqcut, hqlo, hq, hqodd, he, ht⟩, hlen⟩ hcoord hsize hw hprim

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def hasOddFactor (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    if n < d * d then false
    else if n % d = 0 then true
    else hasOddFactor n fuel (d + 2)

theorem hasOddFactor_false_of_prime {n : ℕ} (hp : n.Prime) (fuel d : ℕ)
    (hd : 2 ≤ d) : hasOddFactor n fuel d = false := by
  induction fuel generalizing d with
  | zero => rfl
  | succ fuel ih =>
    rw [hasOddFactor]
    split
    · rfl
    · next h =>
      have hlt : d < n := by
        have h₂ := Nat.mul_le_mul_right d hd
        omega
      have hmod : n % d ≠ 0 := by
        intro hmod
        rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with h₁ | hn
        · omega
        · omega
      exact (if_neg hmod).trans (ih (d + 2) (by omega))

def mayBeOddPrime (n : ℕ) : Bool := !hasOddFactor n n 3

theorem mayBeOddPrime_of_prime {n : ℕ} (hp : n.Prime) : mayBeOddPrime n = true := by
  simp [mayBeOddPrime, hasOddFactor_false_of_prime hp]

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def firstAllowedOdd (p : ℕ) : ℕ → ℕ
  | 0 => p
  | fuel + 1 => if mayBeOddPrime p then p else firstAllowedOdd (p + 2) fuel

theorem firstAllowedOdd_ge (p fuel : ℕ) : p ≤ firstAllowedOdd p fuel := by
  induction fuel generalizing p with
  | zero => rfl
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · rfl
    · exact (Nat.le_add_right _ _).trans (ih _)

theorem firstAllowedOdd_odd {p : ℕ} (hp : Odd p) (fuel : ℕ) : Odd (firstAllowedOdd p fuel) := by
  induction fuel generalizing p with
  | zero => exact hp
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · exact hp
    · exact ih (by obtain ⟨k, hk⟩ := hp; exact ⟨k + 1, by omega⟩)

theorem firstAllowedOdd_le_prime {p q : ℕ} (hp : Odd p) (hq : Odd q)
    (hprime : q.Prime) (hle : p ≤ q) (fuel : ℕ) : firstAllowedOdd p fuel ≤ q := by
  induction fuel generalizing p with
  | zero => exact hle
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · exact hle
    · next h =>
      have hneq : p ≠ q := by
        intro he
        subst q
        exact h (mayBeOddPrime_of_prime hprime)
      obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := hq
      exact ih ⟨a + 1, by omega⟩ (by omega)

def tailPrimeFloor (p : ℕ) : ℕ → List ℕ
  | 0 => []
  | r + 1 =>
    let q := firstAllowedOdd p 32
    q :: tailPrimeFloor (q + 2) r

theorem tailPrimeFloor_length (p r : ℕ) : (tailPrimeFloor p r).length = r := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih => simp only [tailPrimeFloor, List.length_cons, ih]

theorem tailPrimeFloor_gt_one {p : ℕ} (hp : 1 < p) (r : ℕ) :
    ∀ q ∈ tailPrimeFloor p r, 1 < q := by
  induction r generalizing p with
  | zero => simp [tailPrimeFloor]
  | succ r ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp.trans_le (firstAllowedOdd_ge _ _)
    · apply ih (hp.trans_le ((firstAllowedOdd_ge _ _).trans (Nat.le_add_right _ _))) _ hq

theorem tailPrimeFloor_correct {p : ℕ} (hp : Odd p) {xs : Coordinates} (ht : TailFits p xs)
    (r : ℕ) : RankFloor (tailPrimeFloor p r) xs := by
  induction r generalizing p xs with
  | zero => trivial
  | succ r ih =>
    cases xs with
    | nil => trivial
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hlo, _, hprime, hodd, _, ht'⟩ := ht
      have hfirst := firstAllowedOdd_le_prime hp hodd hprime hlo 32
      have hodd' : Odd (firstAllowedOdd p 32 + 2) := by
        obtain ⟨k, hk⟩ := firstAllowedOdd_odd hp 32
        exact ⟨k + 1, by omega⟩
      exact ⟨hfirst, ih hodd' (tailFits_weaken (by omega) ht')⟩

private theorem tailFits_prime_pos {p : ℕ} {xs : Coordinates} (ht : TailFits p xs) :
    ∀ x ∈ xs, x.1.Prime ∧ 0 < x.2 := by
  induction xs generalizing p with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    obtain ⟨_, _, hq, _, he, htail⟩ := ht
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨hq, he⟩
    · exact ih htail y hy

theorem tailPrimeFloor_product_le {p : ℕ} (hp : Odd p) {xs : Coordinates} (ht : TailFits p xs)
    {r : ℕ} (hr : r ≤ xs.length) : (tailPrimeFloor p r).prod ≤ number xs := by
  exact number_ge_floor_product (tailPrimeFloor_correct hp ht _)
    (by simpa only [tailPrimeFloor_length] using hr) (tailFits_prime_pos ht)

theorem closeBelow_of_ranked_minimum_ge {b : Box} {B : ℕ} (hodd : Odd b.next)
    (hB : B ≤ number b.minimum * (tailPrimeFloor b.next b.remaining).prod) : b.ClosedBelow B := by
  intro xs ys ⟨hf, ht, hy⟩ hcoord hlt _ _
  have hx := Nat.le_of_dvd (number_pos (primeCoordinates_left hcoord).1) (minimum_dvd hf)
  have hy' := tailPrimeFloor_product_le hodd ht hy.ge
  rw [number_append] at hlt
  exact hlt.not_ge (hB.trans (Nat.mul_le_mul hx hy'))

def rankedUpperNum (b : Box) : ℕ :=
  (b.slots.map Slot.upperNum).prod * (tailPrimeFloor b.next b.remaining).prod

def rankedUpperDen (b : Box) : ℕ :=
  (b.slots.map Slot.upperDen).prod * ((tailPrimeFloor b.next b.remaining).map (· - 1)).prod

private theorem ranked_indices_eq {ps : List ℕ} (h : ∀ p ∈ ps, 1 < p) :
    (ps.map limitingIndex).prod = (ps.prod : ℚ) / (((ps.map (· - 1)).prod : ℕ) : ℚ) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp : 1 ≤ p := (h p (by simp)).le.trans (by omega)
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [ih (fun q hq => h q (by simp [hq])), ← div_mul_div_comm, limitingIndex, Nat.cast_sub hp]
    simp

private theorem ranked_floor_den_pos {ps : List ℕ} (h : ∀ p ∈ ps, 1 < p) :
    0 < (ps.map (· - 1)).prod := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    have hp := h p (by simp)
    exact Nat.mul_pos (by omega : 0 < p - 1) (ih (fun q hq => h q (by simp [hq])))

theorem close_of_ranked_upper {b : Box} (hnext : 1 < b.next) (hodd : Odd b.next)
    (hbound : rankedUpperNum b ≤ 2 * rankedUpperDen b) : b.Closed := by
  intro xs ys ⟨hslots, htail, hlen⟩ hvalid hw _
  let ps := tailPrimeFloor b.next b.remaining
  have hp : ∀ q ∈ ps, 1 < q := tailPrimeFloor_gt_one hnext _
  have hslot (s : Slot) (hs : s ∈ b.slots) : 1 < s.prime := by
    obtain ⟨x, _, hx⟩ := exists_fit_of_mem hslots hs
    rw [hx.2.1]
    exact hx.1.one_lt
  have hden : 0 < rankedUpperDen b := Nat.mul_pos (slot_den_pos hslot) (ranked_floor_den_pos hp)
  have hupper : (b.slots.map Slot.upper).prod * (ps.map limitingIndex).prod ≤ 2 := by
    rw [slot_upper_eq hslot, ranked_indices_eq hp, div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul]
    change (rankedUpperNum b : ℚ) / (rankedUpperDen b : ℚ) ≤ 2
    rw [div_le_iff₀ (by exact_mod_cast hden)]
    exact_mod_cast hbound
  have hrat := floorIndex_upper (tailPrimeFloor_correct hodd htail b.remaining)
    (by simpa only [tailPrimeFloor_length] using hlen.le) hp
  have hle : ((xs ++ ys).map (fun x => index x.1 x.2)).prod ≤ 2 := by
    rw [List.map_append, List.prod_append]
    exact (mul_le_mul (slot_prod_upper hslots) hrat (coordinate_prod_nonneg _)
      ((coordinate_prod_nonneg _).trans (slot_prod_upper hslots))).trans hupper
  rw [coordinate_index_eq, divisorSum_eq hvalid, ← Nat.abundancyIndex] at hle
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge hle

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem closeBelow_fix_slot_of_size {b : Box} {B i : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hf : s.fixed = false) (hodd : Odd b.next)
    (hB : B ≤ number ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).minimum *
      (tailPrimeFloor b.next b.remaining).prod)
    (hfixed : ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B) :
    b.ClosedBelow B :=
  closeBelow_split_slot hi hf hfixed (closeBelow_of_ranked_minimum_ge hodd hB)

def sizeFixedSlot (B : ℕ) (b : Box) : Option (ℕ × Slot) :=
  let floor := (tailPrimeFloor b.next b.remaining).prod
  ((List.range b.slots.length).filterMap fun i => b.slots[i]?.map fun s => (i, s)).find?
    fun (i, s) => !s.fixed &&
      decide (B ≤ number ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).minimum * floor)

theorem sizeFixedSlot_closes {B i : ℕ} {b : Box} {s : Slot}
    (h : sizeFixedSlot B b = some (i, s)) (hodd : Odd b.next)
    (hfixed : ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B) :
    b.ClosedBelow B := by
  unfold sizeFixedSlot at h
  have hmem := List.find?_some h
  have hprune := List.mem_of_find?_eq_some h
  obtain ⟨j, _, hslot⟩ := List.mem_filterMap.mp hprune
  obtain ⟨u, hu, he⟩ := Option.map_eq_some_iff.mp hslot
  cases he
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hmem
  exact closeBelow_fix_slot_of_size hu hmem.1 hodd hmem.2 hfixed

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def exponentBudget (B : ℕ) (b : Box) : ℕ :=
  (B - 1) / (number b.minimum * (tailPrimeFloor b.next b.remaining).prod)

private def floorSlot (p : ℕ) : Slot := ⟨p, 1, false⟩

def exponentCapSlot (R : ℕ) (s : Slot) : ℕ × ℕ :=
  (s.prime, if s.fixed then s.exponent else s.exponent + Nat.log s.prime R)

def exponentCapSlots (b : Box) : List Slot :=
  b.slots ++ (tailPrimeFloor b.next b.remaining).map floorSlot

def exponentCapCoordinates (B : ℕ) (b : Box) : Coordinates :=
  (exponentCapSlots b).map (exponentCapSlot (exponentBudget B b))

def exponentCapOk (B : ℕ) (b : Box) : Bool :=
  let cs := exponentCapCoordinates B b
  decide (divisorSum cs ≤ 2 * number cs)

private theorem index_succ_of_pos {p e : ℕ} (hp : 0 < p) :
    index p (e + 1) = index p e + 1 / (p : ℚ) ^ (e + 1) := by
  have hsum : powerSum p (e + 1) = p * powerSum p e + 1 := by
    simp only [powerSum_eq_sum]
    exact geom_sum_succ
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold index
  rw [hsum, Nat.cast_add, Nat.cast_mul, Nat.cast_one, add_div, pow_succ',
    mul_div_mul_left _ _ hp0]

private theorem index_mono_exponent {p : ℕ} (hp : 0 < p) : Monotone (index p) := by
  apply monotone_nat_of_le_succ
  intro e
  rw [index_succ_of_pos hp]
  exact le_add_of_nonneg_right (by positivity)

private theorem index_antitone_base {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) (e : ℕ) :
    index q e ≤ index p e := by
  induction e with
  | zero => simp [index, powerSum]
  | succ e ih =>
    rw [index_succ_of_pos hp, index_succ_of_pos (hp.trans_le hpq)]
    have hpR : (0 : ℚ) < p := by exact_mod_cast hp
    have hpqR : (p : ℚ) ≤ q := by exact_mod_cast hpq
    exact add_le_add ih (one_div_le_one_div_of_le (pow_pos hpR _)
      (pow_le_pow_left₀ hpR.le hpqR _))

def NumericalFit (s : Slot) (x : ℕ × ℕ) : Prop :=
  1 < s.prime ∧ s.prime ≤ x.1 ∧ s.exponent ≤ x.2 ∧ (s.fixed = true → s.exponent = x.2)

theorem index_le_of_numericalFit {s : Slot} {x : ℕ × ℕ} {e : ℕ}
    (hx : NumericalFit s x) (he : x.2 ≤ e) : index x.1 x.2 ≤ index s.prime e :=
  have hp : 0 < s.prime := Nat.zero_lt_one.trans hx.1
  (index_antitone_base hp hx.2.1 _).trans (index_mono_exponent hp he)

private theorem numericalFit_of_slotFits {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) : List.Forall₂ NumericalFit ss xs := by
  apply h.imp
  intro s x hx
  obtain ⟨hp, hq, he, hfix⟩ := hx
  exact ⟨hq ▸ hp.one_lt, hq.le, he, hfix⟩

private theorem numericalFit_of_rankFloor {ps : List ℕ} {xs : Coordinates} {p : ℕ}
    (hr : RankFloor ps xs) (hl : ps.length = xs.length)
    (hps : ∀ q ∈ ps, 1 < q) (ht : TailFits p xs) :
    List.Forall₂ NumericalFit (ps.map floorSlot) xs := by
  induction ps generalizing xs p with
  | nil =>
    have hx : xs = [] := List.length_eq_zero_iff.mp hl.symm
    subst xs
    exact .nil
  | cons q ps ih =>
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      obtain ⟨t, e⟩ := x
      obtain ⟨hle, htail⟩ := hr
      obtain ⟨_, _, _, _, he, ht'⟩ := ht
      exact .cons ⟨hps q (by simp), hle, he, by simp [floorSlot]⟩
        (ih htail (by simpa using hl) (fun q' hq' => hps q' (List.mem_cons_of_mem _ hq')) ht')

private theorem numericalFit_pow_le {s : Slot} {x : ℕ × ℕ} (h : NumericalFit s x) :
    s.prime ^ s.exponent ≤ x.1 ^ x.2 :=
  (Nat.pow_le_pow_right (Nat.zero_lt_one.trans h.1) h.2.2.1).trans
    (Nat.pow_le_pow_left h.2.1 _)

private theorem numericalFit_minimum_pos_le {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ NumericalFit ss xs) :
    0 < number (ss.map Slot.minimum) ∧ number (ss.map Slot.minimum) ≤ number xs := by
  induction h with
  | nil => exact ⟨Nat.one_pos, le_rfl⟩
  | @cons s x ss xs hx _ ih =>
    simp only [List.map_cons, number_cons, Slot.minimum]
    exact ⟨Nat.mul_pos (pow_pos (Nat.zero_lt_one.trans hx.1) _) ih.1,
      Nat.mul_le_mul (numericalFit_pow_le hx) ih.2⟩

private theorem numericalFit_cap {ss : List Slot} {xs : Coordinates} {R : ℕ}
    (h : List.Forall₂ NumericalFit ss xs)
    (hsize : number xs < number (ss.map Slot.minimum) * (R + 1)) :
    List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot R s).2) ss xs := by
  induction h with
  | nil => exact .nil
  | @cons s x ss xs hx ht ih =>
    simp only [List.map_cons, number_cons, Slot.minimum] at hsize
    have htail := numericalFit_minimum_pos_le ht
    have hp : 0 < s.prime := Nat.zero_lt_one.trans hx.1
    have hsizeTail : number xs < number (ss.map Slot.minimum) * (R + 1) := by
      apply Nat.lt_of_mul_lt_mul_left (a := s.prime ^ s.exponent)
      rw [← Nat.mul_assoc]
      exact (Nat.mul_le_mul_right _ (numericalFit_pow_le hx)).trans_lt hsize
    have hpower : s.prime ^ (x.2 - s.exponent) ≤ R := by
      by_contra! hh
      have hmul : (s.prime ^ s.exponent * number (ss.map Slot.minimum)) *
          s.prime ^ (x.2 - s.exponent) ≤ x.1 ^ x.2 * number xs := by
        calc
          _ = s.prime ^ x.2 * number (ss.map Slot.minimum) := by
            rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le hx.2.2.1]
          _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left hx.2.1 _) htail.2
      exact hsize.not_ge ((Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hh)).trans hmul)
    have he : x.2 ≤ (exponentCapSlot R s).2 := by
      cases hf : s.fixed
      · have hh := Nat.le_log_of_pow_le hx.1 hpower
        simp only [exponentCapSlot, hf, Bool.false_eq_true, if_false]
        have hle := hx.2.2.1
        omega
      · simp [exponentCapSlot, hf, hx.2.2.2 hf]
    exact .cons ⟨hx, he⟩ (ih hsizeTail)

private theorem indices_le_exponentCap {ss : List Slot} {xs : Coordinates} {R : ℕ}
    (h : List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot R s).2) ss xs) :
    (xs.map (fun x => index x.1 x.2)).prod ≤
      ((ss.map (exponentCapSlot R)).map (fun x => index x.1 x.2)).prod := by
  induction h with
  | nil => simp
  | @cons s x ss xs hx _ ih =>
    have hhead : index x.1 x.2 ≤ index (exponentCapSlot R s).1 (exponentCapSlot R s).2 :=
      index_le_of_numericalFit hx.1 hx.2
    simp only [List.map_cons, List.prod_cons]
    exact mul_le_mul hhead ih (coordinate_prod_nonneg xs) (index_nonneg _ _)

theorem numericalFit_of_matches {b : Box} {xs ys : Coordinates}
    (hnext : 1 < b.next) (hodd : Odd b.next) (hmatch : b.Matches xs ys) :
    List.Forall₂ NumericalFit (exponentCapSlots b) (xs ++ ys) := by
  obtain ⟨hslots, ht, hl⟩ := hmatch
  exact List.rel_append (numericalFit_of_slotFits hslots)
    (numericalFit_of_rankFloor (tailPrimeFloor_correct hodd ht b.remaining)
      ((tailPrimeFloor_length b.next b.remaining).trans hl.symm)
      (tailPrimeFloor_gt_one hnext _) ht)

theorem exponentCapSlots_minimum_eq (b : Box) :
    number ((exponentCapSlots b).map Slot.minimum) =
      number b.minimum * (tailPrimeFloor b.next b.remaining).prod := by
  simp only [exponentCapSlots, Box.minimum, List.map_append, number_append]
  congr 1
  generalize tailPrimeFloor b.next b.remaining = ps
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons, number_cons, List.prod_cons, Slot.minimum, floorSlot,
      pow_one, ih]

private theorem match_capped_numericalFit {b : Box} {B : ℕ} {xs ys : Coordinates}
    (hnext : 1 < b.next) (hodd : Odd b.next) (hmatch : b.Matches xs ys)
    (hsize : number (xs ++ ys) < B) :
    List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot (exponentBudget B b) s).2)
      (exponentCapSlots b) (xs ++ ys) := by
  let ps := tailPrimeFloor b.next b.remaining
  let ss := exponentCapSlots b
  let A := number b.minimum * ps.prod
  let R := exponentBudget B b
  have hfit : List.Forall₂ NumericalFit ss (xs ++ ys) := numericalFit_of_matches hnext hodd hmatch
  have hAeq : number (ss.map Slot.minimum) = A := exponentCapSlots_minimum_eq b
  have hA : 0 < A := hAeq ▸ (numericalFit_minimum_pos_le hfit).1
  have hnextSize : B - 1 < A * (R + 1) := by
    rw [Nat.mul_comm, ← Nat.div_lt_iff_lt_mul hA]
    exact Nat.lt_succ_self _
  have hR : number (xs ++ ys) < number (ss.map Slot.minimum) * (R + 1) := by
    rw [hAeq]
    omega
  exact numericalFit_cap hfit hR

theorem abundancyIndex_le_exponentCap_of_matches_below {b : Box} {B : ℕ} {xs ys : Coordinates}
    (hnext : 1 < b.next) (hodd : Odd b.next) (hmatch : b.Matches xs ys)
    (hcoords : PrimeCoordinates (xs ++ ys)) (hsize : number (xs ++ ys) < B) :
    (number (xs ++ ys)).abundancyIndex ≤
      (divisorSum (exponentCapCoordinates B b) : ℚ) / (number (exponentCapCoordinates B b) : ℚ) := by
  have h := indices_le_exponentCap (match_capped_numericalFit hnext hodd hmatch hsize)
  change _ ≤ ((exponentCapCoordinates B b).map (fun x => index x.1 x.2)).prod at h
  rw [coordinate_index_eq, coordinate_index_eq, divisorSum_eq hcoords, ← Nat.abundancyIndex] at h
  exact h

theorem closeBelow_of_exponentCap {b : Box} {B : ℕ} (hnext : 1 < b.next) (hodd : Odd b.next)
    (hcap : divisorSum (exponentCapCoordinates B b) ≤ 2 * number (exponentCapCoordinates B b)) :
    b.ClosedBelow B := by
  intro xs ys hmatch hcoords hsize hw _
  have h := abundancyIndex_le_exponentCap_of_matches_below hnext hodd hmatch hcoords hsize
  let z := (number (exponentCapCoordinates B b) : ℚ)
  have hz : 0 ≤ z := by positivity
  have hh : (divisorSum (exponentCapCoordinates B b) : ℚ) ≤ 2 * z := by
    dsimp only [z]
    exact_mod_cast hcap
  have hle : (divisorSum (exponentCapCoordinates B b) : ℚ) / z ≤ 2 := by
    refine (div_le_div_of_nonneg_right hh hz).trans ?_
    by_cases h0 : z = 0
    · simp [h0]
    · simp [h0]
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge (h.trans hle)

theorem exponentCapOk_closes {b : Box} {B : ℕ} (hnext : 1 < b.next) (hodd : Odd b.next)
    (h : exponentCapOk B b = true) : b.ClosedBelow B :=
  closeBelow_of_exponentCap hnext hodd (of_decide_eq_true h)

private def freezeSlot (R : ℕ) (s : Slot) : Slot :=
  {s with fixed := s.fixed || decide (R < s.prime)}

def freezeSizeSlots (B : ℕ) (b : Box) : Box :=
  {b with slots := b.slots.map (freezeSlot (exponentBudget B b))}

private theorem slots_fit_frozen {ss : List Slot} {xs : Coordinates} {R : ℕ}
    (hf : List.Forall₂ Slot.Fits ss xs)
    (hcap : List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot R s).2) ss xs) :
    List.Forall₂ Slot.Fits (ss.map (freezeSlot R)) xs := by
  induction hf with
  | nil => exact .nil
  | @cons s x ss xs hs _ ih =>
    cases hcap with
    | cons hc hcs =>
      refine .cons ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩ (ih hcs)
      intro hfix
      change (s.fixed || decide (R < s.prime)) = true at hfix
      obtain hf | hsmall := Bool.or_eq_true_iff.mp hfix
      · exact hs.2.2.2 hf
      · have hlog : Nat.log s.prime R = 0 := Nat.log_of_lt (of_decide_eq_true hsmall)
        apply Nat.le_antisymm hs.2.2.1
        have hre := hc.2
        simp only [exponentCapSlot, hlog, Nat.add_zero, ite_self] at hre
        exact hre

theorem freezeSizeSlots_closes {B : ℕ} {b : Box} (hnext : 1 < b.next) (hodd : Odd b.next)
    (h : (freezeSizeSlots B b).ClosedBelow B) : b.ClosedBelow B := by
  intro xs ys hmatch hcoords hsize hw hproper
  have hslots := List.forall₂_take b.slots.length
    (match_capped_numericalFit hnext hodd hmatch hsize)
  rw [hmatch.1.length_eq] at hslots
  have hx : (exponentCapSlots b).take xs.length = b.slots := by
    rw [← hmatch.1.length_eq]
    simp [exponentCapSlots]
  rw [hx, List.take_left] at hslots
  exact h xs ys ⟨slots_fit_frozen hmatch.1 hslots, hmatch.2⟩ hcoords hsize hw hproper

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
  let mask := 2 ^ (b + 1 - a) - 1
  decide (((subsetBits ds >>> a) &&& mask) = mask)

theorem cover_of_bitIntervalOk {ds : List ℕ} {a b : ℕ}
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

def mergeDivisors : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if x ≤ y then x :: mergeDivisors fuel xs (y :: ys)
    else y :: mergeDivisors fuel (x :: xs) ys

def sortDivisors : ℕ → List ℕ → List ℕ
  | 0, ds => ds
  | _ + 1, [] => []
  | _ + 1, [d] => [d]
  | fuel + 1, ds =>
    let (lo, hi) := ds.splitAt (ds.length / 2)
    mergeDivisors ds.length (sortDivisors fuel lo) (sortDivisors fuel hi)

private def divisorLayers (p : ℕ) (ds : List ℕ) : ℕ → ℕ → List ℕ
  | 0, w => ds.map (· * w)
  | e + 1, w =>
    let scale := ds.map (· * w)
    let rest := divisorLayers p ds e (w * p)
    mergeDivisors (ds.length * (e + 2)) scale rest

def sortedDivisors : Coordinates → List ℕ
  | [] => [1]
  | (p, e) :: fs => divisorLayers p (sortedDivisors fs) e 1

def smallPrefix : ℕ → List ℕ → List ℕ
  | _, [] => []
  | room, d :: ds => if d ≤ room then d :: smallPrefix (room - d) ds else []

def highestPresent : ℕ → ℕ → ℕ → ℕ
  | 0, _, lo => lo
  | fuel + 1, bits, lo =>
    let mid := lo + 2 ^ fuel
    if bits >>> mid = 0 then highestPresent fuel bits lo
    else highestPresent fuel bits mid

def effectiveLow (bits total : ℕ) : ℕ :=
  let mask := 2 ^ (total / 2 + 1) - 1
  let missing := mask ^^^ (mask &&& bits)
  if missing = 0 then 0 else highestPresent 10 missing 0 + 1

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

def bestDeletionBound (ss : List Slot) (stop : ℕ) : Option (ℕ × ℕ) :=
  let fs := ss.map Slot.minimum
  (List.range ss.length).foldl (fun best i =>
    let ds := decrement fs i
    let z := number ds
    let t := divisorSum ds
    let d := 2 * z - t
    let jump := if d = 0 then stop else min stop (t / d + 1)
    if z < number fs && (best.map Prod.snd).getD 0 < jump then some (i, jump) else best) none

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def nextThreshold (b : Box) : ℕ :=
  let n := number b.minimum
  let s := divisorSum b.minimum
  let bound := s / (2 * n - s)
  2 * ((bound + 1) / 2) + 1

theorem nextThreshold_odd (b : Box) : Odd (nextThreshold b) :=
  ⟨_, rfl⟩

theorem threshold_odd_product_le {b : Box} {q : ℕ} (hq : Odd q)
    (hlt : q < nextThreshold b)
    (hdef : divisorSum b.minimum < 2 * number b.minimum) :
    (2 * number b.minimum - divisorSum b.minimum) * q ≤ divisorSum b.minimum := by
  let d := 2 * number b.minimum - divisorSum b.minimum
  have hd : 0 < d := Nat.sub_pos_of_lt hdef
  let k := divisorSum b.minimum / d
  have hqk : q ≤ k := by
    obtain ⟨a, ha⟩ := hq
    change q < 2 * ((k + 1) / 2) + 1 at hlt
    omega
  exact (Nat.mul_le_mul_left d hqk).trans (Nat.mul_div_le _ _)

def chooseWideSlot (b : Box) : Option ℕ :=
  let num := (b.slots.map Slot.upperNum).prod
  let den := (b.slots.map Slot.upperDen).prod
  let limit := if b.remaining = 1 then
      if num < 2 * den && (2 * den - 1) / (2 * den - num) - b.next < 20
      then b.next else 0
    else if b.remaining = 2 && 100 < b.next then b.next * b.next else b.next
  ((b.slots.zipIdx.filter (fun (s, _) => !s.fixed)).foldl
    (fun best (s, i) =>
      let key := s.prime ^ (s.exponent + 1)
      if (limit = 0 || b.remaining = 0 || key < limit) &&
        key < best.1
      then (key, some i) else best)
    (b.slots.foldl (fun n s => max n (s.prime ^ (s.exponent + 1) + 1)) 1, none)).2

end OddWeirdSubproblems

namespace OddWeirdSubproblems

structure LiteralInterval where
  seed : List ℕ
  growth : List ℕ
  low : ℕ
  seedHigh : ℕ
  multiple : ℕ
  shift : ℕ

def literalIntervalOk (n s first stop : ℕ) (a : LiteralInterval) : Bool :=
  let high := a.seedHigh + a.growth.sum
  let slope := 2 * n - s + a.multiple
  divisorListOk n (a.seed ++ a.growth) &&
  bitIntervalOk a.seed a.low a.seedHigh &&
  growIntervalOk a.low a.seedHigh a.growth &&
  decide (s ≤ 2 * n ∧ (a.multiple = 0 ∨ (a.multiple ∣ n ∧ a.multiple < n)) ∧
    (a.shift = 0 ∨ a.shift = n) ∧
    s ≤ high + a.shift + slope * first ∧ a.low + a.shift + slope * (stop - 1) ≤ s)

theorem literalIntervalOk_closes {ss : List Slot} {first stop : ℕ} {a : LiteralInterval}
    (h : literalIntervalOk (number (ss.map Slot.minimum)) (divisorSum (ss.map Slot.minimum))
      first stop a = true) : HeadRangeClosed ss 0 first stop := by
  simp only [literalIntervalOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact headRange_squarefree rfl rfl h.2.1 h.2.2.1 h.2.2.2.1
    (cover_of_validated_growth h.1.1.1 h.1.1.2 h.1.2) h.2.2.2.2.1 h.2.2.2.2.2

inductive SweepAction where
  | nonprimitive (i stop : ℕ)
  | interval (stop : ℕ) (cert : LiteralInterval)
  | composite (stop : ℕ)
  | point (witness : List ℕ)

def SweepAction.stop (first : ℕ) : SweepAction → ℕ
  | .nonprimitive _ stop | .interval stop _ | .composite stop => stop
  | .point _ => first + 1

def sweepActionOk (ss : List Slot) (first : ℕ) : SweepAction → Bool
  | .nonprimitive i stop =>
    let fs := ss.map Slot.minimum
    let ds := decrement fs i
    let z := number ds
    let t := divisorSum ds
    decide (i < ss.length ∧ z < number fs ∧ (2 * z - t) * (stop - 1) ≤ t)
  | .interval stop cert =>
    let fs := ss.map Slot.minimum
    literalIntervalOk (number fs) (divisorSum fs) first stop cert
  | .composite stop =>
    (List.range (stop - first)).all
      (fun j => decide ((first + j) % 2 = 0) || !mayBeOddPrime (first + j))
  | .point ds =>
    let b : Box := ⟨ss ++ [⟨first, 1, false⟩], first + 2, 0⟩
    decide (2 * number b.minimum ≤ divisorSum b.minimum) &&
      minimumOk (fun _ => ds) b

theorem sweepActionOk_closes {ss : List Slot} {first : ℕ} {a : SweepAction}
    (h : sweepActionOk ss first a = true) : HeadRangeClosed ss 0 first (a.stop first) := by
  cases a with
  | nonprimitive i stop =>
    simp only [sweepActionOk, decide_eq_true_eq] at h
    exact headRange_decrement_nondeficient h.1 rfl rfl h.2.1 h.2.2
  | interval stop cert =>
    exact literalIntervalOk_closes h
  | composite stop =>
    simp only [sweepActionOk, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at h
    intro q hlo hhi hp ho
    change q < stop at hhi
    have hno := h (q - first) (List.mem_range.mpr (by omega))
    rw [show first + (q - first) = q by omega] at hno
    rcases hno with he | hnp
    · obtain ⟨k, hk⟩ := ho
      omega
    · exact (Bool.false_ne_true (hnp.symm.trans (mayBeOddPrime_of_prime hp))).elim
  | point ds =>
    simp only [sweepActionOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact headRange_single (fun _ _ => minimumOk_closes h.1 h.2)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def divisorsAtMost : Coordinates → ℕ → List ℕ
  | [], B => if 1 ≤ B then [1] else []
  | (p, e) :: fs, B =>
    (List.range (e + 1)).flatMap (fun i =>
      let w := p ^ i
      if w ≤ B then (divisorsAtMost fs (B / w)).map (fun d => d * w)
      else [])

def cappedExponent (p cap : ℕ) : ℕ → ℕ
  | 0 => 0
  | e + 1 => if p ^ (e + 1) ≤ cap then e + 1 else cappedExponent p cap e

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def readVarNat : ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, _ | _, [] => none
  | fuel + 1, b :: bs =>
    if b < 128 then some (b, bs)
    else (readVarNat fuel bs).map (fun (n, rest) => (b % 128 + 128 * n, rest))

def readNatList : ℕ → List ℕ → Option (List ℕ × List ℕ)
  | 0, rest => some ([], rest)
  | n + 1, bs => do
    let (value, tail) ← readVarNat 64 bs
    let (values, rest) ← readNatList n tail
    pure (value :: values, rest)

def readLengthPrefixed (bs : List ℕ) : Option (List ℕ × List ℕ) := do
  let (n, rest) ← readVarNat 64 bs
  readNatList n rest

private def readPackedBytes : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, n, v, tail => (List.range n).foldr (fun i acc => ((v >>> (8 * i)) % 256) :: acc) tail
  | fuel + 1, n, v, tail =>
    if n ≤ 8 then readPackedBytes 0 n v tail
    else
      let mid := n / 2
      let bits := 8 * mid
      readPackedBytes fuel mid (v % (1 <<< bits))
        (readPackedBytes fuel (n - mid) (v >>> bits) tail)

def bytesFromNat (n v : ℕ) : List ℕ := readPackedBytes 16 n v []

private def readLittleBytes : ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, data => some (0, data)
  | _ + 1, [] => none
  | n + 1, byte :: data => do
    let (value, rest) ← readLittleBytes n data
    pure (byte + (value <<< 8), rest)

private def copyPacked (value size distance count : ℕ) : ℕ :=
  let chunk := value >>> (8 * (size - distance))
  let wholeBytes := count - count % distance
  let whole := chunk * (((1 <<< (8 * wholeBytes)) - 1) / ((1 <<< (8 * distance)) - 1))
  let remainder := chunk % (1 <<< (8 * (count % distance)))
  whole + (remainder <<< (8 * wholeBytes))

def expandPackedTokens : ℕ → List ℕ → ℕ → ℕ → Option (List ℕ)
  | _, [], size, value => some (bytesFromNat size value)
  | 0, _ :: _, _, _ => none
  | fuel + 1, token :: data, size, value => do
    let (arg, rest) ← readVarNat 64 data
    if token = 0 then
      let (chunk, rest) ← readLittleBytes arg rest
      expandPackedTokens fuel rest (size + arg) (value + (chunk <<< (8 * size)))
    else if token = 1 && 0 < arg && arg ≤ size then
      let (count, rest) ← readVarNat 64 rest
      let chunk := copyPacked value size arg count
      expandPackedTokens fuel rest (size + count) (value + (chunk <<< (8 * size)))
    else none

def decodeInterval (bs : List ℕ) : Option (LiteralInterval × List ℕ) := do
  let (seed, rest) ← readLengthPrefixed bs
  let (growth, rest) ← readLengthPrefixed rest
  let (lo, rest) ← readVarNat 64 rest
  let (hi, rest) ← readVarNat 64 rest
  let (h, rest) ← readVarNat 64 rest
  let (c, rest) ← readVarNat 64 rest
  pure (⟨seed, growth, lo, hi, h, c⟩, rest)

def decodeSweepAction : List ℕ → Option (SweepAction × List ℕ)
  | [] => none
  | 0 :: rest => do
    let (i, rest) ← readVarNat 64 rest
    let (stop, rest) ← readVarNat 64 rest
    pure (.nonprimitive i stop, rest)
  | 1 :: rest => do
    let (stop, rest) ← readVarNat 64 rest
    let (cert, rest) ← decodeInterval rest
    pure (.interval stop cert, rest)
  | 2 :: rest => do
    let (stop, rest) ← readVarNat 64 rest
    pure (.composite stop, rest)
  | 3 :: rest => do
    let (ds, rest) ← readLengthPrefixed rest
    pure (.point ds, rest)
  | _ => none

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def minimumNeedsWitness (b : Box) : Bool := !minimumOk (fun _ => []) b

structure PointReplay where
  verify : Box → List ℕ → Option (List ℕ)
  sound : ∀ {b data tail}, verify b data = some tail → b.Closed

def PointReplay.ofDivisors (read : Box → List ℕ → Option (List ℕ × List ℕ)) : PointReplay where
  verify b data := do
    let (ds, tail) ← read b data
    if witnessOk (number b.minimum) (divisorSum b.minimum) ds then some tail else none
  sound := by
    intro b data tail h
    obtain ⟨⟨ds, tail'⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · exact witnessOk_closes ‹_›
    · contradiction

def consumeMinimum (checkPoint : PointReplay) (b : Box) (data : List ℕ) : Option (List ℕ) :=
  if minimumNeedsWitness b then checkPoint.verify b data else some data

theorem consumeMinimum_closes
    {readPoint : PointReplay} {b : Box} {data tail : List ℕ}
    (hnd : 2 * number b.minimum ≤ divisorSum b.minimum)
    (h : consumeMinimum readPoint b data = some tail) : b.Closed := by
  unfold consumeMinimum minimumNeedsWitness at h
  split at h
  · exact readPoint.sound h
  · next hn =>
    have hm : minimumOk (fun _ => []) b = true := by simpa using hn
    exact minimumOk_closes hnd hm

def divisorOfRank (rank : ℕ) (xs : Coordinates) : ℕ :=
  let result := xs.reverse.foldl (fun (r, value) (p, e) =>
    (r / (e + 1), value * p ^ (r % (e + 1)))) (rank, 1)
  result.2

def rankDivisorList (fs : Coordinates) (gaps : List ℕ) : List ℕ :=
  let result := gaps.foldl (fun (previous, ds) gap =>
    let rank := previous + gap
    (rank, divisorOfRank (rank - 1) fs :: ds)) (0, [])
  sortDivisors 20 result.2

def decodeRankDivisors (fs : Coordinates) (bs : List ℕ) :
    Option (List ℕ × List ℕ) := do
  let (ds, rest) ← readLengthPrefixed bs
  pure (rankDivisorList fs ds, rest)

abbrev SweepReader := Box → ℕ → ℕ → List ℕ → Option (SweepAction × List ℕ)

structure SweepVerifier where
  run : Box → ℕ → ℕ → List ℕ → Option (ℕ × List ℕ)
  sound : ∀ {b first top data stop tail}, run b first top data = some (stop, tail) →
    HeadRangeClosed b.slots 0 first stop

def SweepVerifier.ofActions (reader : SweepReader) : SweepVerifier where
  run b first top data := do
    let (a, rest) ← reader b first top data
    if sweepActionOk b.slots first a then some (a.stop first, rest) else none
  sound := by
    intro b first top data stop tail h
    obtain ⟨⟨a, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · have he : a.stop first = stop := by simpa using congrArg (Option.map Prod.fst) h
      exact he ▸ sweepActionOk_closes ‹_›
    · contradiction

def consumeSweep (readSweep : SweepVerifier) (b : Box) (stop : ℕ) : ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, first, data => if stop ≤ first then some data else none
  | fuel + 1, first, data =>
    if stop ≤ first then none else do
      let (next, rest) ← readSweep.run b first stop data
      if first < next then
        consumeSweep readSweep b stop fuel next rest
      else none

theorem consumeSweep_closes {readSweep : SweepVerifier} {b : Box} {stop fuel first : ℕ}
    {data tail : List ℕ} (h : consumeSweep readSweep b stop fuel first data = some tail) :
    HeadRangeClosed b.slots 0 first stop := by
  induction fuel generalizing first data with
  | zero =>
    simp only [consumeSweep] at h
    split at h
    · intro q hlo hhi
      omega
    · contradiction
  | succ fuel ih =>
    simp only [consumeSweep] at h
    split at h
    · contradiction
    · next hl =>
      obtain ⟨⟨next, rest⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · exact headRange_join (readSweep.sound ha) (ih h)
      · contradiction

def consumeWholeSweep (readSweep : SweepVerifier) (b : Box) (stop : ℕ) (data : List ℕ) : Option (List ℕ) := do
  let (count, rest) ← readVarNat 64 data
  match bestDeletionBound b.slots stop with
  | some (i, jump) =>
    if b.next < jump then
      if sweepActionOk b.slots b.next (.nonprimitive i jump) then
        consumeSweep readSweep b stop count jump rest
      else none
    else consumeSweep readSweep b stop count b.next rest
  | none => consumeSweep readSweep b stop count b.next rest

theorem consumeWholeSweep_closes {readSweep : SweepVerifier} {b : Box} {stop : ℕ} {data tail : List ℕ}
    (h : consumeWholeSweep readSweep b stop data = some tail) : HeadRangeClosed b.slots 0 b.next stop := by
  unfold consumeWholeSweep at h
  cases hd : readVarNat 64 data with
  | none => simp [hd] at h
  | some row =>
    obtain ⟨count, rest⟩ := row
    rw [hd] at h
    dsimp only at h
    split at h
    · next i jump heq =>
      split at h
      · split at h
        · exact headRange_join (sweepActionOk_closes (a := .nonprimitive i jump) ‹_›) (consumeSweep_closes h)
        · contradiction
      · exact consumeSweep_closes h
    · exact consumeSweep_closes h

structure BranchPruning where
  verify : Box → List ℕ → Option (Bool × List ℕ)
  sound : ∀ {b data tail}, verify b data = some (true, tail) → b.Closed

def BranchPruning.none : BranchPruning where
  verify _ data := some (false, data)
  sound := by
    intro _ _ _ h
    simp at h

inductive ClosedCuts : List Box → Prop
  | nil : ClosedCuts []
  | cons {b : Box} {bs : List Box} : b.Closed → ClosedCuts bs → ClosedCuts (b :: bs)

theorem ClosedCuts.closedOfMem {cuts : List Box} (hcuts : ClosedCuts cuts)
    {b : Box} (hb : b ∈ cuts) : b.Closed := by
  induction hcuts with
  | nil => simp at hb
  | cons hd _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hd
    · exact ih hb

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def boundedSweepEnd (B : ℕ) (b : Box) : ℕ :=
  min (nextThreshold b) (2 * (((B - 1) / number b.minimum + 1) / 2) + 1)

private theorem boundedSweep_closes {B : ℕ} {b : Box} {data tail : List ℕ}
    {readSweep : SweepVerifier}
    (h : consumeWholeSweep readSweep b (boundedSweepEnd B b) data = some tail)
    (hrest : ({b with next := nextThreshold b} : Box).ClosedBelow B)
    (hr : b.remaining = 1) : b.ClosedBelow B := by
  rcases b with ⟨ss, p, r⟩
  change r = 1 at hr
  subst r
  apply closeBelow_jump_next (stop := nextThreshold ⟨ss, p, 1⟩) hrest
  intro q hq hqhi hp hodd
  by_cases hcut : q < boundedSweepEnd B ⟨ss, p, 1⟩
  · exact closedBelow_of_closed (consumeWholeSweep_closes h q hq hcut hp hodd) B
  · intro xs ys hm hv hlt _ _
    have hy : ys = [] := List.length_eq_zero_iff.mp hm.2.2
    have hx := Nat.le_of_dvd (number_pos (primeCoordinates_left hv).1) (minimum_dvd hm.1)
    have hmpos : 0 < number (ss.map Slot.minimum) := by
      have hvalid := minimum_valid hm.1 (primeCoordinates_left hv)
      simp only [List.map_append, List.map_cons, List.map_nil] at hvalid
      exact number_pos (primeCoordinates_left hvalid).1
    have hu : (B - 1) / number (ss.map Slot.minimum) < q := by
      unfold boundedSweepEnd at hcut
      change ¬ q < min (nextThreshold ⟨ss, p, 1⟩)
        (2 * (((B - 1) / number (ss.map Slot.minimum) + 1) / 2) + 1) at hcut
      omega
    have hsize := Nat.lt_mul_of_div_lt hu hmpos
    rw [Nat.mul_comm] at hsize
    dsimp only at hx
    rw [List.map_append] at hx
    change number (ss.map Slot.minimum ++ [(q, 1)]) ≤ number xs at hx
    rw [number_append, number_cons] at hx
    simp only [pow_one, show number [] = 1 from rfl, mul_one] at hx
    simp only [hy, List.append_nil] at hlt
    omega

private theorem thresholdSweep_closes {B : ℕ} {b : Box} {data tail : List ℕ}
    {readSweep : SweepVerifier} {limited : Bool}
    (h : consumeWholeSweep readSweep b
      (if limited then boundedSweepEnd B b else nextThreshold b) data = some tail)
    (hrest : ({b with next := nextThreshold b} : Box).ClosedBelow B)
    (hr : b.remaining = 1) : b.ClosedBelow B := by
  cases limited
  · rcases b with ⟨ss, p, r⟩
    change r = 1 at hr
    subst r
    apply closeBelow_jump_next (stop := nextThreshold ⟨ss, p, 1⟩) hrest
    intro q hq hqhi hp hodd
    exact closedBelow_of_closed (consumeWholeSweep_closes h q hq hqhi hp hodd) B
  · exact boundedSweep_closes h hrest hr

private theorem closeBelow_skip_composites {ss : List Slot} {B p r fuel : ℕ}
    (hodd : Odd p) (h : (⟨ss, firstAllowedOdd p fuel, r + 1⟩ : Box).ClosedBelow B) :
    (⟨ss, p, r + 1⟩ : Box).ClosedBelow B :=
  closeBelow_jump_next h fun _ hlo hhi hp hq =>
    (hhi.not_ge (firstAllowedOdd_le_prime hodd hq hp hlo fuel)).elim

private def normalizeSlots (fast : Bool) (B : ℕ) (b : Box) : Box :=
  if fast then freezeSizeSlots B b else b

private theorem normalizeSlots_closedBelow {B : ℕ} {b : Box} (fast : Bool)
    (hlo : 1 < b.next) (hodd : Odd b.next)
    (h : (normalizeSlots fast B b).ClosedBelow B) : b.ClosedBelow B := by
  cases fast
  · exact h
  · exact freezeSizeSlots_closes hlo hodd h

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

structure BoundedBranchPruning (B : ℕ) where
  verify : Box → List ℕ → Option (Bool × List ℕ)
  sound : ∀ {b data tail}, verify b data = some (true, tail) → b.ClosedBelow B

def replayWithSizeLimit (limited fast : Bool) (B : ℕ) (readPoint : PointReplay) (readSweep : SweepVerifier)
    (prune : BoundedBranchPruning B) (oddSplit : OddSplitReplay)
    (cut : Box → Bool) : ℕ → Box → List ℕ → Option (List ℕ)
  | 0, _, _ => none
  | fuel + 1, b, data =>
    if cut b then some data
    else if limited && decide (B ≤ number b.minimum * (tailPrimeFloor b.next b.remaining).prod) then some data
    else if (limited && fast) && exponentCapOk B b then some data
    else
      let b := normalizeSlots (limited && fast) B b
      match (if !limited || fast then none else sizeFixedSlot B b) with
      | some (i, s) =>
        replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
          {b with slots := b.slots.set i {s with fixed := true}} data
      | none =>
        if rankedUpperNum b ≤ 2 * rankedUpperDen b then some data
        else do
          let (closed, data) ← prune.verify b data
          if closed then some data
          else do
            let (split, data) ← oddSplit.verify b data
            match split with
            | some (i, s) => do
              let data ← (if Even s.exponent then
                  replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                    {b with slots := b.slots.set i {s with fixed := true}} data
                else some data)
              replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                (raiseAfterOddExclusion b i s) data
            | none =>
              if 2 * number b.minimum ≤ divisorSum b.minimum then consumeMinimum readPoint b data
              else if 0 < b.remaining && b.next < nextThreshold b then
                (if b.remaining = 1 then consumeWholeSweep readSweep b
                    (if limited then boundedSweepEnd B b else nextThreshold b) data
                  else some data).bind
                  (replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel {b with next := nextThreshold b})
              else match (chooseWideSlot b).bind (fun i => b.slots[i]?.map (fun s => (i, s))) with
              | some (i, s) => do
                if s.fixed then none else
                  let data ← replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                    {b with slots := b.slots.set i {s with fixed := true}} data
                  replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                    {b with slots := b.slots.set i {s with exponent := s.exponent + 1}} data
              | none =>
                match b.remaining with
                | 0 => none
                | r + 1 =>
                  let q := firstAllowedOdd b.next 32
                  if b.next < q then
                    replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel ⟨b.slots, q, r + 1⟩ data
                  else do
                    let data ← replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                      ⟨b.slots, b.next + 2, r + 1⟩ data
                    if mayBeOddPrime b.next then
                      replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                        ⟨b.slots ++ [⟨b.next, 1, false⟩], b.next + 2, r⟩ data
                    else some data

theorem replayWithSizeLimit_closes
    {limited fast : Bool} {B : ℕ} {readPoint : PointReplay} {readSweep : SweepVerifier}
    {prune : BoundedBranchPruning B}
    {oddSplit : OddSplitReplay} {cut : Box → Bool} {fuel : ℕ} {b : Box} {data tail : List ℕ}
    (hcut : ∀ box, cut box = true → box.ClosedBelow B)
    (hlo : 1 < b.next) (hodd : Odd b.next)
    (h : replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel b data = some tail) :
    b.ClosedBelow B := by
  induction fuel generalizing b data tail with
  | zero => contradiction
  | succ fuel ih =>
    rw [replayWithSizeLimit] at h
    split at h
    · exact hcut b ‹_›
    split at h
    · exact closeBelow_of_ranked_minimum_ge hodd (of_decide_eq_true (Bool.and_eq_true_iff.mp ‹_›).2)
    split at h
    · exact exponentCapOk_closes hlo hodd ((Bool.and_eq_true_iff.mp ‹_›).2)
    apply normalizeSlots_closedBelow (limited && fast) hlo hodd
    have hlo' : 1 < (normalizeSlots (limited && fast) B b).next := by
      cases limited <;> cases fast <;> simpa [normalizeSlots, freezeSizeSlots] using hlo
    have hodd' : Odd (normalizeSlots (limited && fast) B b).next := by
      cases limited <;> cases fast <;> simpa [normalizeSlots, freezeSizeSlots] using hodd
    dsimp only at h
    generalize hbox : normalizeSlots (limited && fast) B b = normalized at h ⊢
    rw [hbox] at hlo' hodd'
    clear hlo hodd
    rename_i h_cut h_min h_cap
    clear h_cut h_min h_cap hbox b
    have hlo := hlo'
    have hodd := hodd'
    clear hlo' hodd'
    split at h
    · next i s hsize =>
      have hsize' : sizeFixedSlot B normalized = some (i, s) := by cases limited <;> cases fast <;> simp_all
      exact sizeFixedSlot_closes hsize' hodd (ih hlo hodd h)
    · split at h
      · exact closedBelow_of_closed (close_of_ranked_upper hlo hodd ‹_›) B
      obtain ⟨⟨closed, input⟩, hprune, h⟩ := Option.bind_eq_some_iff.mp h
      cases closed
      · simp only [Bool.false_eq_true, if_false] at h
        obtain ⟨⟨split, rest⟩, hsplit, h⟩ := Option.bind_eq_some_iff.mp h
        cases split with
        | some row =>
          obtain ⟨i, s⟩ := row
          dsimp only at h
          obtain ⟨mid, hfixed, hraise⟩ := Option.bind_eq_some_iff.mp h
          apply oddSplit.sound hsplit _ (ih hlo hodd hraise)
          intro heven
          rw [if_pos heven] at hfixed
          exact ih hlo hodd hfixed
        | none =>
          dsimp only at h
          split at h
          · exact closedBelow_of_closed (consumeMinimum_closes ‹_› h) B
          next hnondef =>
            split at h
            next hguard =>
              obtain ⟨hr, hnext⟩ : 0 < normalized.remaining ∧ normalized.next < nextThreshold normalized := by simpa using hguard
              obtain ⟨mid, hmid, hend⟩ := Option.bind_eq_some_iff.mp h
              have hskip := ih (hlo.trans hnext) (nextThreshold_odd _) hend
              rcases normalized with ⟨ss, p, r⟩
              cases r with
              | zero => exact (Nat.lt_irrefl 0 hr).elim
              | succ r =>
                cases r with
                | zero => exact thresholdSweep_closes (limited := limited) (by simpa using hmid) hskip rfl
                | succ r =>
                  apply closeBelow_jump_next hskip
                  intro q _ hq _ ho
                  apply closedBelow_of_closed _ B
                  apply close_nondeficient_squarefree_prefix (by omega)
                  have hnd : divisorSum (ss.map Slot.minimum) <
                      2 * number (ss.map Slot.minimum) := Nat.lt_of_not_ge hnondef
                  have hu := threshold_odd_product_le ho hq hnd
                  have hbase := Nat.mul_le_mul_right q
                    (show 2 * number (ss.map Slot.minimum) ≤
                      2 * number (ss.map Slot.minimum) - divisorSum (ss.map Slot.minimum) +
                        divisorSum (ss.map Slot.minimum) by omega)
                  rw [Nat.add_mul] at hbase
                  rw [Nat.mul_add, Nat.mul_one]
                  exact le_trans hbase (Nat.add_le_add_right hu _)
            next =>
              split at h
              next i s hs =>
                have hi : normalized.slots[i]? = some s := by
                  obtain ⟨j, _, hj⟩ := Option.bind_eq_some_iff.mp hs
                  cases hg : normalized.slots[j]? <;> simp_all
                split at h
                · contradiction
                · have hf : s.fixed = false := by simp_all
                  obtain ⟨mid, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
                  exact closeBelow_split_slot hi hf (ih hlo hodd h₁) (ih hlo hodd h₂)
              next =>
                rcases normalized with ⟨ss, p, r⟩
                cases r with
                | zero => contradiction
                | succ r =>
                  dsimp only at h
                  split at h
                  · exact closeBelow_skip_composites hodd
                      (ih (hlo.trans_le (firstAllowedOdd_ge _ _)) (firstAllowedOdd_odd hodd _) h)
                  · obtain ⟨mid, hskip, htake⟩ := Option.bind_eq_some_iff.mp h
                    have hodd' : Odd (p + 2) := by
                      obtain ⟨k, hk⟩ := hodd
                      exact ⟨k + 1, by dsimp at hk; omega⟩
                    have hlo' : 1 < p + 2 := by dsimp at hlo; omega
                    apply closeBelow_split_next hodd (ih hlo' hodd' hskip)
                    intro hp
                    exact ih hlo' hodd' (by simpa only [if_pos (mayBeOddPrime_of_prime hp)] using htake)
      · exact prune.sound hprune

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

def lowModulusOk (ds : List ℕ) (C M : ℕ) : Bool :=
  let bits := subsetBits ds
  (List.range C).all (fun i => !(decide (M ∣ i)) || bits.testBit i)

theorem lowModulusOk_sound {ds : List ℕ} {C M : ℕ} (hn : ds.Nodup)
    (h : lowModulusOk ds C M = true) : ∀ i < C, M ∣ i → HasSubsetSum ds.toFinset i := by
  intro i hi hd
  simp only [lowModulusOk, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  exact testBit_subsetBits hn ((h i hi).resolve_left fun hno => hno hd)

theorem pseudoperfect_of_central_and_modulus {n C M : ℕ}
    (hA : n.Abundant) (hc : C ≤ n)
    (hcover : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hsmall : ∀ x < C, M ∣ x → HasSubsetSum n.properDivisors x)
    (hm : M ∣ 2 * n) (hs : M ∣ ∑ d ∈ n.divisors, d) : n.Pseudoperfect := by
  let T := ∑ d ∈ n.properDivisors, d
  let excess := T - n
  have ha : n < T := hA
  have heq := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  change (∑ d ∈ n.divisors, d) = T + n at heq
  have hdvd : M ∣ excess := by
    have hd := Nat.dvd_sub hs hm
    rwa [heq, show T + n - 2 * n = excess by dsimp [excess]; omega] at hd
  have hwitness : HasSubsetSum n.properDivisors excess := by
    by_cases h : excess < C
    · exact hsmall excess h hdvd
    · exact hcover excess (by omega) (by dsimp [excess]; omega : excess ≤ T - C)
  obtain ⟨t, ht, hsum⟩ := hwitness
  refine ⟨hA.pos, n.properDivisors \ t, sdiff_subset, ?_⟩
  have hdiff := sum_sdiff (f := fun v : ℕ => v) ht
  change (∑ v ∈ n.properDivisors \ t, v) + (∑ v ∈ t, v) = T at hdiff
  dsimp [excess] at hsum
  omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem cover_of_fresh_finset_steps {D E : Finset ℕ} {C T : ℕ}
    (hcover : Covered D C (T - C)) (hdis : Disjoint D E)
    (hstep : ∀ d ∈ E, d + 2 * C ≤ T + (∑ x ∈ E.filter (· < d), x) + 1) :
    Covered (D ∪ E) C (T + (∑ x ∈ E, x) - C) := by
  induction E using Finset.induction_on_max with
  | empty => simpa using hcover
  | insert d E hlt ih =>
    have hnd : d ∉ E := fun hd => (lt_irrefl d) (hlt d hd)
    have hfilter (x : ℕ) (hx : x ≤ d) : (insert d E).filter (· < x) = E.filter (· < x) := by
      rw [Finset.filter_insert, if_neg (not_lt_of_ge hx)]
    have hc := ih (hdis.mono_right (Finset.subset_insert _ _)) (fun x hx => by
      have h := hstep x (Finset.mem_insert_of_mem hx)
      rwa [hfilter x (hlt x hx).le] at h)
    have hb := hstep d (Finset.mem_insert_self _ _)
    rw [hfilter d le_rfl, Finset.filter_true_of_mem hlt] at hb
    have hnot : d ∉ D ∪ E := by
      have hdD : d ∉ D := fun hd =>
        (Finset.disjoint_left.mp hdis) hd (Finset.mem_insert_self _ _)
      simp [hdD, hnd]
    have hc' := subsetSumIntervalInsert hnot hc (by omega : C + d ≤ T + (∑ x ∈ E, x) - C + 1)
    rw [Finset.sum_insert hnd, Finset.union_insert]
    rw [show T + (d + ∑ x ∈ E, x) - C = T + (∑ x ∈ E, x) - C + d by omega]
    exact hc'

theorem cover_raise_existing_prime {u q a C G : ℕ}
    (hu : 0 < u) (hq : q.Prime) (hqu : ¬ q ∣ u) (ha : 0 < a) :
    let n := u * q ^ a
    let T := ∑ d ∈ n.properDivisors, d
    GapUpTo n G → Covered n.properDivisors C (T - C) →
    q * G + 2 * C ≤ (∑ d ∈ u.divisors, d) + 1 →
    Covered (n * q).properDivisors C ((∑ d ∈ (n * q).properDivisors, d) - C) := by
  intro n T hgap hcover hbound
  let D := n.properDivisors
  let E := (n * q).properDivisors \ D
  have hn : 0 < n := Nat.mul_pos hu (pow_pos hq.pos a)
  have hnlt : n < n * q := by
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hn
  have hDn : D ⊆ (n * q).properDivisors := by
    intro d hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨hdiv.trans (dvd_mul_right n q), hlt.trans hnlt⟩
  have hDis : Disjoint D E := Finset.sdiff_disjoint.symm
  have hUnion : D ∪ E = (n * q).properDivisors := by
    exact (Finset.union_comm D E).trans (Finset.sdiff_union_of_subset hDn)
  have hqn : q ∣ n := by
    have hqa : q ∣ q ^ a := by
      simpa only [pow_one] using pow_dvd_pow q ha
    exact dvd_mul_of_dvd_right hqa u
  have hU : u.divisors ⊆ D := by
    have hpow : 1 < q ^ a := by
      simpa only [pow_zero] using pow_lt_pow_right₀ hq.one_lt ha
    have hult : u < n := by
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hpow hu
    intro d hd
    have hdu := Nat.dvd_of_mem_divisors hd
    exact Nat.mem_properDivisors.mpr
      ⟨hdu.trans (dvd_mul_right u (q ^ a)), (Nat.le_of_dvd hu hdu).trans_lt hult⟩
  have hstep (d : ℕ) (hd : d ∈ E) :
      d + 2 * C ≤ T + (∑ x ∈ E.filter (· < d), x) + 1 := by
    obtain ⟨hdnq, hdn⟩ := Finset.mem_sdiff.mp hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hdnq
    have hqd : q ∣ d := by
      by_contra hnot
      have hcop := (hq.coprime_iff_not_dvd.mpr hnot).symm
      have hdiv' := hcop.dvd_of_dvd_mul_right hdiv
      have hdlt : d < n := lt_of_le_of_ne (Nat.le_of_dvd hn hdiv')
        (fun heq => hnot (heq.symm ▸ hqn))
      exact hdn (Nat.mem_properDivisors.mpr ⟨hdiv', hdlt⟩)
    obtain ⟨w, rfl⟩ := hqd
    have hw : w ∈ D := Nat.mem_properDivisors.mpr
      ⟨(Nat.mul_dvd_mul_iff_left hq.pos).mp (by simpa only [mul_comm n q] using hdiv),
        (Nat.mul_lt_mul_left hq.pos).mp (by simpa only [mul_comm n q] using hlt)⟩
    let I := (D.filter (· < w)).image (q * ·)
    have hscale : I ⊆ D ∪ E.filter (· < q * w) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hyD, hyw⟩ := Finset.mem_filter.mp hy
      obtain ⟨hyd, hyn⟩ := Nat.mem_properDivisors.mp hyD
      by_cases hmem : q * y ∈ D
      · exact Finset.mem_union_left _ hmem
      · have hnew : q * y ∈ (n * q).properDivisors := by
          rw [mul_comm n q]
          exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left q hyd, Nat.mul_lt_mul_of_pos_left hyn hq.pos⟩
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hnew, hmem⟩, Nat.mul_lt_mul_of_pos_left hyw hq.pos⟩)
    have hIU : Disjoint u.divisors I := by
      apply Finset.disjoint_left.mpr
      intro x hx hxI
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxI
      exact hqu ((dvd_mul_right q y).trans (Nat.dvd_of_mem_divisors hx))
    have htot := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x)
      (Finset.union_subset (hU.trans Finset.subset_union_left) hscale)
    rw [Finset.sum_union hIU, Finset.sum_union (hDis.mono_right (Finset.filter_subset _ _))] at htot
    have hgw := Nat.mul_le_mul_left q (hgap w hw)
    rw [Nat.mul_add] at hgw
    have hIsum : (∑ x ∈ I, x) = q * (∑ x ∈ D.filter (· < w), x) := by
      unfold I
      rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum]
    change _ ≤ q * G + q * (∑ x ∈ D.filter (· < w), x) at hgw
    rw [← hIsum] at hgw
    change _ ≤ T + (∑ x ∈ E.filter (· < q * w), x) at htot
    omega
  have hf := cover_of_fresh_finset_steps hcover hDis hstep
  change Covered (D ∪ E) C (((∑ x ∈ D, x) + ∑ x ∈ E, x) - C) at hf
  rw [← Finset.sum_union hDis, hUnion] at hf
  exact hf

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private theorem properDivisorSubsetOfDvd {n m : ℕ} (hm : 0 < m) (h : n ∣ m) :
    n.properDivisors ⊆ m.properDivisors := by
  intro d hd
  obtain ⟨hdvd, hdlt⟩ := Nat.mem_properDivisors.mp hd
  exact Nat.mem_properDivisors.mpr ⟨hdvd.trans h, hdlt.trans_le (Nat.le_of_dvd hm h)⟩

theorem cover_mul_existing_prime_factors {u k C G : ℕ} (hu : 0 < u) (hk : 0 < k)
    (hG : 0 < G) (hC : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hcovered : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C))
    (hlow : DenseLowSums u.properDivisors C G)
    (hprimes : ∀ q : ℕ, q.Prime → q ∣ k →
      q ∣ u ∧ q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] u).divisors, d) + 1) :
    Covered (u * k).properDivisors C ((∑ d ∈ (u * k).properDivisors, d) - C) := by
  revert hk hprimes
  induction k using induction_on_primes with
  | zero => omega
  | one =>
    intro _ _
    simpa using hcovered
  | prime_mul q k hq ih =>
    intro hkq hprimes
    have hk : 0 < k := Nat.pos_of_mul_pos_left hkq
    have hcov := ih hk (fun p hp hpk => hprimes p hp (dvd_mul_of_dvd_right hpk q))
    let n := u * k
    have hn : 0 < n := Nat.mul_pos hu hk
    have hun : u ∣ n := dvd_mul_right u k
    have hsub := properDivisorSubsetOfDvd hn hun
    have hgap : GapUpTo n G :=
      gapUpTo_of_central_and_low hG (hC.trans (Finset.sum_le_sum_of_subset hsub))
        hcov (hlow.mono hsub)
    obtain ⟨hqu, hbound⟩ := hprimes q hq (dvd_mul_right q k)
    let v := ordCompl[q] n
    have hv : 0 < v := Nat.ordCompl_pos q hn.ne'
    have hqv : ¬ q ∣ v := hq.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl hq hn.ne')
    have hqn : q ∣ n := dvd_mul_of_dvd_left hqu k
    have ha : 0 < n.factorization q := hq.factorization_pos_of_dvd hn.ne' hqn
    have hvn : v * q ^ n.factorization q = n :=
      (mul_comm _ _).trans (Nat.ordProj_mul_ordCompl_eq_self n q)
    have hsubv : (ordCompl[q] u).divisors ⊆ v.divisors :=
      Nat.divisors_subset_of_dvd hv.ne' (Nat.ordCompl_dvd_ordCompl_of_dvd hun q)
    have hbudget : q * G + 2 * C ≤ (∑ d ∈ v.divisors, d) + 1 :=
      hbound.trans (Nat.add_le_add_right (Finset.sum_le_sum_of_subset hsubv) 1)
    have hlift := cover_raise_existing_prime (C := C) (G := G) hv hq hqv ha
      (by simpa only [hvn] using hgap) (by simpa only [hvn] using hcov) hbudget
    simpa only [hvn, n, Nat.mul_assoc, mul_comm k q] using hlift

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem freshPrime_deficiency_lt {u s t r : ℕ} (hu : 0 < u) (ht : 1 < t)
    (hs : s ≤ 2 * u)
    (hratio : 2 < ((s : ℚ) / u) * ((t : ℚ) / ((t : ℚ) - 1)) ^ r) :
    (2 * u - s) * t < 2 * r * u := by
  have huq : (0 : ℚ) < u := by exact_mod_cast hu
  have htq : (1 : ℚ) < t := by exact_mod_cast ht
  have htq0 : (0 : ℚ) < t := zero_lt_one.trans htq
  have hz : (0 : ℚ) < ((t : ℚ) - 1) / t := div_pos (sub_pos.mpr htq) htq0
  have hrecip : ((t : ℚ) / ((t : ℚ) - 1)) ^ r =
      ((((t : ℚ) - 1) / t) ^ r)⁻¹ := by
    rw [← inv_pow, inv_div]
  rw [hrecip, ← div_eq_mul_inv, lt_div_iff₀ (pow_pos hz r)] at hratio
  have hzsub : ((t : ℚ) - 1) / t - 1 = -(1 / (t : ℚ)) := by
    rw [sub_div, div_self htq0.ne', sub_sub_cancel_left]
  have hbern := one_add_mul_sub_le_pow ((by norm_num : (-1 : ℚ) ≤ 0).trans hz.le) r
  rw [hzsub, mul_neg, ← sub_eq_add_neg, mul_one_div] at hbern
  have hmul := mul_lt_mul_of_pos_right
    ((lt_div_iff₀ huq).mp ((mul_le_mul_of_nonneg_left hbern (by norm_num : (0 : ℚ) ≤ 2)).trans_lt
      hratio)) htq0
  have hclear : 2 * (1 - (r : ℚ) / t) * (u : ℚ) * (t : ℚ) =
      2 * (u : ℚ) * (t : ℚ) - 2 * (r : ℚ) * (u : ℚ) := by
    calc
      _ = 2 * (u : ℚ) * ((1 - (r : ℚ) / t) * (t : ℚ)) := by ring
      _ = _ := by rw [sub_mul, one_mul, div_mul_cancel₀ _ htq0.ne']; ring
  rw [hclear] at hmul
  have hq : (2 * (u : ℚ) - s) * (t : ℚ) < 2 * (r : ℚ) * (u : ℚ) := by
    nlinarith only [hmul]
  exact_mod_cast (show (((2 * u - s : ℕ) : ℚ) * (t : ℚ)) < 2 * (r : ℚ) * (u : ℚ) by
    simpa only [Nat.cast_sub hs, Nat.cast_mul, Nat.cast_ofNat] using hq)

theorem freshPrimeBudget_of_ratio {u s t P r : ℕ} (hu : 0 < u) (ht : 1 < t)
    (hus : u ≤ s) (hs : s ≤ 2 * u) (hP : 2 * r ≤ P) (hPt : P ≤ t)
    (hratio : 2 < ((s : ℚ) / u) * ((t : ℚ) / ((t : ℚ) - 1)) ^ r) :
    (2 * u - s) * t < 2 * r * u ∧ (P - 2 * r) * u < P * (s - u) := by
  have htbudget := freshPrime_deficiency_lt hu ht hs hratio
  have hPbudget := (Nat.mul_le_mul_left (2 * u - s) hPt).trans_lt htbudget
  have hsum : 2 * u - s + (s - u) = u := by omega
  have h₁ := congrArg (fun n : ℕ => P * n) hsum
  have h₂ := congrArg (fun n : ℕ => n * u) (Nat.sub_add_cancel hP)
  simp only [Nat.mul_add, Nat.add_mul] at h₁ h₂
  rw [Nat.mul_comm (2 * u - s) P] at hPbudget
  exact ⟨htbudget, by omega⟩

theorem freshPrimeBudget {u t P r : ℕ} (hu : 0 < u) (hdef : u.Deficient)
    (ht : 1 < t) (hP : 2 * r ≤ P) (hPt : P ≤ t)
    (hratio : 2 < u.abundancyIndex * ((t : ℚ) / ((t : ℚ) - 1)) ^ r) :
    (2 * u - ∑ d ∈ u.divisors, d) * t < 2 * r * u ∧
      (P - 2 * r) * u < P * (∑ d ∈ u.properDivisors, d) := by
  have hsum : (∑ d ∈ u.divisors, d) = (∑ d ∈ u.properDivisors, d) + u :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hus : u ≤ ∑ d ∈ u.divisors, d := by omega
  have hs : (∑ d ∈ u.divisors, d) ≤ 2 * u := by
    unfold Nat.Deficient at hdef
    omega
  have h := freshPrimeBudget_of_ratio hu ht hus hs hP hPt hratio
  simpa only [hsum, Nat.add_sub_cancel_right] using h

theorem abundancyIndex_le_pow_of_fresh_primes {v t r : ℕ} (hv : 0 < v) (ht : 1 < t)
    (hcard : v.primeFactors.card ≤ r) (hmin : ∀ p ∈ v.primeFactors, t ≤ p) :
    v.abundancyIndex ≤ ((t : ℚ) / ((t : ℚ) - 1)) ^ r := by
  let localIndex (p : ℕ) : ℚ :=
    (∑ i ∈ Finset.range (v.factorization p + 1), (p : ℚ) ^ i) /
      (p : ℚ) ^ v.factorization p
  have hindex : v.abundancyIndex = ∏ p ∈ v.primeFactors, localIndex p := by
    have hsigma := ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
      (k := 1) hv.ne'
    rw [ArithmeticFunction.sigma_one_apply] at hsigma
    simp only [mul_one] at hsigma
    rw [Nat.abundancyIndex, hsigma]
    conv_lhs => arg 2; rw [Nat.prod_primeFactors_pow_factorization hv.ne']
    simp only [localIndex, Nat.cast_prod, Nat.cast_sum, Nat.cast_pow, ← Finset.prod_div_distrib]
  have htq : (1 : ℚ) < t := by exact_mod_cast ht
  have hone : (1 : ℚ) ≤ (t : ℚ) / ((t : ℚ) - 1) := by
    exact (one_le_div (sub_pos.mpr htq)).mpr (by linarith)
  rw [hindex]
  refine (Finset.prod_le_prod (g := fun _ => (t : ℚ) / ((t : ℚ) - 1))
    (fun p _ => ?_) (fun p hp => ?_)).trans ?_
  · unfold localIndex
    exact div_nonneg (Finset.sum_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg p) _)
      (pow_nonneg (Nat.cast_nonneg p) _)
  · have hpq : (t : ℚ) ≤ p := by exact_mod_cast hmin p hp
    have hpq1 := htq.trans_le hpq
    calc
      localIndex p ≤ (p : ℚ) / ((p : ℚ) - 1) := by
        unfold localIndex
        rw [div_le_div_iff₀ (pow_pos (show (0 : ℚ) < p by linarith) _) (sub_pos.mpr hpq1),
          geom_sum_mul, pow_succ]
        linarith
      _ ≤ (t : ℚ) / ((t : ℚ) - 1) := by
        rw [div_le_div_iff₀ (sub_pos.mpr hpq1) (sub_pos.mpr htq)]
        nlinarith
  · rw [Finset.prod_const]
    exact pow_le_pow_right₀ hone hcard

theorem freshPrimeBudget_of_coprime_completion {u v t P r : ℕ}
    (hdef : u.Deficient) (hcop : u.Coprime v) (habund : (u * v).Abundant)
    (ht : 1 < t) (hP : 2 * r ≤ P) (hPt : P ≤ t)
    (hcard : v.primeFactors.card ≤ r) (hmin : ∀ p ∈ v.primeFactors, t ≤ p) :
    (2 * u - ∑ d ∈ u.divisors, d) * t < 2 * r * u ∧
      (P - 2 * r) * u < P * (∑ d ∈ u.properDivisors, d) := by
  have hu := Nat.pos_of_mul_pos_right habund.pos
  have hv := Nat.pos_of_mul_pos_left habund.pos
  have hidx := Nat.abundant_iff_two_lt_abundancyIndex.mp habund
  have hmul : (u * v).abundancyIndex = u.abundancyIndex * v.abundancyIndex := by
    simp only [Nat.abundancyIndex, hcop.sum_divisors_mul, Nat.cast_mul, div_mul_div_comm]
  rw [hmul] at hidx
  have huindex : 0 ≤ u.abundancyIndex := by unfold Nat.abundancyIndex; positivity
  exact freshPrimeBudget hu hdef ht hP hPt
    (hidx.trans_le (mul_le_mul_of_nonneg_left
      (abundancyIndex_le_pow_of_fresh_primes hv ht hcard hmin) huindex))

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

theorem erase_coordinate {fs : Coordinates} {p e : ℕ}
    (hv : PrimeCoordinates fs) (hm : (p, e) ∈ fs) :
    let rest := fs.erase (p, e)
    PrimeCoordinates rest ∧ p.Prime ∧ ¬p ∣ number rest ∧ number fs = number rest * p ^ e := by
  intro rest
  have hrest : PrimeCoordinates rest :=
    ⟨fun x hx => hv.1 x (List.erase_subset hx), hv.2.erase (p, e)⟩
  have hp := hv.1 (p, e) hm
  have hpw : (fs.map Prod.fst).Pairwise (· ≠ ·) :=
    List.pairwise_map.mpr (hv.2.imp fun h => Nat.ne_of_lt h)
  have hperm := List.perm_cons_erase hm
  have hn : p ∉ rest.map Prod.fst := by
    have hd := (hperm.map Prod.fst).nodup_iff.mp hpw
    exact (List.nodup_cons.mp hd).1
  have hfresh (x : ℕ × ℕ) (hx : x ∈ rest) : p ≠ x.1 := by
    intro he
    apply hn
    rw [he]
    exact List.mem_map_of_mem hx
  refine ⟨hrest, hp, hp.coprime_iff_not_dvd.mp (coprime_coordinateProduct hp hrest.1 hfresh), ?_⟩
  have hnum := (hperm.map (fun x => x.1 ^ x.2)).prod_nat
  simpa [number, Nat.mul_comm] using hnum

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

private theorem affine_mul_bound_of_le {base u a b c : ℕ}
    (hbase : 0 < base) (hu : base ≤ u) (h : a * base + c ≤ b * base) :
    a * u + c ≤ b * u := by
  have hab : a ≤ b := (Nat.mul_le_mul_right_iff hbase).mp (le_trans (Nat.le_add_right _ _) h)
  have hd := Nat.mul_le_mul_left (b - a) hu
  have hb := Nat.sub_add_cancel hab
  have hb₁ := congrArg (· * base) hb
  have hb₂ := congrArg (· * u) hb
  rw [Nat.add_mul] at hb₁ hb₂
  omega

def FreshIntervalBudget (base P r C G M : ℕ) : Prop :=
  let R := base * (P - 2 * r)
  let Z := base * P
  let K := (2 * C - 1) * P
  2 * r * G * Z + M * K ≤ M * R ∧ Z + K ≤ (P + 1) * R

instance (base P r C G M : ℕ) : Decidable (FreshIntervalBudget base P r C G M) := by
  unfold FreshIntervalBudget
  infer_instance

theorem FreshIntervalBudget.lift {base P r C G M u v p a : ℕ}
    (hbudget : FreshIntervalBudget base P r C G M) (hbase : 0 < base) (hle : base ≤ u)
    (hC : 0 < C) (hP : 2 * r < P) (hPt : P ≤ p)
    (hp : p.Prime) (hpu : ¬ p ∣ u) (hdef : u.Deficient)
    (hcop : u.Coprime v) (hA : (u * v).Abundant)
    (hcard : v.primeFactors.card ≤ r) (hmin : ∀ q ∈ v.primeFactors, p ≤ q)
    (hM : M ∣ 2 * u - ∑ d ∈ u.divisors, d) (hgap : GapUpTo u G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * p ^ a).properDivisors C ((∑ d ∈ (u * p ^ a).properDivisors, d) - C) := by
  let T := ∑ d ∈ u.properDivisors, d
  let delta := 2 * u - ∑ d ∈ u.divisors, d
  let k := 2 * C - 1
  have hu := hbase.trans_le hle
  have hp0 : 0 < P := Nat.zero_le _ |>.trans_lt hP
  have hT : T < u := hdef
  have hs := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u)
  have hdelta : 0 < delta := by dsimp [delta, T] at *; omega
  have hM0 : 0 < M := Nat.pos_of_dvd_of_pos hM hdelta
  have hMle := Nat.le_of_dvd hdelta hM
  have ⟨hpbound, hTbound⟩ :=
    freshPrimeBudget_of_coprime_completion hdef hcop hA hp.one_lt hP.le hPt hcard hmin
  change delta * p < 2 * r * u at hpbound
  change (P - 2 * r) * u < P * T at hTbound
  have ha₁ : (2 * r * G * P) * u + M * (k * P) ≤ (M * (P - 2 * r)) * u := by
    apply affine_mul_bound_of_le hbase hle
    simpa only [FreshIntervalBudget, k, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hbudget.1
  have hb₁ : p * G + k ≤ T := by
    apply (Nat.mul_le_mul_right_iff (Nat.mul_pos hM0 hp0)).mp
    calc
      (p * G + k) * (M * P) ≤ (2 * r * G * P) * u + M * (k * P) := by
        have hm := Nat.mul_le_mul_right (G * P)
          ((Nat.mul_le_mul_right p hMle).trans hpbound.le)
        rw [Nat.add_mul]
        apply Nat.add_le_add
        · simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hm
        · exact le_of_eq (by ac_rfl)
      _ ≤ (M * (P - 2 * r)) * u := ha₁
      _ ≤ T * (M * P) := by
        simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using
          Nat.mul_le_mul_left M hTbound.le
  have ha₂ : P * u + k * P ≤ ((P + 1) * (P - 2 * r)) * u := by
    apply affine_mul_bound_of_le hbase hle
    simpa only [FreshIntervalBudget, k, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hbudget.2
  have hb₂ : u + k ≤ (p + 1) * T := by
    apply (Nat.mul_le_mul_right_iff hp0).mp
    calc
      (u + k) * P = P * u + k * P := by rw [Nat.add_mul, mul_comm u P]
      _ ≤ ((P + 1) * (P - 2 * r)) * u := ha₂
      _ ≤ ((P + 1) * T) * P := by
        simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using
          Nat.mul_le_mul_left (P + 1) hTbound.le
      _ ≤ ((p + 1) * T) * P := by
        exact Nat.mul_le_mul_right P (Nat.mul_le_mul_right T (Nat.succ_le_succ hPt))
  have ha := cover_raise_coprime_prime_power_add (a := 0) hu hp hpu hC
    (Finset.sort_nodup _ _) (Finset.sort_toFinset _ _) hgap.prefixGapBound_sort
  simp only [pow_zero, mul_one, zero_add, pow_one] at ha
  refine ha hcover (by dsimp [k] at hb₁; omega) ?_ a
  change u + 2 * C ≤ T + p * T + 1
  rw [Nat.add_mul, Nat.one_mul] at hb₂
  dsimp [k] at hb₂
  omega

theorem coordinatePrime_dvd_exists {p : ℕ} {ys : Coordinates} (hp : p.Prime)
    (hvalid : ∀ x ∈ ys, x.1.Prime) (hd : p ∣ number ys) : ∃ x ∈ ys, x.1 = p := by
  induction ys with
  | nil =>
    have h := Nat.dvd_one.mp (show p ∣ 1 by simpa [number] using hd)
    exact (hp.ne_one h).elim
  | cons y ys ih =>
    rw [number_cons] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · rcases (Nat.dvd_prime (hvalid y (by simp))).mp (hp.dvd_of_dvd_pow h) with h | h
      · exact (hp.ne_one h).elim
      · exact ⟨y, by simp, h.symm⟩
    · obtain ⟨q, hq, he⟩ := ih (fun x hx => hvalid x (List.mem_cons_of_mem _ hx)) h
      exact ⟨q, List.mem_cons_of_mem _ hq, he⟩

theorem primeFactors_card_number_le {ys : Coordinates} (hv : ∀ x ∈ ys, x.1.Prime) :
    (number ys).primeFactors.card ≤ ys.length := by
  have hsub : (number ys).primeFactors ⊆ (ys.map Prod.fst).toFinset := by
    intro p hp
    obtain ⟨x, hx, he⟩ := coordinatePrime_dvd_exists
      (Nat.prime_of_mem_primeFactors hp) hv (Nat.dvd_of_mem_primeFactors hp)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, he⟩)
  exact (card_le_card hsub).trans (by simpa using List.toFinset_card_le (ys.map Prod.fst))

theorem properDivisors_subset_of_dvd {u v : ℕ} (hv : 0 < v) (huv : u ∣ v) :
    u.properDivisors ⊆ v.properDivisors := by
  intro d h
  obtain ⟨hd, hlt⟩ := Nat.mem_properDivisors.mp h
  exact Nat.mem_properDivisors.mpr ⟨hd.trans huv, hlt.trans_le (Nat.le_of_dvd hv huv)⟩

private theorem tailFits_mono_start {xs : Coordinates} {p q : ℕ} (hle : p ≤ q)
    (h : TailFits q xs) : TailFits p xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨u, e⟩ := x
    exact ⟨hle.trans h.1, h.2⟩

theorem cover_fresh_tail_with_lift {base P r C G M u : ℕ} {ys : Coordinates}
    (hbase : 0 < base) (hbu : base ≤ u) (hG : 0 < G)
    (lift : ∀ {x v p a}, base ≤ x → P ≤ p → p.Prime → ¬ p ∣ x → x.Deficient →
      x.Coprime v → (x * v).Abundant → v.primeFactors.card ≤ r →
      (∀ q ∈ v.primeFactors, p ≤ q) → M ∣ (2 * x - ∑ d ∈ x.divisors, d) →
      GapUpTo x G →
      Covered x.properDivisors C ((∑ d ∈ x.properDivisors, d) - C) →
      Covered (x * p ^ a).properDivisors C ((∑ d ∈ (x * p ^ a).properDivisors, d) - C))
    (hv : PrimeCoordinates ys) (htail : TailFits P ys) (hr : ys.length ≤ r)
    (hcop : u.Coprime (number ys))
    (hA : (u * number ys).Abundant)
    (hprim : ∀ d ∈ (u * number ys).properDivisors, d.Deficient)
    (hsigma : M ∣ ∑ d ∈ u.divisors, d) (h2u : M ∣ 2 * u)
    (hCT : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hlow : DenseLowSums u.properDivisors C G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * number ys).properDivisors C ((∑ d ∈ (u * number ys).properDivisors, d) - C) := by
  induction ys generalizing u with
  | nil => simpa [number] using hcover
  | cons y ys ih =>
    obtain ⟨p, e⟩ := y
    obtain ⟨hPt, _, hp, _, he, htail'⟩ := htail
    have hu : 0 < u := hbase.trans_le hbu
    have hv' : PrimeCoordinates ys :=
      ⟨fun x hx => hv.1 x (List.mem_cons_of_mem _ hx), (List.pairwise_cons.mp hv.2).2⟩
    have he' : 1 ≤ e := by omega
    have hnum : 1 < number ((p, e) :: ys) := by
      rw [number_cons]
      have hw : p ≤ p ^ e := by simpa using Nat.pow_le_pow_right hp.pos he'
      exact (hp.one_lt.trans_le hw).trans_le (Nat.le_mul_of_pos_right _ (number_pos hv'.1))
    have hdef : u.Deficient := hprim u (Nat.mem_properDivisors.mpr
      ⟨dvd_mul_right _ _, by simpa using Nat.mul_lt_mul_of_pos_left hnum hu⟩)
    have hM := Nat.dvd_sub h2u hsigma
    have hpmin (q : ℕ) (hq : q ∈ (number ((p, e) :: ys)).primeFactors) : p ≤ q := by
      obtain ⟨x, hx, hxe⟩ := coordinatePrime_dvd_exists (Nat.prime_of_mem_primeFactors hq)
        hv.1 (Nat.dvd_of_mem_primeFactors hq)
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hxe.symm ▸ le_rfl
      · exact hxe ▸ ((List.pairwise_cons.mp hv.2).1 x hx).le
    have hpu : u.Coprime p := by
      apply hcop.of_dvd_right
      rw [number_cons]
      exact (dvd_pow_self p (by omega : e ≠ 0)).trans (dvd_mul_right _ _)
    have hc : Covered (u * p ^ e).properDivisors C
        ((∑ d ∈ (u * p ^ e).properDivisors, d) - C) :=
      lift hbu hPt hp (hp.coprime_iff_not_dvd.mp hpu.symm) hdef
        hcop hA ((primeFactors_card_number_le hv.1).trans hr) hpmin hM
        (gapUpTo_of_central_and_low hG hCT hcover hlow) hcover
    let u' := u * p ^ e
    have hu' : 0 < u' := Nat.mul_pos hu (pow_pos hp.pos _)
    have hdiv : u ∣ u' := dvd_mul_right _ _
    have hsub := properDivisors_subset_of_dvd hu' hdiv
    have heq : u * number ((p, e) :: ys) = u' * number ys := by
      rw [number_cons, Nat.mul_assoc]
    rw [heq] at hA hprim ⊢
    apply ih (hbu.trans (Nat.le_of_dvd hu' hdiv)) hv' _ _ _ hA hprim _ _
      (hCT.trans (sum_le_sum_of_subset hsub)) (hlow.mono hsub) hc
    · exact tailFits_mono_start (show P ≤ p + 2 by omega) htail'
    · exact (Nat.le_succ _).trans hr
    · apply Nat.Coprime.mul_left
      · apply hcop.of_dvd_right
        rw [number_cons]
        exact dvd_mul_left _ _
      · apply Nat.Coprime.pow_left
        exact coprime_coordinateProduct hp hv'.1
          (fun x hx => ((List.pairwise_cons.mp hv.2).1 x hx).ne)
    · change M ∣ ∑ d ∈ (u * p ^ e).divisors, d
      rw [(hpu.pow_right e).sum_divisors_mul]
      exact hsigma.trans (dvd_mul_right _ _)
    · exact h2u.trans (by dsimp [u']; rw [← Nat.mul_assoc]; exact dvd_mul_right _ _)

theorem cover_fresh_tail {base P r C G M u : ℕ} {ys : Coordinates}
    (hbase : 0 < base) (hbu : base ≤ u) (hC : 0 < C) (hG : 0 < G)
    (hP : 2 * r < P) (hbudget : FreshIntervalBudget base P r C G M)
    (hv : PrimeCoordinates ys) (htail : TailFits P ys) (hr : ys.length ≤ r)
    (hcop : u.Coprime (number ys))
    (hA : (u * number ys).Abundant)
    (hprim : ∀ d ∈ (u * number ys).properDivisors, d.Deficient)
    (hsigma : M ∣ ∑ d ∈ u.divisors, d) (h2u : M ∣ 2 * u)
    (hCT : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hlow : DenseLowSums u.properDivisors C G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * number ys).properDivisors C ((∑ d ∈ (u * number ys).properDivisors, d) - C) :=
  cover_fresh_tail_with_lift hbase hbu hG (fun hx => hbudget.lift hbase hx hC hP)
    hv htail hr hcop hA hprim hsigma h2u hCT hlow hcover

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private def properSum (n : ℕ) : ℕ := ∑ d ∈ n.properDivisors, d

private theorem sumDivisors_fresh_pow {u q : ℕ} (hq : q.Prime) (hqu : ¬ q ∣ u)
    (a : ℕ) :
    (∑ d ∈ (u * q ^ a).divisors, d) =
      (∑ d ∈ u.divisors, d) * ∑ j ∈ range (a + 1), q ^ j := by
  rw [((hq.coprime_iff_not_dvd.mpr hqu).symm.pow_right a).sum_divisors_mul,
    Nat.sum_divisors_prime_pow hq]

private theorem properSum_fresh_pow_step {u q : ℕ} (hq : q.Prime) (hqu : ¬ q ∣ u)
    (a : ℕ) :
    properSum (u * q ^ (a + 1)) = properSum (u * q ^ a) + q ^ (a + 1) * properSum u +
      u * q ^ a := by
  have h := calc
    (∑ d ∈ (u * q ^ (a + 1)).divisors, d) =
        (∑ d ∈ u.divisors, d) * ∑ j ∈ range (a + 1 + 1), q ^ j :=
      sumDivisors_fresh_pow hq hqu (a + 1)
    _ = (∑ d ∈ (u * q ^ a).divisors, d) + (∑ d ∈ u.divisors, d) * q ^ (a + 1) := by
      rw [sum_range_succ, Nat.mul_add, sumDivisors_fresh_pow hq hqu a]
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ (a + 1)),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ a),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u), Nat.add_mul,
    mul_comm (∑ d ∈ u.properDivisors, d)] at h
  unfold properSum
  omega

private theorem properSum_scale_le_fresh_pow {u q : ℕ} (hq : q.Prime) (hqu : ¬ q ∣ u)
    (a : ℕ) : q * properSum (u * q ^ a) ≤ properSum (u * q ^ (a + 1)) := by
  have h : (∑ d ∈ (u * q ^ (a + 1)).divisors, d) =
      q * (∑ d ∈ (u * q ^ a).divisors, d) + ∑ d ∈ u.divisors, d := by
    rw [sumDivisors_fresh_pow hq hqu (a + 1), sumDivisors_fresh_pow hq hqu a,
      geom_sum_succ, Nat.mul_add, Nat.mul_one, mul_left_comm]
  have hscale : u * q ^ (a + 1) = q * (u * q ^ a) := by
    rw [pow_succ]
    ac_rfl
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ (a + 1)),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ a), Nat.mul_add] at h
  conv at h =>
    lhs
    arg 2
    rw [hscale]
  unfold properSum
  omega

private theorem cover_raise_fresh_pow_alternate {u q a C G : ℕ} {ds : List ℕ}
    (hu : 1 < u) (hq : q.Prime) (hqu : ¬ q ∣ u) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors.erase 1) (hgap : PrefixGapBound (G + 1) ds) :
    let m := u * q ^ a
    let v := q ^ (a + 1)
    let T := properSum m
    Covered m.properDivisors C (T - C) →
      v + 2 * C ≤ T + 1 →
      m + 2 * C ≤ T + v + 1 →
      v * G + 2 * C ≤ T + m + 1 →
      Covered (u * q ^ (a + 1)).properDivisors C (properSum (u * q ^ (a + 1)) - C) := by
  intro m v T hcover hfirst hsecond hthird
  let n := u * q ^ (a + 1)
  let ws := ds.map (v * ·)
  have hv : 0 < v := pow_pos hq.pos _
  have hm : 0 < m := Nat.mul_pos (Nat.zero_lt_one.trans hu) (pow_pos hq.pos _)
  have hn : n = m * q := by simp only [n, m, pow_succ, mul_assoc]
  have hvnot : ¬ v ∣ m := by
    intro h
    apply hqu
    apply (Nat.mul_dvd_mul_iff_left (pow_pos hq.pos a)).mp
    simpa only [v, m, pow_succ, mul_comm q, mul_comm u] using h
  have hvm : v ≠ m := fun he => hvnot (he ▸ dvd_rfl)
  have hvfresh : v ∉ m.properDivisors := fun h => hvnot (Nat.mem_properDivisors.mp h).1
  have hmfresh : m ∉ insert v m.properDivisors := by
    intro h
    rcases Finset.mem_insert.mp h with he | hm'
    · exact hvm he.symm
    · exact Nat.self_notMem_properDivisors hm'
  have hcover₁ := subsetSumIntervalInsert hvfresh hcover (by omega : C + v ≤ T - C + 1)
  have hcover₂ := subsetSumIntervalInsert hmfresh hcover₁ (by omega : C + m ≤ T - C + v + 1)
  have hinterval : Covered (insert m (insert v m.properDivisors)) C (T + v + m - C) := by
    rwa [show T + v + m - C = T - C + v + m by omega]
  have hval {d : ℕ} (hd : d ∈ ws.toFinset) : ∃ e ∈ u.properDivisors, e ≠ 1 ∧ d = v * e := by
    obtain ⟨e, he, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
    have hei := Finset.mem_erase.mp (hds ▸ List.mem_toFinset.mpr he)
    exact ⟨e, hei.2, hei.1, heq.symm⟩
  have hdisjoint : Disjoint (insert m (insert v m.properDivisors)) ws.toFinset := by
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    obtain ⟨e, _, he, rfl⟩ := hval hd'
    rcases Finset.mem_insert.mp hd with hm' | hd
    · exact hvnot ⟨e, hm'.symm⟩
    rcases Finset.mem_insert.mp hd with hv' | hd
    · apply he
      apply mul_left_cancel₀ hv.ne'
      simpa only [mul_one] using hv'
    · exact hvnot ((dvd_mul_right v e).trans (Nat.mem_properDivisors.mp hd).1)
  have hws : ws.Nodup := hnd.map (mul_right_injective₀ hv.ne')
  have hwidth : v * (G + 1) + 2 * C ≤ T + v + m + 1 := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hfinal := cover_of_fresh_prefixGapBound hinterval hws hdisjoint (hgap.scale v) hwidth
  have hsub : insert m (insert v m.properDivisors) ∪ ws.toFinset ⊆ n.properDivisors := by
    have hmlt : m < n := by
      rw [hn]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hm
    have hmdvd : m ∣ n := hn ▸ dvd_mul_right m q
    intro d hd
    rcases Finset.mem_union.mp hd with hd | hd
    · rcases Finset.mem_insert.mp hd with rfl | hd
      · exact Nat.mem_properDivisors.mpr ⟨hmdvd, hmlt⟩
      rcases Finset.mem_insert.mp hd with rfl | hd
      · refine Nat.mem_properDivisors.mpr ⟨dvd_mul_left v u, ?_⟩
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hu hv
      · obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hd
        exact Nat.mem_properDivisors.mpr ⟨hdvd.trans hmdvd, hlt.trans hmlt⟩
    · obtain ⟨e, he, _, rfl⟩ := hval hd
      obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp he
      change v * e ∈ (u * v).properDivisors
      rw [mul_comm u v]
      exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left v hdvd, Nat.mul_lt_mul_of_pos_left hlt hv⟩
  have hone : 1 ∈ u.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _, hu⟩
  have hsum : ds.sum + 1 = properSum u := by
    rw [← sum_toFinset_of_nodup hnd, hds]
    exact Finset.sum_erase_add _ (fun d => d) hone
  have hscaled : ws.sum = v * ds.sum := by
    simpa only [List.map_id, ws, id_eq] using List.sum_map_mul_left ds id v
  have htotal : properSum n = T + v + m + ws.sum := by
    rw [show properSum n = T + v * properSum u + m from properSum_fresh_pow_step hq hqu a,
      ← hsum, hscaled, Nat.mul_add, Nat.mul_one]
    ac_rfl
  change Covered n.properDivisors C (properSum n - C)
  rw [htotal]
  exact cover_mono hsub hfinal

theorem cover_coprime_prime_power_alternate {u q C G : ℕ}
    (hu : 0 < u) (hq : q.Prime) (hqu : ¬ q ∣ u) (hC : 0 < C)
    (hgap : GapUpTo u G) :
    let T := ∑ d ∈ u.properDivisors, d
    Covered u.properDivisors C (T - C) →
    q + 2 * C ≤ T + 1 →
    u + 2 * C ≤ T + q + 1 →
    q * G + 2 * C ≤ T + u + 1 →
    ∀ a : ℕ, Covered (u * q ^ a).properDivisors C ((∑ d ∈ (u * q ^ a).properDivisors, d) - C) := by
  intro T hcover hfirst hsecond hthird
  have hu' : 1 < u := by
    by_contra! h
    have he : u = 1 := by omega
    have hT : T = 0 := by simp [T, he]
    have hp := hq.one_lt
    omega
  let ds := (u.properDivisors.erase 1).sort
  have hone : 1 ∈ u.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _, hu'⟩
  have hs : u.properDivisors.sort = 1 :: ds := by
    calc
      _ = (insert 1 (u.properDivisors.erase 1)).sort := by rw [Finset.insert_erase hone]
      _ = _ := by
        apply Finset.sort_insert (· ≤ ·)
        · intro d hd
          have hdiv := (Nat.mem_properDivisors.mp ((Finset.mem_erase.mp hd).2)).1
          exact Nat.pos_of_dvd_of_pos hdiv hu
        · simp
  have hds : ds.toFinset = u.properDivisors.erase 1 := Finset.sort_toFinset _ _
  have hrest : PrefixGapBound (G + 1) ds := by
    have hg := hgap.prefixGapBound_sort
    rw [hs] at hg
    exact hg.2
  let M (a : ℕ) := u * q ^ a
  let V (a : ℕ) := q ^ (a + 1)
  let S (a : ℕ) := properSum (M a)
  have hpush {x y : ℕ} (h : x + 2 * C ≤ y + 1) : q * x + 2 * C ≤ q * y + 1 := by
    have hm := Nat.mul_le_mul_left q (show x + (2 * C - 1) ≤ y by omega)
    rw [Nat.mul_add] at hm
    have hl := Nat.le_mul_of_pos_left (2 * C - 1) hq.pos
    omega
  have hall (a : ℕ) : Covered (M a).properDivisors C (S a - C) ∧
      V a + 2 * C ≤ S a + 1 ∧ M a + 2 * C ≤ S a + V a + 1 ∧
      V a * G + 2 * C ≤ S a + M a + 1 := by
    induction a with
    | zero => simpa [M, V, S, properSum, T] using ⟨hcover, hfirst, hsecond, hthird⟩
    | succ a ih =>
      obtain ⟨hc, h₁, h₂, h₃⟩ := ih
      have hm : M (a + 1) = q * M a := by unfold M; rw [pow_succ]; ac_rfl
      have hv : V (a + 1) = q * V a := by simp only [V, pow_succ']
      have hs : q * S a ≤ S (a + 1) := properSum_scale_le_fresh_pow hq hqu a
      refine ⟨cover_raise_fresh_pow_alternate (a := a) hu' hq hqu
          (Finset.sort_nodup _ _) hds hrest hc h₁ h₂ h₃, ?_, ?_, ?_⟩
      · rw [hv]
        exact (hpush h₁).trans (Nat.add_le_add_right hs 1)
      · rw [hm, hv]
        have hh := hpush h₂
        rw [Nat.mul_add] at hh
        exact hh.trans (Nat.add_le_add_right (Nat.add_le_add_right hs _) 1)
      · rw [hv, mul_assoc, hm]
        have hh := hpush h₃
        rw [Nat.mul_add] at hh
        exact hh.trans (Nat.add_le_add_right (Nat.add_le_add_right hs _) 1)
  intro a
  exact (hall a).1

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

private theorem affine_mul_mono {base u a b c : ℕ}
    (hb : 0 < base) (hu : base ≤ u) (h : a * base + c ≤ b * base) :
    a * u + c ≤ b * u := by
  have hab : a ≤ b := (Nat.mul_le_mul_right_iff hb).mp (le_trans (Nat.le_add_right _ _) h)
  have hbase : c ≤ (b - a) * base := by
    have he := congrArg (· * base) (Nat.sub_add_cancel hab)
    rw [Nat.add_mul] at he
    omega
  have hnew := hbase.trans (Nat.mul_le_mul_left _ hu)
  have he := congrArg (· * u) (Nat.sub_add_cancel hab)
  rw [Nat.add_mul] at he
  omega

theorem FreshTwoCaseBudget.alternatives {base u T P r C G M p : ℕ}
    (h : FreshTwoCaseBudget base P r C G M) (hbase : 0 < base) (hle : base ≤ u)
    (hC : 0 < C) (hP : 2 * r < P) (hPp : P ≤ p) (hT : T < u)
    (hM : M ∣ u - T) (hprime : (u - T) * p < 2 * r * u)
    (hratio : (P - 2 * r) * u < P * T) :
    (p * G + 2 * C ≤ T + 1 ∧ u + 2 * C ≤ (p + 1) * T + 1) ∨
    (p + 2 * C ≤ T + 1 ∧ u + 2 * C ≤ T + p + 1 ∧
      p * G + 2 * C ≤ T + u + 1) := by
  let k := 2 * C - 1
  let R := (P - 2 * r) * u
  have hPpos : 0 < P := by omega
  have hdelta : 0 < u - T := by omega
  have hMpos : 0 < M := Nat.pos_of_dvd_of_pos hM hdelta
  have hMle : M ≤ u - T := Nat.le_of_dvd hdelta hM
  have hMp : M * p ≤ 2 * r * u := ((Nat.mul_le_mul_right p hMle).trans_lt hprime).le
  have hk₂ : k + 1 = 2 * C := by dsimp [k]; omega
  change 2 * r * (base * P) + M * (k * P) ≤ M * (base * (P - 2 * r)) ∧
    base * P + k * P ≤ (P + 1) * (base * (P - 2 * r)) ∧
    2 * r * G * (base * P) + M * (k * P) ≤ M * (base * (P - 2 * r) + base * P) ∧
    2 * r * G * base + (G + 1) * (k * P) ≤ base * (P - 2 * r) at h
  have ha : 2 * r * (u * P) + M * (k * P) ≤ M * R := by
    have hx : (2 * r * P) * base + M * (k * P) ≤ (M * (P - 2 * r)) * base :=
      by simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h.1
    simpa only [R, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using affine_mul_mono hbase hle hx
  have hb : u * P + k * P ≤ (P + 1) * R := by
    have hx : P * base + k * P ≤ ((P + 1) * (P - 2 * r)) * base :=
      by simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h.2.1
    simpa only [R, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using affine_mul_mono hbase hle hx
  have hc : 2 * r * G * (u * P) + M * (k * P) ≤ M * (R + P * u) := by
    have hx : (2 * r * G * P) * base + M * (k * P) ≤
        (M * (P - 2 * r + P)) * base := by
      simp only [Nat.mul_add, Nat.add_mul]
      simpa only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h.2.2.1
    have hv := affine_mul_mono hbase hle hx
    simpa only [R, Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hv
  have hd : 2 * r * G * u + (G + 1) * (k * P) ≤ R := by
    apply affine_mul_mono hbase hle
    simpa only [Nat.mul_comm (P - 2 * r) base] using h.2.2.2
  have hR : R ≤ P * T := hratio.le
  have hqk : p + k ≤ T := by
    apply (Nat.mul_le_mul_right_iff (Nat.mul_pos hMpos hPpos)).mp
    calc
      (p + k) * (M * P) = (M * p) * P + M * (k * P) := by rw [Nat.add_mul]; ac_rfl
      _ ≤ 2 * r * (u * P) + M * (k * P) := by
        simpa only [Nat.mul_assoc] using Nat.add_le_add_right (Nat.mul_le_mul_right P hMp) _
      _ ≤ M * R := ha
      _ ≤ T * (M * P) := by
        simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using Nat.mul_le_mul_left M hR
  have hlast : u + k ≤ (p + 1) * T := by
    apply (Nat.mul_le_mul_right_iff hPpos).mp
    rw [Nat.add_mul]
    calc
      _ ≤ (P + 1) * R := hb
      _ ≤ (P + 1) * (P * T) := Nat.mul_le_mul_left _ hR
      _ ≤ (p + 1) * T * P := by
        have hm := Nat.mul_le_mul_right (P * T) (Nat.succ_le_succ hPp)
        simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hm
  by_cases hsmall : p * G + k ≤ T
  · left
    omega
  · right
    have hscaled : p * G + k ≤ T + u := by
      apply (Nat.mul_le_mul_right_iff (Nat.mul_pos hMpos hPpos)).mp
      calc
        (p * G + k) * (M * P) = (M * p) * (G * P) + M * (k * P) := by rw [Nat.add_mul]; ac_rfl
        _ ≤ 2 * r * G * (u * P) + M * (k * P) := by
          simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
            Nat.add_le_add_right (Nat.mul_le_mul_right (G * P) hMp) _
        _ ≤ M * (R + P * u) := hc
        _ ≤ (T + u) * (M * P) := by
          simpa only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
            Nat.mul_le_mul_left M (Nat.add_le_add_right hR (P * u))
    have hmiss : G * (u - T + k) + k ≤ T := by
      apply (Nat.mul_le_mul_right_iff hPpos).mp
      have huT : (u - T) * P + T * P = u * P := by rw [← Nat.add_mul, Nat.sub_add_cancel hT.le]
      have hd₀ : P * u - T * P ≤ 2 * r * u := by
        have hsum : R + 2 * r * u = P * u := by
          unfold R
          rw [← Nat.add_mul, Nat.sub_add_cancel hP.le]
        have hRT : R ≤ T * P := by simpa only [Nat.mul_comm T P] using hR
        exact Nat.sub_le_iff_le_add.mpr (by
          rw [← hsum, Nat.add_comm]
          exact Nat.add_le_add_left hRT _)
      have he := Nat.mul_le_mul_left G hd₀
      have hd₁ : (u - T) * P = P * u - T * P := by
        rw [Nat.mul_comm P u]
        omega
      rw [← hd₁] at he
      calc
        _ = G * ((u - T) * P) + (G + 1) * (k * P) := by
          simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
          ac_rfl
        _ ≤ 2 * r * G * u + (G + 1) * (k * P) := by
          simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
            Nat.add_le_add_right he ((G + 1) * (k * P))
        _ ≤ R := hd
        _ ≤ T * P := by simpa only [Nat.mul_comm T P] using hR
    have hwide : u - T + k < p := by
      by_contra! hm
      have hx := Nat.mul_le_mul_right G hm
      rw [Nat.mul_comm (u - T + k) G] at hx
      omega
    exact ⟨by omega, by omega, by omega⟩

open Finset

theorem FreshTwoCaseBudget.lift {base P r C G M u v p a : ℕ}
    (hbudget : FreshTwoCaseBudget base P r C G M) (hbase : 0 < base) (hle : base ≤ u)
    (hC : 0 < C) (hP : 2 * r < P) (hPt : P ≤ p)
    (hp : p.Prime) (hpu : ¬ p ∣ u) (hdef : u.Deficient)
    (hcop : u.Coprime v) (hA : (u * v).Abundant)
    (hcard : v.primeFactors.card ≤ r) (hmin : ∀ q ∈ v.primeFactors, p ≤ q)
    (hM : M ∣ 2 * u - ∑ d ∈ u.divisors, d) (hgap : GapUpTo u G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * p ^ a).properDivisors C ((∑ d ∈ (u * p ^ a).properDivisors, d) - C) := by
  let T := ∑ d ∈ u.properDivisors, d
  have hsum : (∑ d ∈ u.divisors, d) = T + u := Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hdeficiency : 2 * u - (∑ d ∈ u.divisors, d) = u - T := by rw [hsum]; omega
  obtain ⟨hprime, hratio⟩ :=
    freshPrimeBudget_of_coprime_completion hdef hcop hA hp.one_lt hP.le hPt hcard hmin
  rw [hdeficiency] at hprime hM
  obtain ⟨hw, hlast⟩ | ⟨hfirst, hsecond, hthird⟩ :=
    hbudget.alternatives hbase hle hC hP hPt hdef hM hprime hratio
  · have hstep := cover_raise_coprime_prime_power_add (a := 0) (hbase.trans_le hle) hp hpu hC
      (Finset.sort_nodup _ _) (Finset.sort_toFinset _ _) hgap.prefixGapBound_sort
    simp only [pow_zero, mul_one, zero_add, pow_one] at hstep
    apply hstep hcover hw _ a
    change u + 2 * C ≤ T + p * T + 1
    calc
      _ ≤ (p + 1) * T + 1 := hlast
      _ = _ := by rw [Nat.add_mul, Nat.one_mul]; ac_rfl
  · exact cover_coprime_prime_power_alternate (hbase.trans_le hle) hp hpu hC hgap
      hcover hfirst hsecond hthird a

theorem cover_fresh_tail_of_twoCaseBudget {base P r C G M u : ℕ} {ys : Coordinates}
    (hbase : 0 < base) (hbu : base ≤ u) (hC : 0 < C) (hG : 0 < G)
    (hP : 2 * r < P) (hbudget : FreshTwoCaseBudget base P r C G M)
    (hv : PrimeCoordinates ys) (htail : TailFits P ys) (hr : ys.length ≤ r)
    (hcop : u.Coprime (number ys))
    (hA : (u * number ys).Abundant)
    (hprim : ∀ d ∈ (u * number ys).properDivisors, d.Deficient)
    (hsigma : M ∣ ∑ d ∈ u.divisors, d) (h2u : M ∣ 2 * u)
    (hCT : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hlow : DenseLowSums u.properDivisors C G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * number ys).properDivisors C ((∑ d ∈ (u * number ys).properDivisors, d) - C) :=
  cover_fresh_tail_with_lift hbase hbu hG (fun hx => hbudget.lift hbase hx hC hP)
    hv htail hr hcop hA hprim hsigma h2u hCT hlow hcover

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def CentralCoverData.growUntil (low target : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | high, d :: ds =>
    if high < target && low + d ≤ high + 1 then
      d :: CentralCoverData.growUntil low target (high + d) ds
    else []

def buildCentralCover (fs : Coordinates) : CentralCoverData :=
  let n := number fs
  let total := divisorSum fs - n
  let ds := (sortedDivisors fs).takeWhile (· < n)
  let seed := smallPrefix 1024 ds
  let low := effectiveLow (subsetBits seed) seed.sum
  let high := seed.sum - low
  let growth := CentralCoverData.growUntil low (total / 2) high (ds.drop seed.length)
  ⟨seed, growth, low, high⟩

theorem headRange_of_valid_core {ss : List Slot} {first stop : ℕ}
    (h : PrimeCoordinates (ss.map Slot.minimum) → HeadRangeClosed ss 0 first stop) :
    HeadRangeClosed ss 0 first stop := by
  intro q hlo hhi hp ho xs ys hmatch hvalid hw hproper
  have hc := minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hpref : PrimeCoordinates (ss.map Slot.minimum) := by
    change PrimeCoordinates ((ss ++ [(⟨q, 1, false⟩ : Slot)]).map Slot.minimum) at hc
    rw [List.map_append] at hc
    exact primeCoordinates_left hc
  exact h hpref q hlo hhi hp ho xs ys hmatch hvalid hw hproper

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def paletteModulus (b : Box) : ℕ :=
  Nat.gcd (2 * number b.minimum)
    ((b.slots.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod

theorem fixedPowerSum_prod_dvd {ss : List Slot} {xs : Coordinates}
    (hfit : List.Forall₂ Slot.Fits ss xs) :
    ((ss.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod ∣ divisorSum xs := by
  induction hfit with
  | nil => simp [divisorSum]
  | @cons s x ss xs hs _ ih =>
    cases hf : s.fixed
    · simpa [List.filter_cons, hf, divisorSum] using
        dvd_mul_of_dvd_right ih (powerSum x.1 x.2)
    · have hsum : powerSum s.prime s.exponent = powerSum x.1 x.2 := by
        rw [hs.2.1, hs.2.2.2 hf]
      simpa [List.filter_cons, hf, hsum, divisorSum] using
        Nat.mul_dvd_mul (dvd_rfl : powerSum x.1 x.2 ∣ powerSum x.1 x.2) ih

theorem paletteModulus_dvd_append {b : Box} {xs : Coordinates}
    (hfit : List.Forall₂ Slot.Fits b.slots xs) (tail : Coordinates) :
    paletteModulus b ∣ 2 * number (xs ++ tail) ∧
      paletteModulus b ∣ divisorSum (xs ++ tail) := by
  constructor
  · have hmin : number b.minimum ∣ number xs := minimum_dvd hfit
    have hg : paletteModulus b ∣ 2 * number b.minimum := Nat.gcd_dvd_left _ _
    rw [number_append]
    exact hg.trans (Nat.mul_dvd_mul_left 2 (dvd_mul_of_dvd_left hmin _))
  · have hg : paletteModulus b ∣
        ((b.slots.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod :=
      Nat.gcd_dvd_right _ _
    rw [divisorSum_append]
    exact dvd_mul_of_dvd_left (hg.trans (fixedPowerSum_prod_dvd hfit)) _

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private theorem number_of_fits_mul {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) :
    ∃ k : ℕ, 0 < k ∧ number xs = number (ss.map Slot.minimum) * k ∧
      ∀ q, q.Prime → q ∣ k → ∃ s ∈ ss, s.fixed = false ∧ s.prime = q := by
  induction h with
  | nil =>
    refine ⟨1, Nat.one_pos, by simp [number], ?_⟩
    exact fun q hq hd => (hq.ne_one (Nat.dvd_one.mp hd)).elim
  | @cons s x ss xs hx htail ih =>
    obtain ⟨hq, he, hle, hfix⟩ := hx
    obtain ⟨k, hk, hnumber, hprimes⟩ := ih
    let extra := x.2 - s.exponent
    refine ⟨s.prime ^ extra * k, Nat.mul_pos (pow_pos (he ▸ hq.pos) _) hk, ?_, ?_⟩
    · simp only [number_cons, List.map_cons, Slot.minimum, hnumber]
      rw [← he, ← Nat.add_sub_of_le hle, pow_add]
      dsimp [extra]
      ac_rfl
    · intro p hp hd
      rcases hp.dvd_mul.mp hd with h | h
      · have hf : s.fixed = false := by
          cases hf : s.fixed
          · rfl
          · have hzero : extra = 0 := by dsimp [extra]; rw [hfix hf]; simp
            rw [hzero, pow_zero] at h
            exact (hp.ne_one (Nat.dvd_one.mp h)).elim
        have hs : s.prime.Prime := he ▸ hq
        rcases (Nat.dvd_prime hs).mp (hp.dvd_of_dvd_pow h) with h | hp'
        · exact (hp.ne_one h).elim
        · exact ⟨s, by simp, hf, hp'.symm⟩
      · obtain ⟨t, ht, hfix', heq⟩ := hprimes p hp h
        exact ⟨t, List.mem_cons_of_mem _ ht, hfix', heq⟩

private theorem coprime_coordinate_concat {xs ys : Coordinates} (hv : PrimeCoordinates (xs ++ ys)) :
    (number xs).Coprime (number ys) := by
  apply Nat.coprime_list_prod_right_iff.mpr
  intro z hz
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  have hy' := hv.1 y (List.mem_append_right _ hy)
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  exact coprime_coordinateProduct hy'
    (primeCoordinates_left hv).1 (fun x hx =>
      ((List.pairwise_append.mp hv.2).2.2 x hx y hy).ne.symm)

theorem properSum_of_validCoordinates {fs : Coordinates} (hv : PrimeCoordinates fs) :
    ∑ d ∈ (number fs).properDivisors, d = divisorSum fs - number fs := by
  have hs := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := number fs)
  rw [← divisorSum_eq hv] at hs
  omega

def paletteBudgetsOkAt (useAlternate : Bool) (b : Box) (M G : ℕ) (data : CentralCoverData) : Bool :=
  let fs := b.minimum
  let n := number fs
  let T := divisorSum fs - n
  let C := data.low
  lowDensityOk data.seed C G && lowModulusOk data.seed C M &&
    decide (0 < C ∧ 0 < G ∧ C ≤ n ∧ 2 * C ≤ T) &&
    b.slots.all (fun s => s.fixed || decide (0 < s.exponent ∧
      s.prime * G + 2 * C ≤ divisorSum (fs.erase s.minimum) + 1)) &&
    decide (b.remaining = 0 ∨ (2 * b.remaining < b.next ∧
      (FreshIntervalBudget n b.next b.remaining C G M ∨
        (useAlternate = true ∧ FreshTwoCaseBudget n b.next b.remaining C G M))))

def paletteBudgetsOkWith (useAlternate : Bool) (b : Box) (G : ℕ)
    (data : CentralCoverData) : Bool :=
  paletteBudgetsOkAt useAlternate b (paletteModulus b) G data

theorem paletteBudgetsOkAt_excludes {useAlternate : Bool} {b : Box} {M G : ℕ}
    {data : CentralCoverData} {Q : Coordinates → Prop}
    (hM : ∀ {xs}, List.Forall₂ Slot.Fits b.slots xs → Q xs → ∀ ys,
      M ∣ 2 * number (xs ++ ys) ∧ M ∣ divisorSum (xs ++ ys))
    (hdata : PrimeCoordinates b.minimum →
      Covered (number b.minimum).properDivisors data.low
        (divisorSum b.minimum - number b.minimum - data.low) ∧
      data.seed.Nodup ∧ data.seed.toFinset ⊆ (number b.minimum).properDivisors)
    (hok : paletteBudgetsOkAt useAlternate b M G data = true) :
    ∀ xs ys, b.Matches xs ys → Q xs → PrimeCoordinates (xs ++ ys) →
      (number (xs ++ ys)).Weird → (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) →
      False := by
  intro xs ys hmatch hQ hv hw hprim
  have hxs := primeCoordinates_left hv
  have hys : PrimeCoordinates ys :=
    ⟨fun y hy => hv.1 y (List.mem_append_right _ hy), (List.pairwise_append.mp hv.2).2.1⟩
  have hbase := minimum_valid hmatch.1 hxs
  let n := number b.minimum
  let C := data.low
  let u := number xs
  simp only [paletteBudgetsOkAt, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨hlow, hmod⟩, hc, hg, hcn, hcT⟩, hslots⟩, htail⟩ := hok
  obtain ⟨hcert, hsnd, hseedsub⟩ := hdata hbase
  have hbaseT := properSum_of_validCoordinates hbase
  have hfixedLow : DenseLowSums n.properDivisors C G := (lowDensityOk_sound hsnd hlow).mono hseedsub
  have hfixedMod : ∀ x < C, M ∣ x → HasSubsetSum n.properDivisors x := by
    intro x hx hdx
    obtain ⟨t, ht, hs⟩ := lowModulusOk_sound hsnd hmod x hx hdx
    exact ⟨t, ht.trans hseedsub, hs⟩
  have hn : 0 < n := number_pos hbase.1
  have hu : 0 < u := number_pos hxs.1
  obtain ⟨k, hk, heq, hprimes⟩ := number_of_fits_mul hmatch.1
  have heq' : u = n * k := heq
  have hnU : n ∣ u := ⟨k, heq'⟩
  have hNle : n ≤ u := Nat.le_of_dvd hu hnU
  have hsub := properDivisors_subset_of_dvd hu hnU
  have hcofactor (q : ℕ) (hp : q.Prime) (hd : q ∣ k) :
      q ∣ n ∧ q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] n).divisors, d) + 1 := by
    obtain ⟨s, hs, hfix, hp'⟩ := hprimes q hp hd
    obtain ⟨he, hbudget⟩ := (hslots s hs).resolve_left (by simp [hfix])
    have hsm : (q, s.exponent) ∈ b.minimum := by
      exact List.mem_map.mpr ⟨s, hs, by simp [Slot.minimum, hp']⟩
    let rest := b.minimum.erase (q, s.exponent)
    obtain ⟨hrest, hq, hnot, hnumber⟩ := erase_coordinate hbase hsm
    have hrest' : PrimeCoordinates rest := hrest
    have hnot' : ¬ q ∣ number rest := hnot
    have hnumber' : n = number rest * q ^ s.exponent := hnumber
    have hc : ordCompl[q] n = number rest := by
      rw [hnumber', Nat.mul_comm, Nat.ordCompl_pow_mul_of_not_dvd _ hq hnot']
    constructor
    · have hdvd : q ^ s.exponent ∣ n := by
        rw [hnumber']
        exact dvd_mul_left _ _
      exact (dvd_pow_self q he.ne').trans hdvd
    · rw [hc, ← divisorSum_eq hrest']
      simpa only [Slot.minimum, hp'] using hbudget
  have hpreCover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C) := by
    rw [heq']
    exact cover_mul_existing_prime_factors hn hk hg (hbaseT.symm ▸ hcT)
      (hbaseT.symm ▸ hcert) hfixedLow hcofactor
  rw [number_append] at hw hprim
  have hfull : Covered (u * number ys).properDivisors C
      ((∑ d ∈ (u * number ys).properDivisors, d) - C) := by
    rcases htail with hzero | ⟨hf, hb⟩
    · have he : ys = [] := List.length_eq_zero_iff.mp (hmatch.2.2.trans hzero)
      simpa [he, number] using hpreCover
    · have hmd := hM hmatch.1 hQ []
      simp only [List.append_nil] at hmd
      have hsigma : M ∣ ∑ d ∈ u.divisors, d := by rw [← divisorSum_eq hxs]; exact hmd.2
      have hct := (hbaseT.symm ▸ hcT).trans (sum_le_sum_of_subset hsub)
      rcases hb with hb | ⟨_, hb⟩
      · exact cover_fresh_tail hn hNle hc hg hf hb hys hmatch.2.1 hmatch.2.2.le
          (coprime_coordinate_concat hv) hw.1 hprim hsigma hmd.1 hct (hfixedLow.mono hsub) hpreCover
      · exact cover_fresh_tail_of_twoCaseBudget hn hNle hc hg hf hb hys hmatch.2.1
          hmatch.2.2.le (coprime_coordinate_concat hv) hw.1 hprim hsigma hmd.1
          hct (hfixedLow.mono hsub) hpreCover
  have hmul : n ∣ u * number ys := hnU.trans (dvd_mul_right _ _)
  have hfullSub := properDivisors_subset_of_dvd hw.1.pos hmul
  have hs : divisorSum (xs ++ ys) = ∑ d ∈ (u * number ys).divisors, d := by
    rw [divisorSum_eq hv, number_append]
  have hm := hM hmatch.1 hQ ys
  rw [number_append, hs] at hm
  apply hw.2
  apply pseudoperfect_of_central_and_modulus hw.1
    (hcn.trans (Nat.le_of_dvd hw.1.pos hmul)) hfull _ hm.1 hm.2
  intro x hx hdx
  obtain ⟨t, ht, hs⟩ := hfixedMod x hx hdx
  exact ⟨t, ht.trans hfullSub, hs⟩

theorem paletteBudgetsOkWith_closes {useAlternate : Bool} {b : Box} {G : ℕ} {data : CentralCoverData}
    (hdata : PrimeCoordinates b.minimum →
      Covered (number b.minimum).properDivisors data.low
        (divisorSum b.minimum - number b.minimum - data.low) ∧
      data.seed.Nodup ∧ data.seed.toFinset ⊆ (number b.minimum).properDivisors)
    (hok : paletteBudgetsOkWith useAlternate b G data = true) : b.Closed := by
  intro xs ys hm hv hw hp
  exact paletteBudgetsOkAt_excludes (Q := fun _ => True)
    (fun hfit _ ys => paletteModulus_dvd_append hfit ys) hdata hok xs ys hm trivial hv hw hp

theorem CentralCoverData.seed_sound {data : CentralCoverData} {n T : ℕ}
    (hok : data.ok n T = true) : data.seed.Nodup ∧ data.seed.toFinset ⊆ n.properDivisors := by
  simp only [CentralCoverData.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hnodup, hseed⟩ := divisorListOk_sound hok.1.1.1
  refine ⟨(List.nodup_append.mp hnodup).1, ?_⟩
  intro x hx
  exact hseed (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hx)))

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

def prefixPaletteOkWith (useAlternate : Bool) (b : Box) (G k : ℕ) : Bool :=
  let pre := b.minimum.take k
  let data := buildCentralCover pre
  data.ok (number pre) (divisorSum pre - number pre) &&
  decide (2 * data.low ≤ divisorSum pre - number pre) &&
  knownTailLiftOk data.low G pre (b.minimum.drop k) &&
  paletteBudgetsOkWith useAlternate b G data

theorem prefixCoverFromData {b : Box} {G k : ℕ}
    (hv : PrimeCoordinates b.minimum) :
    let pre := b.minimum.take k
    let data := buildCentralCover pre
    data.ok (number pre) (divisorSum pre - number pre) = true →
    2 * data.low ≤ divisorSum pre - number pre →
    0 < data.low → 0 < G → lowDensityOk data.seed data.low G = true →
    knownTailLiftOk data.low G pre (b.minimum.drop k) = true →
    Covered (number b.minimum).properDivisors data.low
      (divisorSum b.minimum - number b.minimum - data.low) ∧
    data.seed.Nodup ∧ data.seed.toFinset ⊆ (number b.minimum).properDivisors := by
  intro pre data hdata hCT hC hG hlow htail
  let ys := b.minimum.drop k
  have heq : pre ++ ys = b.minimum := List.take_append_drop k _
  have hv' : PrimeCoordinates (pre ++ ys) := heq.symm ▸ hv
  have hpre := primeCoordinates_left hv'
  have hsum := properSum_of_validCoordinates hpre
  have hcovered := CentralCoverData.sound hsum hdata
  have ⟨hnd, hsub⟩ := CentralCoverData.seed_sound hdata
  have hdense := (lowDensityOk_sound hnd hlow).mono hsub
  have hc := knownTailLiftOk_sound hv' hC hG
    (hsum.symm ▸ hCT) hdense (hsum.symm ▸ hcovered) htail
  have hdvd : number pre ∣ number b.minimum := by
    rw [← heq, number_append]
    exact dvd_mul_right _ _
  rw [heq, properSum_of_validCoordinates hv] at hc
  exact ⟨hc, hnd, hsub.trans (properDivisors_subset_of_dvd (number_pos hv.1) hdvd)⟩

theorem prefixPaletteOkWith_closes {useAlternate : Bool} {b : Box} {G k : ℕ}
    (hok : prefixPaletteOkWith useAlternate b G k = true) : b.Closed := by
  simp only [prefixPaletteOkWith, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hdata, hCT⟩, htail⟩, hbudget⟩ := hok
  apply paletteBudgetsOkWith_closes _ hbudget
  intro hv
  have hstats := hbudget
  simp only [paletteBudgetsOkWith, paletteBudgetsOkAt, Bool.and_eq_true, decide_eq_true_eq] at hstats
  exact prefixCoverFromData hv hdata hCT hstats.1.1.2.1 hstats.1.1.2.2.1 hstats.1.1.1.1 htail

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def prefixSweepOk (b : Box) (first stop G k h shift : ℕ) : Bool :=
  let fs := b.minimum
  let pre := fs.take k
  let data := buildCentralCover pre
  let n := number fs
  let s := divisorSum fs
  let slope := 2 * n - s + h
  data.ok (number pre) (divisorSum pre - number pre) &&
    lowDensityOk data.seed data.low G &&
    knownTailLiftOk data.low G pre (fs.drop k) &&
    decide (2 * data.low ≤ divisorSum pre - number pre ∧ 0 < data.low ∧ 0 < G ∧
      s ≤ 2 * n ∧ (h = 0 ∨ (h ∣ n ∧ h < n)) ∧ (shift = 0 ∨ shift = n) ∧
      s ≤ s - n - data.low + shift + slope * first ∧
      data.low + shift + slope * (stop - 1) ≤ s)

theorem prefixSweepOk_closes {b : Box} {first stop G k h shift : ℕ}
    (hok : prefixSweepOk b first stop G k h shift = true) : HeadRangeClosed b.slots 0 first stop := by
  simp only [prefixSweepOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hdata, hdense⟩, htail⟩, hwidth, hC, hG, hs, hh, hshift, hfirst, hstop⟩ := hok
  apply headRange_of_valid_core
  intro hv
  have hcover := (prefixCoverFromData hv hdata hwidth hC hG hdense htail).1
  exact headRange_squarefree rfl rfl hs hh hshift hcover hfirst hstop

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def pointBitsOk (n s : ℕ) (seed picks : List ℕ) (shift : ℕ) : Bool :=
  let used := 2 * n + picks.sum + shift
  divisorListOk n (seed ++ picks) &&
    (decide (shift = 0) ||
      (decide (shift ∣ n ∧ shift < n) && !(seed ++ picks).contains shift)) &&
    decide (used ≤ s) && (subsetBits seed).testBit (s - used)

theorem pointBitsOk_closes {b : Box} {seed picks : List ℕ} {shift : ℕ}
    (h : pointBitsOk (number b.minimum) (divisorSum b.minimum) seed picks shift = true) :
    b.Closed := by
  simp only [pointBitsOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hdiv, hshift⟩, hbudget⟩, hbits⟩ := h
  obtain ⟨hnd, hsub⟩ := divisorListOk_sound hdiv
  obtain ⟨hseed, hpicks, hd⟩ := List.nodup_append.mp hnd
  obtain ⟨t, ht, hsum⟩ := testBit_subsetBits hseed hbits
  have htdiv : t ⊆ (number b.minimum).properDivisors := by
    intro d hdmem
    exact hsub (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp (ht hdmem))))
  have hpdiv : picks.toFinset ⊆ (number b.minimum).properDivisors := by
    intro d hdmem
    exact hsub (List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_toFinset.mp hdmem)))
  have hdisj : Disjoint t picks.toFinset := by
    refine Finset.disjoint_left.mpr (fun d hdt hdp => ?_)
    exact hd d (List.mem_toFinset.mp (ht hdt)) d (List.mem_toFinset.mp hdp) rfl
  let u := t ∪ picks.toFinset
  have hudiv : u ⊆ (number b.minimum).properDivisors := union_subset htdiv hpdiv
  have husum : ∑ d ∈ u, d = (∑ d ∈ t, d) + picks.sum := by
    dsimp [u]
    rw [sum_union hdisj, sum_toFinset_of_nodup hpicks]
  have close (v : Finset ℕ) (hv : v ⊆ (number b.minimum).properDivisors)
      (hs : divisorSum b.minimum = 2 * number b.minimum + ∑ d ∈ v, d) : b.Closed := by
    apply close_minimum_witness (ds := v.toList) (Finset.nodup_toList v)
    · intro d hm
      exact Nat.mem_properDivisors.mp (hv (Finset.mem_toList.mp hm))
    · simpa only [Finset.sum_toList] using hs
  rcases hshift with rfl | ⟨hproper, hnot⟩
  · apply close u hudiv
    omega
  · have hnot' : shift ∉ u := by
      intro hm
      have havoid : shift ∉ seed ++ picks := by simpa using hnot
      rcases Finset.mem_union.mp hm with htm | hpm
      · exact havoid (List.mem_append_left _ (List.mem_toFinset.mp (ht htm)))
      · exact havoid (List.mem_append_right _ (List.mem_toFinset.mp hpm))
    apply close (insert shift u) (insert_subset (Nat.mem_properDivisors.mpr hproper) hudiv)
    rw [sum_insert hnot']
    omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def pivotPosition (xs : Coordinates) : ℕ :=
  ((xs.zipIdx).foldl (fun (largest, best) ((_, e), i) =>
    if largest < e then (e, i) else (largest, best)) (0, 0)).2

def reconstructLargePicks (fs : Coordinates) (p e : ℕ) :
    List ℕ → ℕ → ℕ → List ℕ × ℕ
  | [], _, target => ([], target)
  | rank :: ranks, cap, target =>
    let base := divisorOfRank rank fs
    let exponent := cappedExponent p (min cap target / base) e
    let d := base * p ^ exponent
    let (ds, remainder) := reconstructLargePicks fs p e ranks (d - 1) (target - d)
    (d :: ds, remainder)

def guidedBitPointOk (b : Box) (slot h : ℕ) (ranks : List ℕ) : Bool :=
  let fs := b.minimum
  let rest := fs.eraseIdx slot
  let k := pivotPosition rest
  let (p, e) := rest[k]?.getD (1, 0)
  let shift := (fs[slot]?.map Prod.fst).getD 0 * h
  let target := divisorSum fs - 2 * number fs - shift
  let (ds, _) := reconstructLargePicks (rest.eraseIdx k) p e ranks (number rest) target
  let seed := smallPrefix 1024 (sortDivisors 20 (divisorsAtMost rest 1024))
  pointBitsOk (number fs) (divisorSum fs) seed ds.reverse shift

def verifyGuidedBitPoint (b : Box) (data : List ℕ) : Option (List ℕ) := do
  let (tag, rest) ← readVarNat 64 data
  let i := tag / 8
  let j := tag % 8
  let fs := b.minimum
  let h := if j < 2 then j else ((fs.eraseIdx i)[j - 2]?.map Prod.fst).getD 0
  let (ranks, rest) ← readLengthPrefixed rest
  if guidedBitPointOk b i h ranks then some rest else none

def guidedBitPoint : PointReplay where
  verify := verifyGuidedBitPoint
  sound := by
    intro b data tail h
    unfold verifyGuidedBitPoint at h
    obtain ⟨⟨tag, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    obtain ⟨⟨ranks, rest'⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    generalize hok : guidedBitPointOk b (tag / 8) _ ranks = ok at h
    cases ok
    · contradiction
    · exact pointBitsOk_closes (by simpa only [guidedBitPointOk] using hok)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def rankedBoundedPoint : PointReplay :=
  PointReplay.ofDivisors fun b data => do
    let (count, tail) ← readVarNat 64 data
    if count = 0 then decodeRankDivisors b.minimum tail else readNatList count tail

private def verifyBoundedPoint (b : Box) (data : List ℕ) : Option (List ℕ) :=
  match data with
  | 0 :: 0 :: rest => guidedBitPoint.verify b rest
  | _ => rankedBoundedPoint.verify b data

def boundedPoint : PointReplay where
  verify := verifyBoundedPoint
  sound := by
    intro b data tail h
    unfold verifyBoundedPoint at h
    split at h
    · exact guidedBitPoint.sound h
    · exact rankedBoundedPoint.sound h

private def decodeBoundedSweepAction : SweepReader := fun b first _ data =>
  match data with
  | 5 :: tail => do
    let (ds, rest) ← decodeRankDivisors (b.minimum ++ [(first, 1)]) tail
    pure (.point ds, rest)
  | _ => decodeSweepAction data

private def literalBoundedSweep : SweepVerifier :=
  SweepVerifier.ofActions decodeBoundedSweepAction

private def sweepCoreShift (b : Box) (tag : ℕ) : ℕ :=
  if tag = 1 then number b.minimum else 0

private def verifyPrefixSweep (b : Box) (first : ℕ) (data : List ℕ) :
    Option (ℕ × List ℕ) := do
  let (params, rest) ← readNatList 5 data
  let [stop, G, k, h, j] := params | none
  if prefixSweepOk b first stop G k h (sweepCoreShift b j) then some (stop, rest) else none

private theorem verifyPrefixSweep_sound {b : Box} {first stop : ℕ} {data tail : List ℕ}
    (h : verifyPrefixSweep b first data = some (stop, tail)) : HeadRangeClosed b.slots 0 first stop := by
  unfold verifyPrefixSweep at h
  obtain ⟨⟨params, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · split at h
    · have he := congrArg Prod.fst (Option.some.inj h)
      dsimp only at he
      subst stop
      exact prefixSweepOk_closes ‹_›
    · contradiction
  · contradiction

def boundedSweep : SweepVerifier where
  run b first top data :=
    if data.head? = some 4 then verifyPrefixSweep b first (data.drop 1)
    else literalBoundedSweep.run b first top data
  sound := by
    intro b first top data stop tail h
    change (if data.head? = some 4 then verifyPrefixSweep b first (data.drop 1)
      else literalBoundedSweep.run b first top data) = some (stop, tail) at h
    split at h
    · exact verifyPrefixSweep_sound h
    · exact literalBoundedSweep.sound h

def boundedPalettePruningWith (useAlternate : Bool) : BranchPruning where
  verify b data := do
    let (G, rest) ← readVarNat 64 data
    if G = 0 then some (false, rest)
    else do
      let (k, rest) ← readVarNat 64 rest
      if prefixPaletteOkWith useAlternate b G k then some (true, rest) else none
  sound := by
    intro b data tail h
    obtain ⟨⟨G, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · simp at h
    · obtain ⟨⟨k, input⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · exact prefixPaletteOkWith_closes ‹_›
      · contradiction

inductive ClosedBelowCuts (B : ℕ) : List Box → Prop
  | nil : ClosedBelowCuts B []
  | cons {b : Box} {bs : List Box} :
      b.ClosedBelow B → ClosedBelowCuts B bs → ClosedBelowCuts B (b :: bs)

theorem ClosedBelowCuts.closedOfMem {B : ℕ} {cuts : List Box} (hcuts : ClosedBelowCuts B cuts)
    {b : Box} (hb : b ∈ cuts) : b.ClosedBelow B := by
  induction hcuts with
  | nil => simp at hb
  | cons hd _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hd
    · exact ih hb

def checkBoundedBlockWithPruning (oddSplit : OddSplitReplay) (fast : Bool) (B : ℕ)
    (prune : BoundedBranchPruning B) (fuel : ℕ) (b : Box) (cuts : List Box) (count value : ℕ) : Bool :=
  match expandPackedTokens count (bytesFromNat count value) 0 0 with
  | none => false
  | some data =>
    match replayWithSizeLimit true fast B boundedPoint boundedSweep prune oddSplit
        (fun q => cuts.any (boxEqual q)) fuel b data with
    | some [] => true
    | _ => false

theorem checkBoundedBlockWithPruning_closes {oddSplit : OddSplitReplay} {fast : Bool} {B : ℕ}
    {prune : BoundedBranchPruning B} {b : Box} {cuts : List Box}
    (hcuts : ClosedBelowCuts B cuts) (fuel count value : ℕ)
    (hlo : 1 < b.next) (hodd : Odd b.next)
    (h : checkBoundedBlockWithPruning oddSplit fast B prune fuel b cuts count value = true) :
    b.ClosedBelow B := by
  unfold checkBoundedBlockWithPruning at h
  split at h
  · contradiction
  · split at h
    · apply replayWithSizeLimit_closes _ hlo hodd ‹_›
      intro q hq
      obtain ⟨c, hc, he⟩ := List.any_eq_true.mp hq
      exact (boxEqual_iff_eq q c).mp he ▸ hcuts.closedOfMem hc
    · contradiction

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem primeSucc_dvd_powerSum_of_odd (p : ℕ) {e : ℕ} (he : Odd e) :
    p + 1 ∣ powerSum p e := by
  obtain ⟨k, rfl⟩ := he
  induction k with
  | zero => simp [powerSum, Nat.add_comm]
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega, powerSum, powerSum]
    rw [Nat.add_assoc]
    apply Nat.dvd_add ih
    have heq : 2 * k + 2 + 1 = (2 * k + 1 + 1) + 1 := by omega
    rw [heq, pow_succ p (2 * k + 1 + 1)]
    have hs : p ^ (2 * k + 1 + 1) + p ^ (2 * k + 1 + 1) * p =
        p ^ (2 * k + 1 + 1) * (p + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    rw [hs]
    exact dvd_mul_left _ _

private def fixedSigma (ss : List Slot) : ℕ :=
  ((ss.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod

private theorem oddSlot_product_dvd {ss : List Slot} {xs : Coordinates} {i : ℕ} {s : Slot}
    {x : ℕ × ℕ} (hfit : List.Forall₂ Slot.Fits ss xs)
    (hi : ss[i]? = some s) (hx : xs[i]? = some x) (hopen : s.fixed = false) (he : Odd x.2) :
    fixedSigma ss * (s.prime + 1) ∣ divisorSum xs := by
  induction hfit generalizing i with
  | nil => simp at hi
  | @cons t y ts ys ht _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi hx
      subst t
      subst y
      have hd : s.prime + 1 ∣ powerSum x.1 x.2 := by
        rw [ht.2.1]
        exact primeSucc_dvd_powerSum_of_odd x.1 he
      have htail : fixedSigma ts ∣ divisorSum ys := fixedPowerSum_prod_dvd ‹_›
      simpa only [fixedSigma, List.filter_cons, hopen, Bool.false_eq_true, if_false, divisorSum,
        List.map_cons, List.prod_cons, Nat.mul_comm] using Nat.mul_dvd_mul hd htail
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi hx
      have hd := ih hi hx
      cases htFixed : t.fixed
      · simpa only [fixedSigma, List.filter_cons, htFixed, Bool.false_eq_true, if_false, divisorSum,
          List.map_cons, List.prod_cons] using dvd_mul_of_dvd_right hd (powerSum y.1 y.2)
      · have heq : powerSum t.prime t.exponent = powerSum y.1 y.2 := by
          rw [ht.2.1, ht.2.2.2 htFixed]
        simpa only [fixedSigma, List.filter_cons, htFixed, if_true, divisorSum, List.map_cons,
          List.prod_cons, heq, Nat.mul_assoc] using
          Nat.mul_dvd_mul_left (powerSum y.1 y.2) hd

def oddSlotModulus (b : Box) (s : Slot) : ℕ :=
  Nat.gcd (2 * number b.minimum) (fixedSigma b.slots * (s.prime + 1))

theorem oddSlotModulus_dvd_append {b : Box} {xs : Coordinates} {i : ℕ} {s : Slot}
    {x : ℕ × ℕ} (hfit : List.Forall₂ Slot.Fits b.slots xs)
    (hi : b.slots[i]? = some s) (hx : xs[i]? = some x) (hopen : s.fixed = false) (he : Odd x.2)
    (tail : Coordinates) :
    oddSlotModulus b s ∣ 2 * number (xs ++ tail) ∧ oddSlotModulus b s ∣ divisorSum (xs ++ tail) := by
  constructor
  · rw [number_append]
    exact (Nat.gcd_dvd_left _ _).trans
      (Nat.mul_dvd_mul_left 2 (dvd_mul_of_dvd_left (minimum_dvd hfit) _))
  · rw [divisorSum_append]
    exact dvd_mul_of_dvd_left
      ((Nat.gcd_dvd_right _ _).trans (oddSlot_product_dvd hfit hi hx hopen he)) _

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def oddPrefixPaletteOk (b : Box) (s : Slot) (G k : ℕ) : Bool :=
  let pre := b.minimum.take k
  let data := buildCentralCover pre
  data.ok (number pre) (divisorSum pre - number pre) &&
    decide (2 * data.low ≤ divisorSum pre - number pre) &&
    knownTailLiftOk data.low G pre (b.minimum.drop k) &&
    paletteBudgetsOkAt true b (oddSlotModulus b s) G data

theorem oddPrefixPaletteOk_excludes {b : Box} {i G k : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hopen : s.fixed = false) (hok : oddPrefixPaletteOk b s G k = true)
    {xs ys : Coordinates} {x : ℕ × ℕ}
    (hmatch : b.Matches xs ys) (hx : xs[i]? = some x) (he : Odd x.2)
    (hv : PrimeCoordinates (xs ++ ys)) (hw : (number (xs ++ ys)).Weird)
    (hproper : ∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) : False := by
  simp only [oddPrefixPaletteOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hdata, hCT⟩, htail⟩, hbudget⟩ := hok
  apply paletteBudgetsOkAt_excludes
    (Q := fun cs => ∃ x, cs[i]? = some x ∧ Odd x.2) _ _ hbudget xs ys hmatch ⟨x, hx, he⟩
    hv hw hproper
  · rintro cs hfit ⟨y, hy, hyodd⟩ ts
    exact oddSlotModulus_dvd_append hfit hi hy hopen hyodd ts
  · intro hvalid
    have hstats := hbudget
    simp only [paletteBudgetsOkAt, Bool.and_eq_true, decide_eq_true_eq] at hstats
    exact prefixCoverFromData hvalid hdata hCT hstats.1.1.2.1 hstats.1.1.2.2.1
      hstats.1.1.1.1 htail

private theorem forall₂_slot_at {ss : List Slot} {xs : Coordinates} {i : ℕ} {s : Slot}
    (hfit : List.Forall₂ Slot.Fits ss xs) (hi : ss[i]? = some s) :
    ∃ x, xs[i]? = some x ∧ s.Fits x ∧
      ∀ t : Slot, t.Fits x → List.Forall₂ Slot.Fits (ss.set i t) xs := by
  induction hfit generalizing i with
  | nil => simp at hi
  | @cons t x ss xs hf rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst t
      exact ⟨x, rfl, hf, fun v hv => .cons hv rest⟩
    | succ i =>
      obtain ⟨y, hy, hfy, hreplace⟩ := ih hi
      exact ⟨y, hy, hfy, fun v hv => .cons hf (hreplace v hv)⟩

theorem closeBelow_of_oddSlotSplit {b : Box} {B i G k : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hopen : s.fixed = false)
    (hok : oddPrefixPaletteOk b s G k = true)
    (hfixed : Even s.exponent →
      ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B)
    (hraise : let step := if Even s.exponent then 2 else 1
      ({b with slots := b.slots.set i {s with exponent := s.exponent + step}} : Box).ClosedBelow B) :
    b.ClosedBelow B := by
  intro xs ys hmatch hv hsize hw hproper
  obtain ⟨x, hx, hfit, hreplace⟩ := forall₂_slot_at hmatch.1 hi
  obtain heven | hodd := Nat.even_or_odd x.2
  · have hmin := hfit.2.2.1
    by_cases hs : Even s.exponent
    · by_cases heq : s.exponent = x.2
      · exact hfixed hs xs ys
          ⟨hreplace _ ⟨hfit.1, hfit.2.1, hmin, fun _ => heq⟩, hmatch.2⟩ hv hsize hw hproper
      · have hstep : s.exponent + 2 ≤ x.2 := by
          obtain ⟨a, ha⟩ := hs
          obtain ⟨c, hc⟩ := heven
          omega
        exact hraise xs ys
          ⟨hreplace _ ⟨hfit.1, hfit.2.1, by simp [hs, hstep], by simp [hopen]⟩,
            hmatch.2⟩ hv hsize hw hproper
    · have hstep : s.exponent + 1 ≤ x.2 := by
        have hne : s.exponent ≠ x.2 := fun heq => hs (heq.symm ▸ heven)
        omega
      exact hraise xs ys
        ⟨hreplace _ ⟨hfit.1, hfit.2.1, by simp [hs, hstep], by simp [hopen]⟩,
          hmatch.2⟩ hv hsize hw hproper
  · exact oddPrefixPaletteOk_excludes hi hopen hok hmatch hx hodd hv hw hproper

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readOddSplit (b : Box) (data : List ℕ) : Option (Option (ℕ × Slot) × List ℕ) := do
  let (tag, rest) ← readVarNat 64 data
  if tag = 0 then some (none, rest)
  else do
    let s ← b.slots[tag - 1]?
    let (G, rest) ← readVarNat 64 rest
    let (k, rest) ← readVarNat 64 rest
    if !s.fixed && oddPrefixPaletteOk b s G k then some (some (tag - 1, s), rest)
    else none

def fangOddSplit : OddSplitReplay where
  verify := readOddSplit
  sound := by
    intro b data i s rest B h
    unfold readOddSplit at h
    obtain ⟨⟨tag, input⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · simp at h
    · obtain ⟨s', hs, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨G, input⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨k, remaining⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · have hgood : (!s'.fixed && oddPrefixPaletteOk b s' G k) = true := by assumption
        have ⟨he, htail⟩ := Prod.mk.inj (Option.some.inj h)
        have ⟨hi, hval⟩ := Prod.mk.inj (Option.some.inj he)
        subst i
        subst s
        obtain ⟨hopen, hcheck⟩ := Bool.and_eq_true_iff.mp hgood
        exact closeBelow_of_oddSlotSplit hs (by simpa using hopen) hcheck
      · contradiction

end OddWeirdSubproblems

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1

open Finset ArithmeticFunction

namespace OddWeirdFinalPrime

theorem final_prime_alternatives {P D q L g E : ℤ}
    (hg : 1 ≤ g) (hL : 1 ≤ L) (hD : 2 ≤ D) (hq : 3 ≤ q)
    (big : (2*g+1)*(2*L+8*g+8) ≤ P)
    (excess : E = 2*P-D*(q-1)) (low : L ≤ E) :
    (g*q ≤ P-2*L+1 ∧ D+2*L-1 ≤ q*P) ∨
    (q ≤ P-2*L+1 ∧ D+2*L-1 ≤ q ∧ E ≤ 2*P+D+q-L) ∨
    (L ≤ E ∧ E ≤ P-L) := by
  have gL : 0 ≤ g*L := mul_nonneg (by omega) (by omega)
  have gg : 0 ≤ g*g := mul_self_nonneg g
  have g1L : 0 ≤ (g-1)*L := mul_nonneg (by omega) (by omega)
  have pbound : 5*L ≤ P := by nlinarith only [big,hg,hL,gg,g1L]
  have dpos : 0 ≤ D := by omega
  have dlt : D < P := by nlinarith only [excess,low,hL,mul_nonneg (show 0 ≤ q-3 by omega) dpos]
  by_cases small : g*q ≤ P-2*L+1
  · left
    refine ⟨small,?_⟩
    have t := mul_le_mul_of_nonneg_right hq (show 0 ≤ P by omega)
    nlinarith only [t,dlt,pbound,hL]
  · have dcap : D < 8*g := by
      by_contra! h
      have k := mul_le_mul_of_nonneg_left h (show 0 ≤ q-1 by omega)
      have w := mul_nonneg (show 0 ≤ g by omega) (show 0 ≤ q-2 by omega)
      nlinarith only [small,k,w,excess,low,pbound,hL]
    have bigq : 2*L+8*g+8 < q := by
      by_contra! h
      have k := mul_le_mul_of_nonneg_left h (show 0 ≤ g by omega)
      nlinarith only [k,small,big,gg,gL,hg]
    by_cases overlap : q ≤ P-2*L+1
    · right; left
      have h := mul_nonneg dpos (show 0 ≤ q-1 by omega)
      exact ⟨overlap,by omega,by linarith only [excess,h,hD,bigq,hg,hL]⟩
    · right; right
      have k := mul_le_mul_of_nonneg_left hD (show 0 ≤ q-1 by omega)
      exact ⟨low,by nlinarith only [k,excess,overlap,pbound]⟩

theorem four_interval_join {P D q L A : ℤ} (w : q ≤ P-2*L+1) (v : D+2*L-1 ≤ q)
    (lo : L ≤ A) (hi : A ≤ 2*P+D+q-L) :
    (L ≤ A ∧ A ≤ P-L) ∨ (L ≤ A-q ∧ A-q ≤ P-L) ∨
    (L ≤ A-(P+D) ∧ A-(P+D) ≤ P-L) ∨
    (L ≤ A-(P+D+q) ∧ A-(P+D+q) ≤ P-L) := by omega

end OddWeirdFinalPrime

namespace OddWeirdRepeatedFinal

theorem repeated_bounds {P D q L : ℤ} (hD : 0<D) (hq : 3≤q)
    (large : 6*L≤P) (low : D*(q-2)<2*P) (high : 2*P<D*(q-1))
    (divone : ¬ D ∣ 2*P) :
    3≤D ∧ q≤P-2*L+1 := by
  have three : 3≤D := by
    by_contra! bad
    interval_cases D <;> simp at divone
  refine ⟨three,?_⟩
  have a := mul_le_mul_of_nonneg_right three (show 0≤q-2 by omega)
  omega

theorem nondivisor {P D q : ℤ} (hD : 0<D)
    (low : D*(q-2)<2*P) (high : 2*P<D*(q-1)) : ¬D ∣ 2*P := by
  rintro ⟨x,h⟩
  rw [h] at low high
  have a := (mul_lt_mul_iff_right₀ hD).mp low
  have b := (mul_lt_mul_iff_right₀ hD).mp high
  omega

theorem repeated_alternatives {P D q L g E : ℤ} (hg : 1≤g) (hL : 1≤L)
    (hD : 0<D) (hq : 3≤q) (big : (2*g+1)*(2*L+8*g+8)≤P)
    (low : D*(q-2)<2*P) (high : 2*P<D*(q-1)) (excess : E≤2*P+D-q) :
    (g*q≤P-2*L+1 ∧ D+2*L-1≤q*P ∧ E≤2*P+D+q*P-L) ∨
    (q≤P-2*L+1 ∧ D+2*L-1≤q ∧ E≤2*P+D+q-L) := by
  have gL := mul_nonneg (show 0≤g-1 by omega) (show 0≤L by omega)
  have gg := mul_self_nonneg g
  have pl : 6*L≤P := by nlinarith only [big,hg,gL,gg]
  have pd : D<2*P := by nlinarith only [low,mul_nonneg (show 0≤D by omega) (show 0≤q-3 by omega)]
  obtain ⟨_,qw⟩ := repeated_bounds hD hq pl low high (nondivisor hD low high)
  by_cases small : g*q≤P-2*L+1
  · left
    have covers := mul_le_mul_of_nonneg_right hq (show 0≤P by omega)
    exact ⟨small, by omega, by omega⟩
  · right
    have largeQ : 2*L+8*g+8<q := by
      by_contra! h
      have k := mul_le_mul_of_nonneg_left h (show 0≤g by omega)
      nlinarith only [k,small,big,gg,gL,hg,hL]
    have dcap : D<8*g := by
      by_contra! h
      have k := mul_le_mul_of_nonneg_right h (show 0≤q-2 by omega)
      have w := mul_nonneg (show 0≤g by omega) (show 0≤q-4 by omega)
      nlinarith only [k,low,small,pl,hL,w]
    exact ⟨qw,by omega,by omega⟩

theorem repeat_from_excess {P D q : ℤ} (hq : 0 < q-1) (hs : 0 < 2*P+D)
    (E : ℕ → ℤ) (base : E 0 = -D)
    (next : ∀ j, E (j+1) = q*E j+(2*P+D))
    (j : ℕ) (firstDef : E 1 < 0) (previousDef : E j < 0) (abundant : 0 < E (j+1)) :
    D*(q-2)<2*P ∧ 2*P<D*(q-1) ∧ E (j+1)≤2*P+D-q := by
  have closed (t : ℕ) : (q-1)*E t = q^t*(2*P-D*(q-2))-(2*P+D) := by
    induction t with
    | zero => rw [base,pow_zero]; ring
    | succ t ih =>
      rw [next,pow_succ]
      calc
        _ = q*((q-1)*E t)+(q-1)*(2*P+D) := by ring
        _ = _ := by rw [ih]; ring
  have c := closed (j+1)
  have prodPos := mul_pos hq abundant
  have pos : 0 < 2*P-D*(q-2) := by
    by_contra! h
    have x := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (show 0 ≤ q by omega) (j+1)) h
    omega
  have one := next 0
  rw [base] at one
  have qNonneg : 0≤q := by omega
  have neg := mul_le_mul_of_nonneg_left (show E j ≤ -1 by omega) qNonneg
  refine ⟨by omega,?_,?_⟩
  · nlinarith only [firstDef,one]
  · rw [next]; linarith only [neg]

end OddWeirdRepeatedFinal

namespace OddWeirdPowerLayers

theorem index_for_translate {A : Set ℤ} {T L H g r x : ℤ}
    (hr : 0<r) (wide : r*g≤H-L+1) (last : T∈A)
    (gap : ∀ k : ℤ,0≤k → k<T → ∃ i ∈ A, k - g < i ∧ i ≤ k)
    (lo : L≤x) (hi : x≤H+r*T) :
    ∃ i ∈ A,  L≤x-r*i ∧ x-r*i≤H := by
  by_cases finished : L+r*T≤x
  · exact ⟨T,last,by omega,by omega⟩
  let k := (x-L)/r
  have kp : k<T := Int.ediv_lt_of_lt_mul hr (by rw [mul_comm T r]; omega)
  obtain ⟨i,mem,lower,upper⟩ := gap k (Int.ediv_nonneg (by omega) (by omega)) kp
  have decomp := Int.emod_add_mul_ediv (x-L) r
  change (x-L)%r + r*k = x-L at decomp
  have remLo := Int.emod_nonneg (x-L) (by omega : r≠0)
  have remHi := Int.emod_lt_of_pos (x-L) hr
  have left := mul_le_mul_of_nonneg_left upper (le_of_lt hr)
  have right := mul_le_mul_of_nonneg_left (show k-g+1 ≤ i by omega) (le_of_lt hr)
  rw [mul_add,mul_sub,mul_one] at right
  exact ⟨i,mem,by omega,by omega⟩

theorem middle_next {A B C : Set ℤ} {T P b L g r : ℤ}
    (hr : 0<r) (wide : r*g≤P-2*L+1) (overlap : b+2*L≤P+r*T+1)
    (endA : T∈A) (gap : ∀ k : ℤ,0≤k → k<T → ∃ i ∈ A, k - g < i ∧ i ≤ k)
    (central : ∀ y : ℤ,L≤y → y≤P-L → y∈B)
    (layers : ∀ i ∈ A, ∀ y∈B,y+r*i∈C ∧ b+y+r*i∈C) :
    ∀ x : ℤ,L≤x → x≤b+P+r*T-L → x∈C := by
  intro x low high
  by_cases first : x≤P-L+r*T
  · obtain ⟨i,hi,h,k⟩ := index_for_translate hr (show r*g≤(P-L)-L+1 by omega) endA gap low first
    have represented := (layers i hi _ (central _ h k)).1
    convert represented using 1
    ring
  · obtain ⟨i,hi,h,k⟩ := index_for_translate (x:=x-b) hr (show r*g≤(P-L)-L+1 by omega) endA gap
      (show L≤x-b by omega) (show x-b≤(P-L)+r*T by omega)
    have represented := (layers i hi _ (central _ h k)).2
    convert represented using 1
    ring

end OddWeirdPowerLayers

theorem pseudoperfect_of_excess {m : ℕ} (pos : 0 < m) {s : Finset ℕ}
    (subset : s ⊆ m.properDivisors)
    (sum : (∑ d ∈ s, (d : ℤ)) = (sigma 1 m : ℤ) - 2 * (m : ℤ)) : m.Pseudoperfect := by
  classical
  have total : (sigma 1 m : ℤ) = (∑ d ∈ m.properDivisors, (d : ℤ)) + m := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    simp
  have rest := sum_sdiff subset (f := fun x : ℕ => (x : ℤ))
  refine ⟨pos, m.properDivisors \ s, sdiff_subset, Int.ofNat_inj.mp ?_⟩
  push_cast
  linarith only [sum,total,rest]

set_option maxHeartbeats 2400000 in

theorem certified_prime_power {b q j : ℕ} (bpos : 1 < b) (hq : q.Prime)
    (coprime : b.Coprime q) (q3 : 3 ≤ q)
    (primitive : ∀ d ∈ (b*q^(j+1)).properDivisors, d.Deficient)
    (L g : ℤ) (lpos : 1 ≤ L) (gpos : 1 ≤ g)
    (high : L ≤ (sigma 1 (b*q^(j+1)) : ℤ) - 2 * (b*q^(j+1) : ℕ)) :
    let P := ∑ d ∈ b.properDivisors, (d : ℤ)
    let R := fun x : ℤ => ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = x
    (2*g+1)*(2*L+8*g+8) ≤ P → (j = 0 → 2 ≤ (b : ℤ) - P) →
    (∀ y : ℤ, L ≤ y → y ≤ P-L → R y) →
    (∀ k : ℤ, 0 ≤ k → k < P → ∃ i : ℤ, R i ∧ k-g < i ∧ i ≤ k) →
    ¬(b*q^(j+1)).Weird := by
  classical
  let represented (n : ℕ) (x : ℤ) : Prop :=
    ∃ s : Finset ℕ, s ⊆ n.properDivisors ∧ (∑ d ∈ s, (d : ℤ)) = x
  let properTotal (n : ℕ) : ℤ := ∑ d ∈ n.properDivisors, (d : ℤ)
  let excess (n : ℕ) : ℤ := (sigma 1 n : ℕ) - 2*(n : ℤ)

  have combine {b m q : ℕ} (hm : 0 < m) (bm : b ∣ m) (hn : ¬q ∣ b)
      (hq : 1 < q) {s t : Finset ℕ} (hs : s ⊆ b.divisors) (ht : t ⊆ m.properDivisors) :
      represented (q*m) ((∑ d ∈ s, (d : ℤ)) + q * ∑ d ∈ t, (d : ℤ)) := by
    let f (x : ℕ) := q*x
    have positive : 0 < q := by omega
    have inj : Function.Injective f := fun x y eq => Nat.eq_of_mul_eq_mul_left positive eq
    have subset : s ⊆ (q*m).properDivisors := by
      intro x hx
      have d := Nat.dvd_of_mem_divisors (hs hx)
      have dm := d.trans bm
      refine Nat.mem_properDivisors.mpr ⟨dm.trans (dvd_mul_left _ _),?_⟩
      exact lt_of_le_of_lt (Nat.le_of_dvd hm dm) (by simpa using Nat.mul_lt_mul_of_pos_right hq hm)
    have scaled : t.image f ⊆ (q*m).properDivisors := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      obtain ⟨div,lt⟩ := Nat.mem_properDivisors.mp (ht hz)
      exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_left q div,Nat.mul_lt_mul_of_pos_left lt positive⟩
    have separate : Disjoint s (t.image f) := by
      apply Finset.disjoint_left.mpr
      intro x hx hx'
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx'
      exact hn ((dvd_mul_right q z).trans (Nat.dvd_of_mem_divisors (hs hx)))
    refine ⟨s ∪ t.image f,Finset.union_subset subset scaled,?_⟩
    rw [sum_union separate,sum_image (fun x _ y _ eq => inj eq),Finset.mul_sum]
    simp [f]

  have layers {b m q : ℕ} (hm : 0 < m) (bm : b ∣ m) (hn : ¬q ∣ b)
      (hq : 1<q) {i y : ℤ} (hi : represented m i) (hy : represented b y) :
      represented (q*m) (y+q*i) ∧ represented (q*m) (b+y+q*i) := by
    obtain ⟨s,hs,rfl⟩ := hy
    obtain ⟨t,ht,rfl⟩ := hi
    have hb : b≠0 := by
      intro z
      subst b
      exact hm.ne' (by simpa using bm)
    have full : insert b s ⊆ b.divisors := by
      rw [←Nat.insert_self_properDivisors hb]
      exact Finset.insert_subset_insert _ hs
    constructor
    · exact combine hm bm hn hq (hs.trans Nat.properDivisors_subset_divisors) ht
    · have nb : b ∉ s := fun h => Nat.self_notMem_properDivisors (hs h)
      simpa [sum_insert nb] using combine hm bm hn hq full ht
  have complement {n : ℕ} (hn : 0<n) {e : ℤ} (rep : represented n e)
      (total : (∑ x ∈ n.properDivisors, (x : ℤ)) = n+e) : ¬n.Weird := by
    obtain ⟨s,hs,h⟩ := rep
    rintro ⟨_,no⟩
    apply no (pseudoperfect_of_excess hn hs ?_)
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    push_cast
    linarith only [h,total]
  have sigma_split (n : ℕ) : (sigma 1 n : ℤ) = properTotal n + n := by
    rw [ArithmeticFunction.sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    simp [properTotal]

  have excess_step {b q : ℕ} (prime : q.Prime) (cop : b.Coprime q) (j : ℕ) :
      excess (b*q^(j+1)) = q*excess (b*q^j)+(sigma 1 b : ℕ) := by
    have recurEq : sigma 1 (b*q^(j+1)) = q*sigma 1 (b*q^j)+sigma 1 b := by
      rw [isMultiplicative_sigma.map_mul_of_coprime (cop.pow_right (j+1)),
          isMultiplicative_sigma.map_mul_of_coprime (cop.pow_right j),
          sigma_one_apply_prime_pow prime,sigma_one_apply_prime_pow prime,geom_sum_succ]
      ring
    dsimp [excess]
    rw [recurEq]
    push_cast
    ring

  have not_weird_repeated_final {b q j : ℕ} (basePos : 1 < b) (prime : q.Prime)
      (cop : b.Coprime q) (q3 : 3≤q) (L g : ℤ) (gpos : 1≤g) (lpos : 1≤L)
      (deficient : properTotal b < b)
      (large : (2*g+1)*(2*L+8*g+8)≤properTotal b)
      (middle : ∀ y : ℤ,L≤y → y≤properTotal b-L → represented b y)
      (gap : ∀ k : ℤ,0≤k → k<properTotal b → ∃ i : ℤ, represented b i ∧ k-g < i ∧ i ≤ k)
      (firstDef : excess (b*q)<0) (prevDef : excess (b*q^j)<0)
      (high : L≤excess (b*q^(j+1))) : ¬(b*q^(j+1)).Weird := by
    let P := properTotal b
    let D : ℤ := b-P
    let E (t : ℕ) := excess (b*q^t)
    have bpos : 0<b := by omega
    have qpos : 0<q := prime.pos
    have hq : (3 : ℤ)≤q := by exact_mod_cast q3
    have sig : (sigma 1 b : ℤ)=2*P+D := by rw [sigma_split]; dsimp [P,D]; ring
    have sPos : 0<2*P+D := by rw [←sig]; exact_mod_cast (sigma_pos_iff.mpr bpos : 0<sigma 1 b)
    have dPos : 0<D := by dsimp [D,P]; omega
    have recurEq (t : ℕ) : E (t+1)=(q : ℤ)*E t+(2*P+D) := by rw [←sig]; exact excess_step prime cop t
    have e0 : E 0 = -D := by simp only [E,pow_zero,mul_one,excess,sig]; dsimp [D]; ring
    have one : E 1<0 := by simpa [E] using firstDef
    obtain ⟨l,h,e⟩ := OddWeirdRepeatedFinal.repeat_from_excess (q:=(q:ℤ)) (by omega) sPos
      E e0 recurEq j one prevDef (lt_of_lt_of_le (by omega : 0<L) high)
    have alt := OddWeirdRepeatedFinal.repeated_alternatives (P:=P) (D:=D) (E:=E (j+1)) gpos lpos dPos hq large l h e
    have total : represented b P := ⟨_,fun _ h => h,rfl⟩
    have zero : represented b 0 := ⟨∅,by simp,by simp⟩
    have unit : represented b 1 := ⟨{1},by simpa using Nat.one_mem_properDivisors_iff_one_lt.mpr basePos,by simp⟩
    have translate (i y : ℤ) (hi : represented b i) (hy : represented b y) :
        represented (b*q^(j+1)) (y+q*i) ∧ represented (b*q^(j+1)) (b+y+q*i) := by
      have divis : b ∣ b*q^j := dvd_mul_right _ _
      have pos : 0<b*q^j := by positivity
      obtain ⟨t,sub,ht⟩ := hi
      have inclusion : represented (b*q^j) i := by
        refine ⟨t,fun d hd => ?_,ht⟩
        obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp (sub hd)
        exact Nat.mem_properDivisors.mpr ⟨dvd.trans divis,lt_of_lt_of_le lt (Nat.le_of_dvd pos divis)⟩
      have holds := layers pos divis (prime.coprime_iff_not_dvd.mp cop.symm) prime.one_lt inclusion hy
      convert holds using 2 <;> ring
    have can : represented (b*q^(j+1)) (E (j+1)) := by
      rcases alt with ⟨wide,join,cap⟩|⟨wide,join,cap⟩
      · exact OddWeirdPowerLayers.middle_next (A:=fun i => represented b i) (B:=fun y => represented b y)
          (C:=fun z => represented (b*q^(j+1)) z) (P:=P) (T:=P) (b:=(b:ℤ))
          (by omega : (0:ℤ)<q) (by simpa only [mul_comm (q:ℤ) g] using wide) (by change (b:ℤ)-P+2*L-1 ≤ q*P at join; omega) total gap middle (fun i hi y hy => translate i y hi hy)
          _ high (by change E (j+1) ≤ 2*P+((b:ℤ)-P)+q*P-L at cap; omega)
      · have bEq : P+D=(b:ℤ) := by dsimp [D]; ring
        rcases OddWeirdFinalPrime.four_interval_join wide join high cap with h|h|h|h
        · simpa using (translate 0 _ zero (middle _ h.1 h.2)).1
        · simpa using (translate 1 _ unit (middle _ h.1 h.2)).1
        · rw [bEq] at h
          simpa using (translate 0 _ zero (middle _ h.1 h.2)).2
        · rw [bEq] at h
          convert (translate 1 _ unit (middle _ h.1 h.2)).2 using 1
          ring
    apply complement (by positivity) can
    change properTotal (b*q^(j+1)) = _ + excess (b*q^(j+1))
    dsimp only [excess]
    rw [sigma_split]
    ring

  have not_weird_simple_final {b q : ℕ} (basePos : 1 < b) (prime : q.Prime)
      (cop : b.Coprime q) (q3 : 3≤q) (L g : ℤ) (gpos : 1≤g) (lpos : 1≤L)
      (deficient : 2 ≤ (b:ℤ) - properTotal b)
      (large : (2*g+1)*(2*L+8*g+8)≤properTotal b)
      (middle : ∀ y : ℤ,L≤y → y≤properTotal b-L → represented b y)
      (gap : ∀ k : ℤ,0≤k → k<properTotal b → ∃ i : ℤ, represented b i ∧ k-g < i ∧ i ≤ k)
      (high : L≤excess (b*q)) : ¬(b*q).Weird := by
    let P := properTotal b
    let D : ℤ := b-P
    let E := excess (b*q)
    have bpos : 0<b := by omega
    have qpos : 0<q := prime.pos
    have hq : (3 : ℤ)≤q := by exact_mod_cast q3
    have formula : E=2*P-D*(q-1) := by
      have first := excess_step prime cop 0
      simp only [pow_zero,pow_one,mul_one,zero_add] at first
      dsimp only [E,P,D]
      rw [first]
      unfold excess
      rw [sigma_split b]
      ring
    have cases' := OddWeirdFinalPrime.final_prime_alternatives gpos lpos deficient hq large formula high
    have total : represented b P := ⟨_,fun _ h => h,rfl⟩
    have zero : represented b 0 := ⟨∅,by simp,by simp⟩
    have unit : represented b 1 := ⟨{1},by simpa using Nat.one_mem_properDivisors_iff_one_lt.mpr basePos,by simp⟩
    have translate (i y : ℤ) (hi : represented b i) (hy : represented b y) :
        represented (b*q) (y+q*i) ∧ represented (b*q) (b+y+q*i) := by
      simpa only [mul_comm q b] using layers bpos (dvd_refl _) (prime.coprime_iff_not_dvd.mp cop.symm) prime.one_lt hi hy
    have can : represented (b*q) E := by
      rcases cases' with ⟨wide,join⟩|⟨wide,join,cap⟩|basic
      · have gb := mul_nonneg (show 0≤g-1 by omega) (show 0≤L by omega)
        have gg := mul_self_nonneg g
        have pL : L≤P := by change _≤P at large; nlinarith only [large,gpos,lpos,gb,gg]
        have qP := mul_le_mul_of_nonneg_right hq (show 0≤P by omega)
        have prod := mul_nonneg (show 0≤D by exact le_trans (by decide : (0:ℤ)≤2) deficient) (show 0≤(q:ℤ)-1 by omega)
        exact OddWeirdPowerLayers.middle_next (A:=fun i => represented b i) (B:=fun y => represented b y)
          (C:=fun z => represented (b*q) z) (P:=P) (T:=P) (b:=(b:ℤ)) (by omega : (0:ℤ)<q)
          (by simpa only [mul_comm (q:ℤ) g] using wide)
          (by change (b:ℤ)-P+2*L-1 ≤ q*P at join; omega) total gap middle (fun i hi y hy => translate i y hi hy)
          _ high (by dsimp only [D] at formula prod; omega)
      · have eq : P+D=(b:ℤ) := by dsimp [D]; ring
        rcases OddWeirdFinalPrime.four_interval_join wide join high cap with h|h|h|h
        · simpa using (translate 0 _ zero (middle _ h.1 h.2)).1
        · simpa using (translate 1 _ unit (middle _ h.1 h.2)).1
        · rw [eq] at h
          simpa using (translate 0 _ zero (middle _ h.1 h.2)).2
        · rw [eq] at h
          convert (translate 1 _ unit (middle _ h.1 h.2)).2 using 1
          ring
      · simpa using (translate 0 _ zero (middle _ basic.1 basic.2)).1
    apply complement (by positivity) can
    change properTotal (b*q) = _ + excess (b*q)
    dsimp only [excess]
    rw [sigma_split]
    ring

  intro P R large simple middle gap weird
  change (2*g+1)*(2*L+8*g+8) ≤ properTotal b at large
  change L ≤ excess (b*q^(j+1)) at high
  by_cases zero : j = 0
  · subst j
    simp only [zero_add, pow_one] at weird high
    exact not_weird_simple_final bpos hq coprime q3 L g gpos lpos
      (simple rfl) large middle gap high weird
  · have earlier (k : ℕ) (hk : k < j+1) : properTotal (b*q^k) < (b*q^k : ℕ) := by
      have mem : b*q^k ∈ (b*q^(j+1)).properDivisors := Nat.mem_properDivisors.mpr
        ⟨Nat.mul_dvd_mul_left b (pow_dvd_pow q hk.le),
         Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hq.one_lt hk) (by omega)⟩
      have defic := primitive _ mem
      change ∑ d ∈ (b*q^k).properDivisors, d < b*q^k at defic
      dsimp only [properTotal]
      rw [← Nat.cast_sum]
      exact_mod_cast defic
    have earlierEx (k : ℕ) (hk : k < j+1) : excess (b*q^k) < 0 := by
      dsimp only [excess]
      rw [sigma_split]
      linarith only [earlier k hk]
    have defBase : properTotal b < b := by simpa using earlier 0 (by omega)
    have defFirst : excess (b*q) < 0 := by simpa using earlierEx 1 (by omega)
    exact not_weird_repeated_final bpos hq coprime q3 L g gpos lpos defBase
      large middle gap defFirst (earlierEx j (by omega)) high weird

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1

namespace OddWeird

theorem primePowerCompletionIdentity {m q a e s : ℕ} (hq : q.Prime) (hc : m.Coprime q)
    (hs : (∑ d ∈ m.divisors, d) = s)
    (he : (∑ d ∈ (m * q ^ a).divisors, d) = 2 * (m * q ^ a) + e) :
    (2 * (m : ℤ) - (2 * m - s) * q) * (q : ℤ) ^ a = s + e * (q - 1 : ℤ) := by
  rw [(hc.pow_right a).sum_divisors_mul, hs, Nat.sum_divisors_prime_pow hq] at he
  have h := congrArg (fun v : ℕ => (v : ℤ)) he
  push_cast at h
  have hg := geom_sum_mul (q : ℤ) (a + 1)
  rw [pow_succ] at hg
  linear_combination (q - 1 : ℤ) * h - (s : ℤ) * hg

theorem primePowerCompletionWindow {m q a e s : ℕ} (hq : q.Prime) (hc : m.Coprime q)
    (hs : (∑ d ∈ m.divisors, d) = s) (ha : 2 ≤ a) (helt : e < s)
    (he : (∑ d ∈ (m * q ^ a).divisors, d) = 2 * (m * q ^ a) + e) :
    (s : ℤ) < (2 * m - s : ℤ) * q ∧ (2 * m - s : ℤ) * q < 2 * m := by
  have hi := primePowerCompletionIdentity hq hc hs he
  let Q : ℤ := q
  let S : ℤ := s
  let D : ℤ := 2 * m - S
  let H : ℤ := 2 * m - D * Q
  change H * Q ^ a = S + e * (Q - 1) at hi
  have hQ : 1 < Q := by dsimp [Q]; exact_mod_cast hq.one_lt
  have hE : (e : ℤ) < S := by dsimp [S]; exact_mod_cast helt
  have hS : 0 < S := by have := Int.natCast_nonneg e; omega
  have hH : 0 < H := by
    by_contra! h
    have ht := mul_nonpos_of_nonpos_of_nonneg h (pow_nonneg (by omega : 0 ≤ Q) a)
    have hh := mul_nonneg (Int.natCast_nonneg e) (by omega : 0 ≤ Q-1)
    omega
  have hpow : Q ^ 2 ≤ Q ^ a := pow_le_pow_right₀ (by omega) ha
  have hupper := mul_le_mul_of_nonneg_left hpow hH.le
  have heq := mul_lt_mul_of_pos_right hE (by omega : 0 < Q-1)
  have hl : H * Q * Q < S * Q := by nlinarith [hi, hupper, heq]
  have hl' : H * Q < S := lt_of_mul_lt_mul_right hl (by omega : 0 ≤ Q)
  change S < D * Q ∧ D * Q < 2 * m
  refine ⟨?_, by dsimp [H] at hH; omega⟩
  by_contra! h
  have hmul := mul_nonneg (sub_nonneg.mpr h) (by omega : 0 ≤ Q-1)
  dsimp [H, D] at hl' hmul
  nlinarith

end OddWeird

namespace OddWeirdSubproblems

open Finset

private theorem attained_below_of_prefixGap {ds : List ℕ} {G : ℕ}
    (hgap : PrefixGapBound G ds) (hG : 0 < G) (hnd : ds.Nodup) :
    ∀ k ≤ ds.sum, ∃ i, k < i + G ∧ i ≤ k ∧ HasSubsetSum ds.toFinset i := by
  induction ds using List.reverseRecOn with
  | nil =>
    intro k hk
    have hk0 : k = 0 := by simpa using hk
    subst k
    exact ⟨0, by omega, le_rfl, ∅, by simp, by simp⟩
  | append_singleton ds d ih =>
    rw [List.nodup_append] at hnd
    have split {ws : List ℕ} {R : ℕ} (h : PrefixGapBound R (ws ++ [d])) :
        PrefixGapBound R ws ∧ d ≤ R + ws.sum := by
      induction ws generalizing R with
      | nil => exact ⟨trivial, by simpa [PrefixGapBound] using h.1⟩
      | cons a as ih =>
        obtain ⟨ha, hh⟩ := h
        obtain ⟨hg, hd⟩ := ih hh
        exact ⟨⟨ha, hg⟩, by simp only [List.sum_cons]; omega⟩
    obtain ⟨hp, hd⟩ := split hgap
    have old_subset : ds.toFinset ⊆ (ds ++ [d]).toFinset := by
      intro x hx
      exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hx))
    intro k hk
    simp only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero] at hk
    by_cases hsmall : k ≤ ds.sum
    · obtain ⟨i, hg, hi, t, ht, hs⟩ := ih hp hnd.1 k hsmall
      exact ⟨i, hg, hi, t, ht.trans old_subset, hs⟩
    by_cases hbefore : k < d
    · exact ⟨ds.sum, by omega, by omega, ds.toFinset, old_subset,
        sum_toFinset_of_nodup hnd.1⟩
    · obtain ⟨i, hg, hi, t, ht, hs⟩ := ih hp hnd.1 (k - d) (by omega)
      have hnot : d ∉ t := by
        intro h
        exact hnd.2.2 d (List.mem_toFinset.mp (ht h)) d (by simp) rfl
      refine ⟨d + i, by omega, by omega, insert d t, ?_, ?_⟩
      · exact insert_subset (by simp) (ht.trans old_subset)
      · rw [sum_insert hnot, hs]

theorem attained_below_of_gapUpTo {n G k : ℕ}
    (hgap : GapUpTo n G) (hG : 0 < G) (hk : k ≤ ∑ d ∈ n.properDivisors, d) :
    ∃ i, k < i + G ∧ i ≤ k ∧ HasSubsetSum n.properDivisors i := by
  let ds := n.properDivisors.sort
  have hnd : ds.Nodup := Finset.sort_nodup _ _
  have hset : ds.toFinset = n.properDivisors := Finset.sort_toFinset _ _
  have hsum := sum_toFinset_of_nodup hnd
  rw [hset] at hsum
  have h : ∃ i, k < i + G ∧ i ≤ k ∧ HasSubsetSum ds.toFinset i :=
    attained_below_of_prefixGap hgap.prefixGapBound_sort hG hnd k (hsum ▸ hk)
  rwa [hset] at h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem lastPrime_dvd_of_excess {u p E : ℕ} (hp : p.Prime) (hc : u.Coprime p)
    (he : (∑ d ∈ (u * p).divisors, d) = 2 * (u * p) + E) :
    let s := ∑ d ∈ u.divisors, d
    let D := 2 * u - s
    D * p = s - E := by
  dsimp only
  have primeSum : (∑ d ∈ p.divisors, d) = p + 1 := by
    simpa [Finset.sum_range_succ, Nat.add_comm] using
      (Nat.sum_divisors_prime_pow (k := 1) (f := id) hp)
  rw [hc.sum_divisors_mul, primeSum, Nat.mul_add, Nat.mul_one] at he
  have hmul := Nat.sub_mul (2 * u) (∑ d ∈ u.divisors, d) p
  rw [Nat.mul_assoc] at hmul
  omega

theorem lastPrime_forced_of_small_excess {u p a E : ℕ} (hp : p.Prime)
    (hc : u.Coprime p) (ha : 2 ≤ a) (hdef : u.Deficient)
    (hE : E < ∑ d ∈ u.divisors, d)
    (he : (∑ d ∈ (u * p ^ a).divisors, d) = 2 * (u * p ^ a) + E) :
    let s := ∑ d ∈ u.divisors, d
    let D := 2 * u - s
    p = (2 * u - 1) / D ∧
      (2 * u - D * p) * p ^ a = s + E * (p - 1) := by
  let s := ∑ d ∈ u.divisors, d
  let D := 2 * u - s
  change p = (2 * u - 1) / D ∧ (2 * u - D * p) * p ^ a = s + E * (p - 1)
  have hss : s < 2 * u := by
    change (∑ d ∈ u.divisors, d) < 2 * u
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Deficient at hdef
    omega
  have hd : (D : ℤ) = 2 * (u : ℤ) - s := by
    dsimp [D]
    push_cast [Nat.cast_sub hss.le]
    rfl
  obtain ⟨hl, hh⟩ := OddWeird.primePowerCompletionWindow hp hc (s := s) rfl ha hE he
  rw [← hd] at hl hh
  have hl' : s < D * p := by exact_mod_cast hl
  have hh' : D * p < 2 * u := by exact_mod_cast hh
  have hd' : D + s = 2 * u := Nat.sub_add_cancel hss.le
  constructor
  · symm
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm]
      omega
    · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm p D]
      omega
  have iden := OddWeird.primePowerCompletionIdentity hp hc (s := s) rfl he
  rw [← hd] at iden
  have hmul : D * p ≤ 2 * u := hh'.le
  have hpre : 1 ≤ p := hp.one_lt.le
  exact_mod_cast (show ((2 * u - D * p : ℕ) : ℤ) * (p : ℤ)^a =
      (s : ℤ) + (E : ℤ) * ((p - 1 : ℕ) : ℤ) by
    push_cast [Nat.cast_sub hmul, Nat.cast_sub hpre]
    exact iden)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset
open OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1

theorem lastPrime_not_weird_of_small_excess_check {B u p a C G : ℕ}
    (hu : 1 < u) (hp : p.Prime) (hp3 : 3 ≤ p) (hc : u.Coprime p) (ha : 0 < a)
    (hbound : u * p ^ a < B)
    (hprim : ∀ d ∈ (u * p ^ a).properDivisors, d.Deficient)
    (hC : 0 < C) (hG : 0 < G)
    (hwidth : (2 * G + 1) * (2 * C + 8 * G + 8) ≤ ∑ d ∈ u.properDivisors, d)
    (hdef : 2 ≤ u - ∑ d ∈ u.properDivisors, d)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C))
    (hdense : DenseLowSums u.properDivisors C G)
    (hsmall : let s := ∑ d ∈ u.divisors, d
      let D := 2 * u - s
      let q := (2 * u - 1) / D
      ∀ E, 0 < E → E < C →
        HasSubsetSum u.properDivisors E ∨
          ((s - E) % D ≠ 0 ∧ (p ≠ q ∨ B ≤ u * q ^ 2 ∨
            s + E * (q - 1) < (2 * u - D * q) * q ^ 2))) :
    ¬ (u * p ^ a).Weird := by
  intro hw
  let n := u * p ^ a
  let T := ∑ d ∈ u.properDivisors, d
  let E := (∑ d ∈ n.properDivisors, d) - n
  let s := ∑ d ∈ u.divisors, d
  let D := 2 * u - s
  have hs : s = T + u := Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hT : 2 * C ≤ T := by
    have h := (Nat.le_mul_of_pos_left (2 * C + 8 * G + 8) (by omega : 0 < 2 * G + 1)).trans hwidth
    omega
  have hdefT : 2 ≤ u - T := hdef
  have hsC : C ≤ s := by omega
  have he0 : 0 < E := Nat.sub_pos_of_lt hw.1
  have he : (∑ d ∈ n.divisors, d) = 2 * n + E := by
    have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    have hab : n < ∑ d ∈ n.properDivisors, d := hw.1
    dsimp [E]
    omega
  have hcastE : ((ArithmeticFunction.sigma 1 n : ℕ) : ℤ) - 2 * (n : ℤ) = E := by
    rw [ArithmeticFunction.sigma_one_apply, he]
    push_cast
    ring
  by_cases hlow : E < C
  · rcases hsmall E he0 hlow with ⟨t, ht, hsum⟩ | ⟨hrem, hpower⟩
    · have hsub := properDivisors_subset_of_dvd hw.1.pos (dvd_mul_right u (p ^ a))
      have hcast : (∑ d ∈ t, (d : ℤ)) = (E : ℤ) := by rw [← Nat.cast_sum, hsum]
      exact hw.2 (pseudoperfect_of_excess hw.1.pos (ht.trans hsub) (hcast.trans hcastE.symm))
    by_cases hfirst : a = 1
    · have hfirstE : (∑ d ∈ (u * p).divisors, d) = 2 * (u * p) + E := by
        simpa [n, hfirst] using he
      have hmul : D * p = s - E := lastPrime_dvd_of_excess hp hc hfirstE
      exact hrem (Nat.mod_eq_zero_of_dvd ⟨p, hmul.symm⟩)
    · have ha2 : 2 ≤ a := by omega
      have hdefu : u.Deficient := by change T < u; omega
      obtain ⟨hforced, hid⟩ :=
        lastPrime_forced_of_small_excess hp hc ha2 hdefu (hlow.trans_le hsC) he
      have hpow : p ^ 2 ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha2
      rcases hpower with h | h | h
      · exact h hforced
      · rw [← hforced] at h
        exact hbound.not_ge (h.trans (Nat.mul_le_mul_left u hpow))
      · rw [← hforced] at h
        exact (h.not_ge ((Nat.mul_le_mul_left (2 * u - D * p) hpow).trans_eq hid))
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    have high : (C : ℤ) ≤ (ArithmeticFunction.sigma 1 (u * p ^ (j + 1)) : ℤ) -
        2 * ((u * p ^ (j + 1) : ℕ) : ℤ) := by
      change (C : ℤ) ≤ _ - 2 * (n : ℤ)
      rw [hcastE]
      exact_mod_cast Nat.le_of_not_lt hlow
    have hTZ : (∑ d ∈ u.properDivisors, (d : ℤ)) = (T : ℤ) := by simp [T]
    have hbig : (2 * (G : ℤ) + 1) * (2 * (C : ℤ) + 8 * (G : ℤ) + 8) ≤
        ∑ d ∈ u.properDivisors, (d : ℤ) := by
      rw [hTZ]
      exact_mod_cast hwidth
    have hdefZ : (2 : ℤ) ≤ (u : ℤ) - ∑ d ∈ u.properDivisors, (d : ℤ) := by
      rw [hTZ]
      omega
    refine certified_prime_power hu hp hc hp3 hprim (C : ℤ) (G : ℤ)
      (by omega) (by omega) high hbig (fun _ => hdefZ) ?_ ?_ hw
    · intro y hy hy'
      rw [hTZ] at hy'
      have hyn : y = (y.toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
      obtain ⟨t, ht, hs'⟩ := hcover y.toNat (by omega) (by omega)
      refine ⟨t, ht, ?_⟩
      rw [hyn, ← Nat.cast_sum, hs']
    · intro k hk hk'
      rw [hTZ] at hk'
      have hkn : k = (k.toNat : ℤ) := (Int.toNat_of_nonneg hk).symm
      obtain ⟨i, hi, hik, t, ht, hs'⟩ := attained_below_of_gapUpTo
        (gapUpTo_of_central_and_low hG hT hcover hdense) hG (k := k.toNat) (by omega)
      refine ⟨(i : ℤ), ⟨t, ht, ?_⟩, by omega, by omega⟩
      rw [← Nat.cast_sum, hs']

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def lastPrimeBoxOk (B : ℕ) (b : Box) (G k : ℕ) : Bool :=
  let fs := b.minimum
  let u := number fs
  let s := divisorSum fs
  let T := s - u
  let D := 2 * u - s
  let q := (2 * u - 1) / D
  let pre := fs.take k
  let data := buildCentralCover pre
  let C := data.low
  let bits := subsetBits data.seed
  decide (1 < u ∧ 0 < G ∧ 0 < C ∧ 2 ≤ D ∧ b.remaining = 1 ∧
    (2 * G + 1) * (2 * C + 8 * G + 8) ≤ T ∧
    2 * C ≤ divisorSum pre - number pre) &&
  b.slots.all Slot.fixed &&
  data.ok (number pre) (divisorSum pre - number pre) &&
  lowDensityOk data.seed C G &&
  knownTailLiftOk C G pre (fs.drop k) &&
  (List.range C).all (fun E => decide (E = 0) || bits.testBit E ||
    decide ((s - E) % D ≠ 0 ∧ (q < b.next ∨ q % 2 = 0 ∨ B ≤ u * q ^ 2 ∨
      s + E * (q - 1) < (2 * u - D * q) * q ^ 2)))

private theorem coordinates_eq_of_fixed {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hf : ∀ s ∈ ss, s.fixed = true) :
    xs = ss.map Slot.minimum := by
  induction h with
  | nil => rfl
  | @cons s x ss xs hx _ ih =>
    have hx' : x = s.minimum := Prod.ext hx.2.1.symm (hx.2.2.2 (hf s (by simp))).symm
    rw [List.map_cons, hx', ih (fun t ht => hf t (List.mem_cons_of_mem _ ht))]

theorem lastPrimeBoxOk_closes {B G k : ℕ} {b : Box}
    (hok : lastPrimeBoxOk B b G k = true) : b.ClosedBelow B := by
  dsimp only [lastPrimeBoxOk] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨hu, hG, hC, hD, hr, hwidth, hpre⟩, hfixed⟩, hdata⟩, hden⟩, htail⟩, hlow⟩ := hok
  intro xs ys ⟨hfit, htailFit, hlen⟩ hv hB hw hprim
  have hxs : xs = b.minimum := coordinates_eq_of_fixed hfit hfixed
  subst xs
  have hyLen : ys.length = 1 := hlen.trans hr
  obtain ⟨⟨p, a⟩, rfl⟩ : ∃ y : ℕ × ℕ, ys = [y] := by
    cases ys with
    | nil => simp at hyLen
    | cons y rest =>
      have he : rest = [] := List.length_eq_zero_iff.mp (by simpa using hyLen)
      exact ⟨y, by rw [he]⟩
  obtain ⟨hpNext, hp3, hp, hodd, ha, _⟩ := htailFit
  have hnum : number (b.minimum ++ [(p, a)]) = number b.minimum * p ^ a := by
    rw [number_append, number_cons]
    simp only [show number [] = 1 from rfl, mul_one]
  rw [hnum] at hB hw hprim
  have hvm := primeCoordinates_left hv
  have hsum := divisorSum_eq hvm
  have hproperSum := properSum_of_validCoordinates hvm
  have hsub := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := number b.minimum)
  have hc : (number b.minimum).Coprime p := by
    apply Nat.Coprime.symm
    exact coprime_coordinateProduct hp hvm.1 fun x hx =>
      ((List.pairwise_append.mp hv.2).2.2 x hx (p, a) (by simp)).ne.symm
  obtain ⟨hcover, hnd, hseed⟩ :=
    prefixCoverFromData hvm hdata hpre hC hG hden htail
  rw [← hproperSum] at hcover hwidth
  have hdef : 2 ≤ number b.minimum - ∑ d ∈ (number b.minimum).properDivisors, d := by
    rw [hsum, hsub] at hD
    omega
  refine lastPrime_not_weird_of_small_excess_check hu hp hp3 hc ha hB hprim hC hG
    hwidth hdef hcover ((lowDensityOk_sound hnd hden).mono hseed) ?_ hw
  dsimp only
  intro E hE0 hEC
  obtain h0 | hbit | ⟨hrem, hprime⟩ :=
    (by
      have h := hlow E (List.mem_range.mpr hEC)
      simpa only [Bool.or_eq_true, decide_eq_true_eq, or_assoc] using h :
        E = 0 ∨ (subsetBits (buildCentralCover (b.minimum.take k)).seed).testBit E = true ∨
          ((divisorSum b.minimum - E) % (2 * number b.minimum - divisorSum b.minimum) ≠ 0 ∧ _))
  · omega
  · obtain ⟨t, ht, hsum⟩ := testBit_subsetBits hnd hbit
    exact Or.inl ⟨t, ht.trans hseed, hsum⟩
  · rw [← hsum]
    refine Or.inr ⟨hrem, ?_⟩
    rcases hprime with h | h | h | h
    · exact Or.inl (fun he => (h.not_ge (he ▸ hpNext)).elim)
    · refine Or.inl fun he => ?_
      obtain ⟨i, hi⟩ := hodd
      rw [← he] at h
      omega
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readLastPrimePruning (B : ℕ) (b : Box) (data : List ℕ) :
    Option (Bool × List ℕ) :=
  match data with

  | 128 :: 0 :: tail => do
    let (G, tail) ← readVarNat 64 tail
    let (k, tail) ← readVarNat 64 tail
    if lastPrimeBoxOk B b G k then some (true, tail) else none
  | _ => (boundedPalettePruningWith true).verify b data

def lastPrimePruning (B : ℕ) : BoundedBranchPruning B where
  verify := readLastPrimePruning B
  sound := by
    intro b data tail h
    unfold readLastPrimePruning at h
    split at h
    · obtain ⟨⟨G, rest⟩, _, he⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨k, remaining⟩, _, he⟩ := Option.bind_eq_some_iff.mp he
      dsimp only at he
      split at he
      · exact lastPrimeBoxOk_closes ‹_›
      · contradiction
    · exact closedBelow_of_closed ((boundedPalettePruningWith true).sound h) B

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def splitPivot {α : Type} : List α → ℕ → Option (List α × α × List α)
  | [], _ => none
  | a :: as, 0 => some ([], a, as)
  | a :: as, i + 1 =>
    (splitPivot as i).map fun (left, pivot, right) => (a :: left, pivot, right)

private theorem splitPivot_rel {α β : Type} {rel : α → β → Prop}
    {as : List α} {bs : List β} (h : List.Forall₂ rel as bs) (i : ℕ)
    {left : List α} {s : α} {right : List α}
    (hs : splitPivot as i = some (left, s, right)) :
    as = left ++ s :: right ∧
      ∃ ys x zs, bs = ys ++ x :: zs ∧ List.Forall₂ rel left ys ∧
        rel s x ∧ List.Forall₂ rel right zs := by
  induction h generalizing i left s right with
  | nil => simp [splitPivot] at hs
  | @cons a b as bs hab habs ih =>
    cases i with
    | zero =>
      simp only [splitPivot, Option.some.injEq, Prod.mk.injEq] at hs
      rcases hs with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, [], b, bs, rfl, .nil, hab, habs⟩
    | succ i =>
      cases hp : splitPivot as i with
      | none => simp [splitPivot, hp] at hs
      | some triple =>
        obtain ⟨ls, p, rs⟩ := triple
        simp only [splitPivot, hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
        rcases hs with ⟨rfl, rfl, rfl⟩
        obtain ⟨has, ys, x, zs, hbs, hy, hx, hz⟩ := ih i hp
        exact ⟨congrArg (List.cons a) has, b :: ys, x, zs,
          congrArg (List.cons b) hbs, .cons hab hy, hx, hz⟩

private def capCoordinates (room : ℕ) (left : List Slot) (pivot : Slot) (right : List Slot)
    (raise : ℕ) : Coordinates :=
  left.map (exponentCapSlot room) ++
    (pivot.prime, pivot.exponent + raise) :: right.map (exponentCapSlot room)

def capNonabundant (cs : Coordinates) : Bool :=
  decide (divisorSum cs ≤ 2 * number cs)

def jointExponentCapOk (B : ℕ) (b : Box) (i threshold : ℕ) : Bool :=
  match splitPivot (exponentCapSlots b) i with
  | none => false
  | some (left, pivot, right) =>
    let room := exponentBudget B b
    (decide (0 < threshold ∧ threshold ≤ Nat.log pivot.prime room) && !pivot.fixed) &&
      capNonabundant (capCoordinates room left pivot right (threshold - 1)) &&
      capNonabundant (capCoordinates (room / pivot.prime ^ threshold) left pivot right
        (Nat.log pivot.prime room))

def exponentCost : List Slot → Coordinates → ℕ
  | s :: ss, x :: xs => s.prime ^ (x.2 - s.exponent) * exponentCost ss xs
  | _, _ => 1

theorem cost_pos_and_bound {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ NumericalFit ss xs) :
    0 < number (ss.map Slot.minimum) ∧ 0 < exponentCost ss xs ∧
      number (ss.map Slot.minimum) * exponentCost ss xs ≤ number xs := by
  induction h with
  | nil => decide
  | @cons s x ss xs hx h ih =>
    have hp : 0 < s.prime := Nat.zero_lt_one.trans hx.1
    have he := hx.2.2.1
    obtain ⟨hm, hc, hbound⟩ := ih
    simp only [List.map_cons, number_cons, Slot.minimum, exponentCost]
    refine ⟨Nat.mul_pos (pow_pos hp _) hm, Nat.mul_pos (pow_pos hp _) hc, ?_⟩
    calc
      s.prime ^ s.exponent * number (ss.map Slot.minimum) *
          (s.prime ^ (x.2 - s.exponent) * exponentCost ss xs) =
        (s.prime ^ s.exponent * s.prime ^ (x.2 - s.exponent)) *
          (number (ss.map Slot.minimum) * exponentCost ss xs) := by ac_rfl
      _ = s.prime ^ x.2 * (number (ss.map Slot.minimum) * exponentCost ss xs) := by
        rw [← pow_add, Nat.add_sub_of_le he]
      _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left hx.2.1 _) hbound

def indexProduct (cs : Coordinates) : ℚ :=
  (cs.map fun x => index x.1 x.2).prod

theorem indexProduct_cap {ss : List Slot} {xs : Coordinates} {room : ℕ}
    (hf : List.Forall₂ NumericalFit ss xs) (hc : exponentCost ss xs ≤ room) :
    indexProduct xs ≤ indexProduct (ss.map (exponentCapSlot room)) := by
  induction hf with
  | nil => exact le_rfl
  | @cons s x ss xs hx hf ih =>
    obtain ⟨_, ht, _⟩ := cost_pos_and_bound hf
    have hp : 0 < s.prime := Nat.zero_lt_one.trans hx.1
    have hd : 0 < s.prime ^ (x.2 - s.exponent) := pow_pos hp _
    change s.prime ^ (x.2 - s.exponent) * exponentCost ss xs ≤ room at hc
    have hhead := (Nat.le_mul_of_pos_right _ ht).trans hc
    have htail := (Nat.le_mul_of_pos_left _ hd).trans hc
    have he : x.2 ≤ (exponentCapSlot room s).2 := by
      cases hs : s.fixed
      · have hl := Nat.le_log_of_pow_le hx.1 hhead
        have he := hx.2.2.1
        simp only [exponentCapSlot, hs, Bool.false_eq_true, if_false]
        omega
      · simpa [exponentCapSlot, hs] using (hx.2.2.2 hs).ge
    simp only [indexProduct, List.map_cons, List.prod_cons]
    exact mul_le_mul (index_le_of_numericalFit hx he) (ih htail)
      (coordinate_prod_nonneg xs) (index_nonneg _ _)

private theorem cost_append {ls rs : List Slot} {ys zs : Coordinates}
    (h : List.Forall₂ NumericalFit ls ys) :
    exponentCost (ls ++ rs) (ys ++ zs) = exponentCost ls ys * exponentCost rs zs := by
  induction h with
  | nil => simp [exponentCost]
  | cons hx _ ih => simp only [List.cons_append, exponentCost, ih, Nat.mul_assoc]

private theorem jointCaps_sound {B : ℕ} {b : Box} {xs ys : Coordinates} {i threshold : ℕ}
    (hnext : 1 < b.next) (hodd : Odd b.next)
    (hfit : b.Matches xs ys) (hsize : number (xs ++ ys) < B)
    (hcheck : jointExponentCapOk B b i threshold = true) :
    ∃ cs, indexProduct (xs ++ ys) ≤ indexProduct cs ∧ capNonabundant cs = true := by
  cases hp : splitPivot (exponentCapSlots b) i with
  | none => simp [jointExponentCapOk, hp] at hcheck
  | some triple =>
    obtain ⟨left, pivot, right⟩ := triple
    simp only [jointExponentCapOk, hp, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    obtain ⟨⟨⟨⟨ht, _⟩, _⟩, hlo⟩, hhi⟩ := hcheck
    have hf := numericalFit_of_matches hnext hodd hfit
    obtain ⟨hslots, before, actual, after, hactual, hb, hx, ha⟩ := splitPivot_rel hf i hp
    let room := exponentBudget B b
    have hcost : exponentCost (exponentCapSlots b) (xs ++ ys) ≤ room := by
      obtain ⟨hpos, _, hbound⟩ := cost_pos_and_bound hf
      apply (Nat.le_div_iff_mul_le (exponentCapSlots_minimum_eq b ▸ hpos)).2
      rw [← exponentCapSlots_minimum_eq, Nat.mul_comm]
      exact hbound.trans (by omega)
    let w := pivot.prime ^ (actual.2 - pivot.exponent)
    let l := exponentCost left before
    let r := exponentCost right after
    have hjoint : l * w * r ≤ room := by
      simpa only [hslots, hactual, cost_append hb, exponentCost, Nat.mul_assoc, w, l, r] using hcost
    have hlpos : 0 < l := (cost_pos_and_bound hb).2.1
    have hrpos : 0 < r := (cost_pos_and_bound ha).2.1
    have hp0 : 0 < pivot.prime := Nat.zero_lt_one.trans hx.1
    have hwpos : 0 < w := pow_pos hp0 _
    have hlo_cap : l ≤ room := (Nat.le_mul_of_pos_right _ hwpos).trans
      ((Nat.le_mul_of_pos_right _ hrpos).trans hjoint)
    have hro_cap : r ≤ room := (Nat.le_mul_of_pos_left _ (Nat.mul_pos hlpos hwpos)).trans hjoint
    have hw_cap : w ≤ room := (Nat.le_mul_of_pos_left _ hlpos).trans
      ((Nat.le_mul_of_pos_right _ hrpos).trans hjoint)
    have hcombine (R e : ℕ) (hl : l ≤ R) (hr : r ≤ R)
        (he : actual.2 ≤ pivot.exponent + e) :
        indexProduct (xs ++ ys) ≤ indexProduct (capCoordinates R left pivot right e) := by
      have hleft := indexProduct_cap hb hl
      have hright := indexProduct_cap ha hr
      have hpivot := index_le_of_numericalFit hx he
      rw [hactual]
      simp only [capCoordinates, indexProduct, List.map_append, List.prod_append,
        List.map_cons, List.prod_cons] at hleft hright ⊢
      exact mul_le_mul hleft
        (mul_le_mul hpivot hright (coordinate_prod_nonneg after) (index_nonneg _ _))
        (mul_nonneg (index_nonneg _ _) (coordinate_prod_nonneg after))
        (coordinate_prod_nonneg (left.map (exponentCapSlot R)))
    by_cases hbelow : actual.2 < pivot.exponent + threshold
    · exact ⟨_, hcombine room (threshold - 1) hlo_cap hro_cap (by omega), hlo⟩
    · have hpower : pivot.prime ^ threshold ≤ w := Nat.pow_le_pow_right hp0 (by omega)
      have hcharge : pivot.prime ^ threshold * (l * r) ≤ room := by
        calc
          pivot.prime ^ threshold * (l * r) ≤ w * (l * r) :=
            Nat.mul_le_mul_right _ hpower
          _ = l * w * r := by ac_rfl
          _ ≤ room := hjoint
      have hroom : l * r ≤ room / pivot.prime ^ threshold :=
        (Nat.le_div_iff_mul_le (pow_pos hp0 _)).2 (by rw [Nat.mul_comm]; exact hcharge)
      have hlog : actual.2 - pivot.exponent ≤ Nat.log pivot.prime room :=
        Nat.le_log_of_pow_le hx.1 hw_cap
      have hbase := hx.2.2.1
      exact ⟨_, hcombine _ (Nat.log pivot.prime room)
        ((Nat.le_mul_of_pos_right _ hrpos).trans hroom)
        ((Nat.le_mul_of_pos_left _ hlpos).trans hroom) (by omega), hhi⟩

theorem jointExponentCapOk_closes {b : Box} {B i threshold : ℕ}
    (hnext : 1 < b.next) (hodd : Odd b.next)
    (hcheck : jointExponentCapOk B b i threshold = true) : b.ClosedBelow B := by
  intro xs ys hmatch hcoords hsize hw _
  obtain ⟨cs, hle, hcap⟩ := jointCaps_sound hnext hodd hmatch hsize hcheck
  unfold indexProduct at hle
  rw [coordinate_index_eq, coordinate_index_eq, divisorSum_eq hcoords, ← Nat.abundancyIndex] at hle
  have hc : (divisorSum cs : ℚ) ≤ 2 * number cs := by
    exact_mod_cast (of_decide_eq_true hcap : divisorSum cs ≤ 2 * number cs)
  have hz : (0 : ℚ) ≤ number cs := by positivity
  have hupper : (divisorSum cs : ℚ) / number cs ≤ 2 := by
    refine (div_le_div_of_nonneg_right hc hz).trans ?_
    by_cases h0 : (number cs : ℚ) = 0 <;> simp [h0]
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge (hle.trans hupper)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readJointExponentPruning (B : ℕ) (b : Box) (data : List ℕ) :
    Option (Bool × List ℕ) :=
  match data with

  | 129 :: 0 :: tail => do
    let (i, tail) ← readVarNat 64 tail
    let (threshold, tail) ← readVarNat 64 tail
    if 1 < b.next ∧ Odd b.next ∧ jointExponentCapOk B b i threshold = true then
      some (true, tail)
    else none
  | _ => (lastPrimePruning B).verify b data

def jointExponentPruning (B : ℕ) : BoundedBranchPruning B where
  verify := readJointExponentPruning B
  sound := by
    intro b data tail h
    unfold readJointExponentPruning at h
    split at h
    · obtain ⟨⟨i, rest⟩, _, he⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨threshold, remaining⟩, _, he⟩ := Option.bind_eq_some_iff.mp he
      dsimp only at he
      split at he
      · rename_i hcheck
        exact jointExponentCapOk_closes hcheck.1 hcheck.2.1 hcheck.2.2
      · contradiction
    · exact (lastPrimePruning B).sound h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private theorem twoTail_factorization {u s p q E : ℕ}
    (hp : s * (p + 1) < 2 * (u * p)) (hq : s * (q + 1) < 2 * (u * q))
    (he : s * (p + 1) * (q + 1) = 2 * (u * p * q) + E) :
    let δ := 2 * u - s
    let x := δ * p - s
    let y := δ * q - s
    0 < δ ∧ 0 < x ∧ 0 < y ∧ x * y = 2 * u * s - δ * E := by
  dsimp only
  let δ := 2 * u - s
  let x := δ * p - s
  let y := δ * q - s
  change 0 < δ ∧ 0 < x ∧ 0 < y ∧ x * y = 2 * u * s - δ * E
  have hs : s < 2 * u := by
    by_contra! h
    have hm := Nat.mul_le_mul_right p h
    rw [Nat.mul_add] at hp
    nlinarith [hm]
  have hδ : δ + s = 2 * u := Nat.sub_add_cancel hs.le
  have hdiff {r : ℕ} (hr : s * (r + 1) < 2 * (u * r)) : s < δ * r := by
    have hmul := congrArg (· * r) hδ
    rw [Nat.add_mul] at hmul
    rw [Nat.mul_add, Nat.mul_one] at hr
    nlinarith
  have hxp := hdiff hp
  have hyq := hdiff hq
  have hx : x + s = δ * p := Nat.sub_add_cancel hxp.le
  have hy : y + s = δ * q := Nat.sub_add_cancel hyq.le
  have hmain : x * y + δ * E = 2 * u * s := by
    zify at hδ hx hy he ⊢
    linear_combination
      - (δ : ℤ) * he + ((δ : ℤ) * p * q + s) * hδ +
      (y : ℤ) * hx + ((δ : ℤ) * p - s) * hy
  exact ⟨Nat.sub_pos_of_lt hs, Nat.sub_pos_of_lt hxp, Nat.sub_pos_of_lt hyq, by omega⟩

theorem twoTail_dvd_of_excess {u p q E : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hup : u.Coprime p) (huq : u.Coprime q)
    (hdefp : (u * p).Deficient) (hdefq : (u * q).Deficient)
    (he : (∑ d ∈ (u * p * q).divisors, d) = 2 * (u * p * q) + E) :
    let s := ∑ d ∈ u.divisors, d
    let δ := 2 * u - s
    let x := δ * p - s
    let K := 2 * u * s - δ * E
    0 < δ ∧ 0 < x ∧ 0 < K ∧ x ∣ K ∧ x * x ≤ K ∧
      p = (x + s) / δ ∧ q = (K / x + s) / δ := by
  let s := ∑ d ∈ u.divisors, d
  let δ := 2 * u - s
  let x := δ * p - s
  let y := δ * q - s
  let K := 2 * u * s - δ * E
  change 0 < δ ∧ 0 < x ∧ 0 < K ∧ x ∣ K ∧ x * x ≤ K ∧
    p = (x + s) / δ ∧ q = (K / x + s) / δ
  have primeSum {r : ℕ} (hr : r.Prime) : (∑ d ∈ r.divisors, d) = r + 1 := by
    simpa [Finset.sum_range_succ, Nat.add_comm] using
      (Nat.sum_divisors_prime_pow (k := 1) (f := id) hr)
  have factor {r : ℕ} (hr : r.Prime) (hc : u.Coprime r) :
      (∑ d ∈ (u * r).divisors, d) = s * (r + 1) := by
    rw [hc.sum_divisors_mul, primeSum hr]
  have reduced {r : ℕ} (hr : r.Prime) (hc : u.Coprime r) (hd : (u * r).Deficient) :
      s * (r + 1) < 2 * (u * r) := by
    rw [← factor hr hc, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Deficient at hd
    omega
  have hmul : (u * p).Coprime q := huq.mul_left (hp.coprime_iff_not_dvd.mpr
    fun hd => hp.ne_one (((Nat.dvd_prime hq).mp hd).resolve_right hpq.ne))
  rw [hmul.sum_divisors_mul, factor hp hup, primeSum hq] at he
  obtain ⟨hδ, hx, hy, hxy⟩ :=
    twoTail_factorization (reduced hp hup hdefp) (reduced hq huq hdefq) he
  change 0 < x at hx
  change 0 < y at hy
  change x * y = K at hxy
  have hxs : x + s = δ * p := Nat.sub_add_cancel (Nat.lt_of_sub_pos hx).le
  have hys : y + s = δ * q := Nat.sub_add_cancel (Nat.lt_of_sub_pos hy).le
  refine ⟨hδ, hx, hxy ▸ Nat.mul_pos hx hy, ⟨y, hxy.symm⟩, ?_, ?_, ?_⟩
  · rw [← hxy]
    exact Nat.mul_le_mul_left x (Nat.sub_le_sub_right (Nat.mul_le_mul_left δ hpq.le) s)
  · rw [hxs, Nat.mul_comm δ p, Nat.mul_div_cancel _ hδ]
  · rw [← hxy, Nat.mul_comm x y, Nat.mul_div_cancel _ hx, hys, Nat.mul_comm δ q,
      Nat.mul_div_cancel _ hδ]

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem twoTail_sigma {u p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hup : u.Coprime p) (huq : u.Coprime q) :
    ∑ d ∈ (u * p * q).divisors, d = (∑ d ∈ u.divisors, d) * (p + 1) * (q + 1) := by
  have primeSum {r : ℕ} (hr : r.Prime) : ∑ d ∈ r.divisors, d = r + 1 := by
    simpa [Finset.sum_range_succ, Nat.add_comm] using
      (Nat.sum_divisors_prime_pow (k := 1) (f := id) hr)
  have hmul : (u * p).Coprime q := huq.mul_left (hp.coprime_iff_not_dvd.mpr
    fun hd => hp.ne_one (((Nat.dvd_prime hq).mp hd).resolve_right hpq.ne))
  rw [hmul.sum_divisors_mul, hup.sum_divisors_mul, primeSum hp, primeSum hq]

theorem twoTail_excess_affine {u s p q E : ℕ} (hs : s ≤ 2 * u)
    (hp : s ≤ (2 * u - s) * p)
    (he : s * (p + 1) * (q + 1) = 2 * (u * p * q) + E) :
    (2 * u - s) * p - s ∣ s * (p + 1) - E := by
  have hd := Nat.sub_add_cancel hs
  have hx := Nat.sub_add_cancel hp
  let D := 2 * u - s
  let x := D * p - s
  change D + s = 2 * u at hd
  change x + s = D * p at hx
  have h : x * q + E = s * (p + 1) := by
    zify at hd hx he ⊢
    linear_combination -he + (p * q : ℤ) * hd + (q : ℤ) * hx
  refine ⟨q, ?_⟩
  change s * (p + 1) - E = x * q
  omega

theorem twoTail_excess_congruences {u s p q E : ℕ} (hs : s ≤ 2 * u)
    (hu : Odd u) (hp : Odd p) (hq : Odd q)
    (he : s * (p + 1) * (q + 1) = 2 * (u * p * q) + E) :
    E % Nat.gcd (2 * u - s) s = 0 ∧ E % 4 = 2 := by
  let M := Nat.gcd (2 * u - s) s
  have hd : M ∣ 2 * u - s := Nat.gcd_dvd_left _ _
  have hσ : M ∣ s := Nat.gcd_dvd_right _ _
  have h2u : M ∣ 2 * u := Nat.sub_add_cancel hs ▸ Nat.dvd_add hd hσ
  have h2n : M ∣ 2 * (u * p * q) := by
    simpa only [Nat.mul_assoc] using
      (h2u.trans (dvd_mul_right _ p)).trans (dvd_mul_right _ q)
  have hσn : M ∣ s * (p + 1) * (q + 1) :=
    (hσ.trans (dvd_mul_right _ (p + 1))).trans (dvd_mul_right _ (q + 1))
  have hE : M ∣ E := by
    have hsub := Nat.dvd_sub hσn h2n
    rwa [he, Nat.add_sub_cancel_left] at hsub
  refine ⟨Nat.mod_eq_zero_of_dvd hE, ?_⟩
  have h4 : 4 ∣ s * (p + 1) * (q + 1) := by
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨s * (a + 1) * (b + 1), ?_⟩
    rw [ha, hb]
    ring
  obtain ⟨j, hj⟩ := h4
  obtain ⟨k, hk⟩ := (hu.mul hp).mul hq
  omega

theorem twoTail_head_le_of_certificate {B u p q E H : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hgap : p + 2 ≤ q)
    (hup : u.Coprime p) (huq : u.Coprime q)
    (hdp : (u * p).Deficient) (hdq : (u * q).Deficient)
    (he : ∑ d ∈ (u * p * q).divisors, d = 2 * (u * p * q) + E)
    (hepos : 0 < E) (hsize : u * p * q < B)
    (hcert : let s := ∑ d ∈ u.divisors, d
      let D := 2 * u - s
      let x := D * (H + 1) - s
      B ≤ u * (H + 1) * (H + 1 + 2) ∨ 2 * u * s ≤ x * x) :
    p ≤ H := by
  by_contra! h
  have hp' : H + 1 ≤ p := h
  rcases hcert with hs | hf
  · exact hsize.not_ge (hs.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp')
      ((Nat.add_le_add_right hp' 2).trans hgap)))
  · let s := ∑ d ∈ u.divisors, d
    let D := 2 * u - s
    obtain ⟨hD, _, hK, _, hsq, _, _⟩ := twoTail_dvd_of_excess hp hq hpq hup huq hdp hdq he
    have hx : D * (H + 1) - s ≤ D * p - s :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_left D hp') s
    have hle := hf.trans ((Nat.mul_le_mul hx hx).trans hsq)
    have hDE : 0 < D * E := Nat.mul_pos hD hepos
    change 0 < 2 * u * s - D * E at hK
    change 2 * u * s ≤ 2 * u * s - D * E at hle
    omega

theorem twoTail_larger_le_of_certificate {B u s p q E L Q : ℕ}
    (hlo : L ≤ p) (hpq : p < q) (hs : s ≤ 2 * u)
    (hL : s < (2 * u - s) * L) (hE : 0 < E) (hsize : u * p * q < B)
    (he : s * (p + 1) * (q + 1) = 2 * (u * p * q) + E)
    (hcert : B ≤ u * L * (Q + 1) ∨
      s * (L + 1) ≤ ((2 * u - s) * L - s) * (Q + 1)) :
    q ≤ Q := by
  by_contra! h
  have hq : Q + 1 ≤ q := h
  rcases hcert with hsiz | hr
  · exact hsize.not_ge (hsiz.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hlo) hq))
  · let D := 2 * u - s
    let x := D * L - s
    let y := D * q - s
    have hy0 : s ≤ D * q :=
      (Nat.le_of_lt hL).trans (Nat.mul_le_mul_left D (hlo.trans hpq.le))
    have hD : D + s = 2 * u := Nat.sub_add_cancel hs
    have hx : x + s = D * L := Nat.sub_add_cancel hL.le
    have hy : y + s = D * q := Nat.sub_add_cancel hy0
    have hcross := hr.trans (Nat.mul_le_mul_left x hq)
    change s * (L + 1) ≤ x * q at hcross
    have hleft : s * (q + 1) ≤ y * L := by
      zify at hcross hx hy ⊢
      linear_combination hcross + (q : ℤ) * hx - (L : ℤ) * hy
    have hright : y * p + E = s * (q + 1) := by
      zify at he hD hy ⊢
      linear_combination -he + (p * q : ℤ) * hD + (p : ℤ) * hy
    have hmono := Nat.mul_le_mul_left y hlo
    omega

theorem twoTail_not_weird_of_filtered_band {u p q C : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hup : u.Coprime p) (huq : u.Coprime q)
    (huo : Odd u) (hpo : Odd p) (hqo : Odd q)
    (hdefp : (u * p).Deficient) (hC : C ≤ u * p * q)
    (hcover : Covered (u * p * q).properDivisors C
      ((∑ d ∈ (u * p * q).properDivisors, d) - C))
    (hlow : let s := ∑ d ∈ u.divisors, d
      let D := 2 * u - s
      ∀ E, 0 < E → E < C → E % (Nat.gcd D s) = 0 → E % 4 = 2 →
        HasSubsetSum u.properDivisors E ∨ (s * (p + 1) - E) % (D * p - s) ≠ 0) :
    ¬ (u * p * q).Weird := by
  intro hw
  apply hw.2
  let n := u * p * q
  let T := ∑ d ∈ n.properDivisors, d
  let E := T - n
  let s := ∑ d ∈ u.divisors, d
  let D := 2 * u - s
  change C ≤ n at hC
  change Covered n.properDivisors C (T - C) at hcover
  have ha : n < T := hw.1
  have hE : 0 < E := Nat.sub_pos_of_lt ha
  have he : s * (p + 1) * (q + 1) = 2 * n + E := by
    rw [← twoTail_sigma hp hq hpq hup huq, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change T + n = 2 * n + E
    dsimp [E]
    omega
  have hdef : s * (p + 1) < 2 * (u * p) := by
    have hsum := hup.sum_divisors_mul
    have hpp : ∑ d ∈ p.divisors, d = p + 1 := by
      simpa [Finset.sum_range_succ, Nat.add_comm] using
        (Nat.sum_divisors_prime_pow (k := 1) (f := id) hp)
    change (∑ d ∈ (u * p).divisors, d) = s * (∑ d ∈ p.divisors, d) at hsum
    rw [hpp, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsum
    change (∑ d ∈ (u * p).properDivisors, d) < u * p at hdefp
    omega
  have hs : s ≤ 2 * u := by
    by_contra! h
    have hh := Nat.mul_le_mul_right p h.le
    rw [Nat.mul_add] at hdef
    nlinarith
  have hpD : s ≤ D * p := by
    have hh := congrArg (· * p) (Nat.sub_add_cancel hs)
    change (D + s) * p = (2 * u) * p at hh
    rw [Nat.add_mul] at hh
    rw [Nat.mul_add, Nat.mul_one] at hdef
    nlinarith
  have hsubset : HasSubsetSum n.properDivisors E := by
    by_cases hEC : E < C
    · obtain ⟨hmod, h4⟩ := twoTail_excess_congruences hs huo hpo hqo he
      rcases hlow E hE hEC hmod h4 with ⟨t, ht, hsum⟩ | hrem
      · exact ⟨t, ht.trans (properDivisors_subset_of_dvd hw.1.pos
          ⟨p * q, by simp [n, Nat.mul_assoc]⟩), hsum⟩
      · exact (hrem (Nat.mod_eq_zero_of_dvd (twoTail_excess_affine hs hpD he))).elim
    · exact hcover E (by omega) (by dsimp [E]; omega)
  obtain ⟨t, ht, hsum⟩ := hsubset
  refine ⟨hw.1.pos, n.properDivisors \ t, sdiff_subset, ?_⟩
  have hdiff := sum_sdiff (f := fun v : ℕ => v) ht
  change (∑ d ∈ n.properDivisors \ t, d) + (∑ d ∈ t, d) = T at hdiff
  dsimp [E] at hsum
  omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def twoTailHoles (C M bits : ℕ) : List ℕ :=
  (List.range C).filter fun E => decide (E % M = 0 ∧ E % 4 = 2) && !bits.testBit E

def twoTailRemaindersOk (s D L H C bits : ℕ) : Bool :=
  (twoTailHoles C (Nat.gcd D s) bits).all fun E =>
    (List.range ((H - L) / 2 + 1)).all fun i =>
      let p := L + 2 * i
      decide ((s * (p + 1) - E) % (D * p - s) ≠ 0)

private theorem liftPairOk_of_endpoints {fs : Coordinates} {L H Q C G p q : ℕ}
    (hC : 0 < C) (hs : number fs ≤ divisorSum fs)
    (hpLo : L ≤ p) (hpHi : p ≤ H) (hqHi : q ≤ Q) (hpq : p < q) (hp : 0 < p)
    (hhead : H * G + 2 * C ≤ divisorSum fs - number fs + 1)
    (hsize : number fs + 2 * C ≤ (L + 1) * (divisorSum fs - number fs) + 1)
    (htail : Q * G + 2 * C ≤ L * (divisorSum fs - number fs) + divisorSum fs + 1) :
    knownTailLiftOk C G fs [(p, 1), (q, 1)] = true := by
  let u := number fs
  let s := divisorSum fs
  let T := s - u
  have hsum : T + u = s := Nat.sub_add_cancel hs
  have hmul := congrArg (· * p) hsum
  rw [Nat.add_mul] at hmul
  have hT : s * (1 + p) - u * p = p * T + s := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm p T]
    omega
  have hhead' : p * G + 2 * C ≤ T + 1 :=
    (Nat.add_le_add_right (Nat.mul_le_mul_right G hpHi) _).trans hhead
  have hsize' : u + 2 * C ≤ (p + 1) * T + 1 :=
    hsize.trans (Nat.add_le_add_right (Nat.mul_le_mul_right T (Nat.succ_le_succ hpLo)) 1)
  change Q * G + 2 * C ≤ L * T + s + 1 at htail
  have htail' : q * G + 2 * C ≤ p * T + s + 1 :=
    (Nat.add_le_add_right (Nat.mul_le_mul_right G hqHi) _).trans
      (htail.trans (by
        have hm := Nat.mul_le_mul_right T hpLo
        omega))
  let loss := 2 * C - 1
  have hLoss : loss + 1 = 2 * C := by dsimp [loss]; omega
  have hsizeLoss : u + loss ≤ (p + 1) * T := by omega
  have hscaled := Nat.mul_le_mul_left p hsizeLoss
  rw [Nat.mul_add, Nat.mul_comm p u] at hscaled
  have hLossScaled := Nat.le_mul_of_pos_left loss hp
  have hqSize : u * p + 2 * C ≤ (q + 1) * (p * T + s) + 1 := by
    have hstep : p * ((p + 1) * T) ≤ (q + 1) * (p * T + s) := by
      calc
        p * ((p + 1) * T) = (p + 1) * (p * T) := by ac_rfl
        _ ≤ (q + 1) * (p * T + s) :=
          Nat.mul_le_mul (Nat.succ_le_succ hpq.le) (Nat.le_add_right _ _)
    omega
  simp only [knownTailLiftOk, Bool.and_eq_true, decide_eq_true_eq, and_true]
  refine ⟨⟨hhead', hsize'⟩, ?_⟩
  rw [number_append, divisorSum_append]
  rw [show number [(p, 1)] = p by simp [number],
    show divisorSum [(p, 1)] = 1 + p by simp [divisorSum, powerSum]]
  change (q * G + 2 * C ≤ s * (1 + p) - u * p + 1 ∧
    u * p + 2 * C ≤ (q + 1) * (s * (1 + p) - u * p) + 1)
  rw [hT]
  exact ⟨htail', hqSize⟩

theorem twoTailRemaindersOk_sound {s D L H C p : ℕ} {seed : List ℕ}
    (hL : Odd L) (hp : Odd p) (hpLo : L ≤ p) (hpHi : p ≤ H)
    (hok : twoTailRemaindersOk s D L H C (subsetBits seed) = true) :
    ∀ E < C, E % Nat.gcd D s = 0 → E % 4 = 2 →
      (subsetBits seed).testBit E = true ∨ (s * (p + 1) - E) % (D * p - s) ≠ 0 := by
  intro E hEC hmod h4
  by_cases hbit : (subsetBits seed).testBit E = true
  · exact Or.inl hbit
  right
  have hE : E ∈ twoTailHoles C (Nat.gcd D s) (subsetBits seed) := by
    simp [twoTailHoles, List.mem_filter, hEC, hmod, h4, hbit]
  let i := (p - L) / 2
  have hi : L + 2 * i = p := by
    obtain ⟨a, ha⟩ := hL
    obtain ⟨b, hb⟩ := hp
    dsimp [i]
    omega
  have himem : i ∈ List.range ((H - L) / 2 + 1) := by
    apply List.mem_range.mpr
    dsimp [i]
    omega
  unfold twoTailRemaindersOk at hok
  have check := List.all_eq_true.mp (List.all_eq_true.mp hok E hE) i himem
  exact of_decide_eq_true (by simpa only [hi] using check)

theorem twoTail_no_weird_of_prefix_band {b : Box} {L H Q G k p q : ℕ}
    (hcore : PrimeCoordinates b.minimum)
    (hfull : PrimeCoordinates (b.minimum ++ [(p, 1), (q, 1)]))
    (hup : (number b.minimum).Coprime p) (huq : (number b.minimum).Coprime q)
    (huo : Odd (number b.minimum)) (hL : Odd L)
    (hp : p.Prime) (hq : q.Prime) (hpo : Odd p) (hqo : Odd q)
    (hpLo : L ≤ p) (hpHi : p ≤ H) (hqHi : q ≤ Q) (hpq : p < q)
    (hdefp : (number b.minimum * p).Deficient) :
    let pre := b.minimum.take k
    let data := buildCentralCover pre
    let C := data.low
    let u := number b.minimum
    let s := divisorSum b.minimum
    let T := s - u
    0 < C → 0 < G → C ≤ u → 2 * C ≤ divisorSum pre - number pre →
    H * G + 2 * C ≤ T + 1 → u + 2 * C ≤ (L + 1) * T + 1 →
    Q * G + 2 * C ≤ L * T + s + 1 →
    data.ok (number pre) (divisorSum pre - number pre) = true →
    lowDensityOk data.seed C G = true → knownTailLiftOk C G pre (b.minimum.drop k) = true →
    twoTailRemaindersOk s (2 * u - s) L H C (subsetBits data.seed) = true →
    ¬ (u * p * q).Weird := by
  intro pre data C u s T hC hG hCu hCT hhead hsize htail hdata hdense hknown hrem
  have hsum := properSum_of_validCoordinates hcore
  have hs : u ≤ s := by
    have hs' := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u)
    rw [← divisorSum_eq hcore] at hs'
    change s = _ at hs'
    omega
  obtain ⟨hcover, hnd, hseed⟩ :=
    prefixCoverFromData hcore hdata hCT hC hG hdense hknown
  have hCT' : 2 * C ≤ ∑ d ∈ u.properDivisors, d := by
    have hp := primeCoordinates_left ((List.take_append_drop k b.minimum).symm ▸ hcore :
      PrimeCoordinates (b.minimum.take k ++ b.minimum.drop k))
    have hdvd : number pre ∣ u := by
      dsimp only [u, pre]
      conv_rhs => rw [← List.take_append_drop k b.minimum, number_append]
      exact dvd_mul_right _ _
    have hsub := properDivisors_subset_of_dvd (number_pos hcore.1) hdvd
    have hsmall := properSum_of_validCoordinates hp
    exact (hsmall.symm ▸ hCT).trans (sum_le_sum_of_subset hsub)
  have hd := (lowDensityOk_sound hnd hdense).mono hseed
  have hpqLift := liftPairOk_of_endpoints hC hs hpLo hpHi hqHi hpq hp.pos hhead hsize htail
  have hfullCover := knownTailLiftOk_sound hfull hC hG hCT' hd
    (hsum.symm ▸ hcover) hpqLift
  have hnum : number (b.minimum ++ [(p, 1), (q, 1)]) = u * p * q := by
    rw [number_append]
    simp only [number_cons, pow_one, show number [] = 1 from rfl, Nat.mul_one,
      Nat.mul_assoc, u]
  rw [hnum] at hfullCover
  apply twoTail_not_weird_of_filtered_band hp hq hpq hup huq huo hpo hqo hdefp
    (hCu.trans ((Nat.le_mul_of_pos_right _ hp.pos).trans (Nat.le_mul_of_pos_right _ hq.pos)))
    hfullCover
  dsimp only
  rw [← divisorSum_eq hcore]
  intro E hE hEC hM h4
  rcases twoTailRemaindersOk_sound hL hpo hpLo hpHi hrem E hEC hM h4 with hbit | hn
  · obtain ⟨t, ht, hsum⟩ := testBit_subsetBits hnd hbit
    exact Or.inl ⟨t, ht.trans hseed, hsum⟩
  · exact Or.inr hn

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def twoTailStart (b : Box) : ℕ :=
  firstAllowedOdd (max b.next (nextThreshold b)) 32

private theorem twoTailStart_odd {b : Box} (hodd : Odd b.next) : Odd (twoTailStart b) := by
  unfold twoTailStart
  apply firstAllowedOdd_odd _ 32
  rcases le_total b.next (nextThreshold b) with h | h
  · simpa only [max_eq_right h] using nextThreshold_odd b
  · simpa only [max_eq_left h] using hodd

private theorem closeBelow_twoTailStart {B : ℕ} {b : Box}
    (hr : b.remaining = 2) (hodd : Odd b.next) (hdef : divisorSum b.minimum < 2 * number b.minimum)
    (h : ({b with next := twoTailStart b} : Box).ClosedBelow B) : b.ClosedBelow B := by
  rcases b with ⟨ss, start, r⟩
  change r = 2 at hr
  subst r
  apply closeBelow_jump_next h
  intro p hstart hlt hp hpo
  let b : Box := ⟨ss, start, 2⟩
  have hthreshold : p < nextThreshold b := by
    by_contra! hn
    have hbase : Odd (max b.next (nextThreshold b)) := by
      rcases le_total b.next (nextThreshold b) with hh | hh
      · simpa only [max_eq_right hh] using nextThreshold_odd b
      · simpa only [max_eq_left hh] using hodd
    exact hlt.not_ge (firstAllowedOdd_le_prime hbase hpo hp (max_le hstart hn) 32)
  apply closedBelow_of_closed
  apply close_nondeficient_squarefree_prefix (by decide)
  have hbound := threshold_odd_product_le hpo hthreshold hdef
  have heq := congrArg (· * p) (Nat.sub_add_cancel hdef.le)
  let m := number (ss.map Slot.minimum)
  let s := divisorSum (ss.map Slot.minimum)
  change (2 * m - s) * p ≤ s at hbound
  change ((2 * m - s) + s) * p = (2 * m) * p at heq
  change 2 * m * p ≤ s * (1 + p)
  rw [Nat.add_mul] at heq
  rw [Nat.mul_add, Nat.mul_one]
  omega

private theorem bandCoordinates_eq_of_fixed {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hf : ∀ s ∈ ss, s.fixed = true) :
    xs = ss.map Slot.minimum := by
  induction h with
  | nil => rfl
  | @cons s x ss xs hx _ ih =>
    have hx' : x = s.minimum := Prod.ext hx.2.1.symm (hx.2.2.2 (hf s (by simp))).symm
    rw [List.map_cons, hx', ih (fun t ht => hf t (List.mem_cons_of_mem _ ht))]

private theorem twoTail_exponents_eq_one {B u L p q a e low : ℕ}
    (hL : L ≤ p) (hpq : p + 2 ≤ q) (hp : 0 < p) (hq : 0 < q)
    (ha : 0 < a) (he : 0 < e) (hmin : low ≤ p * q)
    (hbound : B ≤ u * low * L) (hsize : u * p ^ a * q ^ e < B) :
    a = 1 ∧ e = 1 := by
  have hlo : B ≤ u * p * q * L := by
    simpa only [Nat.mul_assoc] using
      hbound.trans (Nat.mul_le_mul_right L (Nat.mul_le_mul_left u hmin))
  have hpp : p ≤ p ^ a := by simpa using Nat.pow_le_pow_right hp ha
  have hqq : q ≤ q ^ e := by simpa using Nat.pow_le_pow_right hq he
  constructor
  · by_contra! h
    have hp2 : p * p ≤ p ^ a := by
      simpa only [pow_two] using Nat.pow_le_pow_right hp (show 2 ≤ a by omega)
    have hh : u * p * q * L ≤ u * p ^ a * q ^ e := by
      calc
        u * p * q * L = u * (p * L) * q := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _
          ((Nat.mul_le_mul_left _ hL).trans hp2)) hqq
    exact hsize.not_ge (hlo.trans hh)
  · by_contra! h
    have hq2 : q * q ≤ q ^ e := by
      simpa only [pow_two] using Nat.pow_le_pow_right hq (show 2 ≤ e by omega)
    have hh : u * p * q * L ≤ u * p ^ a * q ^ e := by
      rw [Nat.mul_assoc (u * p) q L]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hpp)
        ((Nat.mul_le_mul_left _ (hL.trans (by omega : p ≤ q))).trans hq2)
    exact hsize.not_ge (hlo.trans hh)

private def twoTailCoreOk (B : ℕ) (b : Box) (H Q G k : ℕ) : Bool :=
  let u := number b.minimum
  let s := divisorSum b.minimum
  let T := s - u
  let D := 2 * u - s
  let L := b.next
  let least := u * (tailPrimeFloor L b.remaining).prod
  let x := D * (H + 1) - s
  if B ≤ least then true else
    decide (Odd u ∧ s < D * L ∧ B ≤ least * L ∧
      (B ≤ u * (H + 1) * (H + 1 + 2) ∨ 2 * u * s ≤ x * x)) &&
    b.slots.all Slot.fixed &&
    if H < L then true else
      let pre := b.minimum.take k
      let data := buildCentralCover pre
      let C := data.low
      decide (0 < C ∧ 0 < G ∧ C ≤ u ∧ 2 * C ≤ divisorSum pre - number pre ∧
        H * G + 2 * C ≤ T + 1 ∧ u + 2 * C ≤ (L + 1) * T + 1 ∧
        Q * G + 2 * C ≤ L * T + s + 1 ∧
        (B ≤ u * L * (Q + 1) ∨ s * (L + 1) ≤ (D * L - s) * (Q + 1))) &&
      data.ok (number pre) (divisorSum pre - number pre) &&
      lowDensityOk data.seed C G &&
      knownTailLiftOk C G pre (b.minimum.drop k) &&
      twoTailRemaindersOk s D L H C (subsetBits data.seed)

private theorem twoTailCoreOk_closes {B : ℕ} {b : Box} {H Q G k : ℕ}
    (hr : b.remaining = 2) (hodd : Odd b.next) (hdef : divisorSum b.minimum < 2 * number b.minimum)
    (hok : twoTailCoreOk B b H Q G k = true) : b.ClosedBelow B := by
  dsimp only [twoTailCoreOk] at hok
  split at hok
  · exact closeBelow_of_ranked_minimum_ge hodd ‹_›
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨huo, hL, hforce, hheadCut⟩, hf⟩, hband⟩ := hok
  intro xs ys ⟨hfit, ht, hlen⟩ hv hsize hw hprim
  have hxs : xs = b.minimum := bandCoordinates_eq_of_fixed hfit hf
  subst xs
  have hyLen := hlen.trans hr
  obtain ⟨p, a, q, e, rfl⟩ : ∃ p a q e, ys = [(p, a), (q, e)] := by
    cases ys with
    | nil => simp at hyLen
    | cons first ys =>
      obtain ⟨p, a⟩ := first
      cases ys with
      | nil => simp at hyLen
      | cons second rest =>
        obtain ⟨q, e⟩ := second
        have he : rest = [] := List.length_eq_zero_iff.mp (by simpa using hyLen)
        exact ⟨p, a, q, e, by rw [he]⟩
  obtain ⟨hpLo, hp3, hp, hpo, ha, hpq, hq3, hq, hqo, he, _⟩ := ht
  have hnum : number (b.minimum ++ [(p, a), (q, e)]) =
      number b.minimum * p ^ a * q ^ e := by
    rw [number_append]
    simp only [number_cons, show number [] = 1 from rfl, Nat.mul_one, Nat.mul_assoc]
  rw [hnum] at hsize hw hprim
  have hfloor : (tailPrimeFloor b.next b.remaining).prod ≤ p * q := by
    rw [hr]
    have ht' : TailFits b.next [(p, 1), (q, 1)] :=
      ⟨hpLo, hp3, hp, hpo, by decide, hpq, hq3, hq, hqo, by decide, trivial⟩
    have h := tailPrimeFloor_product_le hodd ht' (r := 2) (Nat.le_refl 2)
    simpa only [number_cons, pow_one, show number [] = 1 from rfl, Nat.mul_one] using h
  obtain ⟨rfl, rfl⟩ := twoTail_exponents_eq_one hpLo hpq hp.pos hq.pos ha he hfloor hforce hsize
  simp only [pow_one] at hsize hw hprim
  have hpq' : p < q := by omega
  have hvCore := primeCoordinates_left hv
  let u := number b.minimum
  let s := divisorSum b.minimum
  have hs : s = ∑ d ∈ u.divisors, d := divisorSum_eq hvCore
  have hu : 0 < u := number_pos hvCore.1
  have hxsCoprime {r : ℕ} (hr : r.Prime) (hmem : (r, 1) ∈ ([(p, 1), (q, 1)] : Coordinates)) :
      u.Coprime r := by
    apply Nat.Coprime.symm
    exact coprime_coordinateProduct hr hvCore.1 fun x hx =>
      ((List.pairwise_append.mp hv.2).2.2 x hx (r, 1) hmem).ne.symm
  have hup := hxsCoprime hp (by simp)
  have huq := hxsCoprime hq (by simp)
  have hdefp : (u * p).Deficient := by
    apply hprim
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right
      (Nat.mul_pos hu hp.pos) hq.one_lt⟩
  have hdefq : (u * q).Deficient := by
    apply hprim
    rw [Nat.mul_right_comm u p q]
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right
      (Nat.mul_pos hu hq.pos) hp.one_lt⟩
  let n := u * p * q
  let T := ∑ d ∈ n.properDivisors, d
  let E := T - n
  have ha : n < T := hw.1
  have hpos : 0 < E := Nat.sub_pos_of_lt ha
  have hexcess : ∑ d ∈ n.divisors, d = 2 * n + E := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change T + n = 2 * n + E
    dsimp [E]
    omega
  have hpHi : p ≤ H := twoTail_head_le_of_certificate hp hq hpq' hpq hup huq hdefp hdefq
    hexcess hpos hsize (by
      dsimp only
      rw [← hs]
      exact hheadCut)
  split at hband
  · omega
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hband
  obtain ⟨⟨⟨⟨⟨hC, hG, hCu, hCT, hhead, hsizeLift, htail, htailCut⟩,
    hdata⟩, hdens⟩, hknown⟩, hrem⟩ := hband
  have hexcess' : s * (p + 1) * (q + 1) = 2 * n + E := by
    rw [hs, ← twoTail_sigma hp hq hpq' hup huq]
    exact hexcess
  have hqHi := twoTail_larger_le_of_certificate hpLo hpq' hdef.le hL hpos hsize hexcess' htailCut
  exact twoTail_no_weird_of_prefix_band hvCore hv hup huq huo hodd hp hq hpo hqo
    hpLo hpHi hqHi hpq' hdefp
    hC hG hCu hCT hhead hsizeLift htail hdata hdens hknown hrem hw

def twoTailBandOk (B : ℕ) (b : Box) (H Q G k : ℕ) : Bool :=
  decide (b.remaining = 2 ∧ divisorSum b.minimum < 2 * number b.minimum) &&
  twoTailCoreOk B (freezeSizeSlots B {b with next := twoTailStart b}) H Q G k

theorem twoTailBandOk_closes {B : ℕ} {b : Box} {H Q G k : ℕ}
    (hnext : 1 < b.next) (hodd : Odd b.next) (hok : twoTailBandOk B b H Q G k = true) :
    b.ClosedBelow B := by
  simp only [twoTailBandOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hr, hdef⟩, hcheck⟩ := hok
  apply closeBelow_twoTailStart hr hodd hdef
  have h2 : 1 < twoTailStart b :=
    hnext.trans_le ((le_max_left _ _).trans (firstAllowedOdd_ge _ _))
  have ho := twoTailStart_odd hodd
  apply freezeSizeSlots_closes h2 ho
  apply twoTailCoreOk_closes (b := freezeSizeSlots B {b with next := twoTailStart b}) hr ho _ hcheck
  have hm : (freezeSizeSlots B {b with next := twoTailStart b}).minimum = b.minimum := by
    simp only [freezeSizeSlots, Box.minimum, List.map_map]
    rfl
  simpa only [hm] using hdef

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readTwoTailPruning (B : ℕ) (b : Box) (data : List ℕ) :
    Option (Bool × List ℕ) :=
  match data with
  | 130 :: 0 :: rest => do
    let (H, rest) ← readVarNat 64 rest
    let (Q, rest) ← readVarNat 64 rest
    let (G, rest) ← readVarNat 64 rest
    let (k, rest) ← readVarNat 64 rest
    if 1 < b.next ∧ Odd b.next ∧ twoTailBandOk B b H Q G k = true then
      some (true, rest)
    else none
  | _ => (jointExponentPruning B).verify b data

def twoTailPruning (B : ℕ) : BoundedBranchPruning B where
  verify := readTwoTailPruning B
  sound := by
    intro b data tail h
    unfold readTwoTailPruning at h
    split at h
    · obtain ⟨⟨H, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨Q, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨G, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨k, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · rename_i hok
        exact twoTailBandOk_closes hok.1 hok.2.1 hok.2.2
      · contradiction
    · exact (jointExponentPruning B).sound h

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
private def cofactorEffectiveLow (bits total : ℕ) : ℕ :=
  let mask := 2 ^ (total / 2 + 1) - 1
  let missing := mask ^^^ (mask &&& bits)
  if missing = 0 then 0 else highestPresent 13 missing 0 + 1

def buildCofactorCover8192 (fs : Coordinates) : CentralCoverData :=
  let n := number fs
  let total := divisorSum fs - n
  let ds := (sortedDivisors fs).takeWhile (· < n)
  let seed := smallPrefix 8192 ds
  let low := cofactorEffectiveLow (subsetBits seed) seed.sum
  let high := seed.sum - low
  let growth := CentralCoverData.growUntil low (total / 2) high (ds.drop seed.length)
  ⟨seed, growth, low, high⟩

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

theorem cofactor_ge_of_excess_residue {A S E L r t : ℕ}
    (hS : 0 < S) (hL : L ≤ t)
    (hr : S ∣ A * r + E) (ht : S ∣ A * t + E) :
    let M := S / Nat.gcd S A
    L + ((r % M + M - L % M) % M) ≤ t := by
  let M := S / Nat.gcd S A
  change L + ((r % M + M - L % M) % M) ≤ t
  have h0 : 0 < M := Nat.div_pos (Nat.le_of_dvd hS (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ hS)
  have he : A * t ≡ A * r [MOD S] :=
    Nat.ModEq.add_right_cancel' E
      ((Nat.modEq_zero_iff_dvd.mpr ht).trans (Nat.modEq_zero_iff_dvd.mpr hr).symm)
  have hmod : t ≡ r [MOD M] := he.cancel_left_div_gcd hS
  have hLmod : L % M < M := Nat.mod_lt _ h0
  have hsum : L % M ≤ r % M + M := by omega
  have hLadd : t ≡ r % M + M [MOD M] := by
    calc
      t ≡ r [MOD M] := hmod
      _ ≡ r % M + 0 [MOD M] := by simpa using (Nat.mod_modEq r M).symm
      _ ≡ r % M + M [MOD M] := Nat.ModEq.rfl.add (Nat.modulus_modEq_zero.symm)
  have hsub : t - L ≡ r % M + M - L % M [MOD M] :=
    hLadd.sub hL hsum (Nat.mod_modEq L M).symm
  have hle := (show (r % M + M - L % M) % M = (t - L) % M from hsub.symm).trans_le
    (Nat.mod_le _ _)
  omega

theorem cofactor_residue_excludes {A S E L H r t : ℕ} (hS : 0 < S)
    (hL : L ≤ t) (hH : t ≤ H) (hr : S ∣ A * r + E)
    (hcut : let M := S / Nat.gcd S A
      H < L + ((r % M + M - L % M) % M)) :
    ¬ S ∣ A * t + E := by
  intro ht
  exact hcut.not_ge ((cofactor_ge_of_excess_residue hS hL hr ht).trans hH)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private theorem residue_number_of_fits_mul {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) :
    ∃ k : ℕ, 0 < k ∧ number xs = number (ss.map Slot.minimum) * k ∧
      ∀ q, q.Prime → q ∣ k → ∃ s ∈ ss, s.fixed = false ∧ s.prime = q := by
  induction h with
  | nil =>
    refine ⟨1, Nat.one_pos, by simp [number], ?_⟩
    exact fun q hq hd => (hq.ne_one (Nat.dvd_one.mp hd)).elim
  | @cons s x ss xs hx htail ih =>
    obtain ⟨hq, he, hle, hfix⟩ := hx
    obtain ⟨k, hk, hnumber, hprimes⟩ := ih
    let extra := x.2 - s.exponent
    refine ⟨s.prime ^ extra * k, Nat.mul_pos (pow_pos (he ▸ hq.pos) _) hk, ?_, ?_⟩
    · simp only [number_cons, List.map_cons, Slot.minimum, hnumber]
      rw [← he, ← Nat.add_sub_of_le hle, pow_add]
      dsimp [extra]
      ac_rfl
    · intro p hp hd
      rcases hp.dvd_mul.mp hd with h | h
      · have hf : s.fixed = false := by
          cases hf : s.fixed
          · rfl
          · have hzero : extra = 0 := by dsimp [extra]; rw [hfix hf]; simp
            rw [hzero, pow_zero] at h
            exact (hp.ne_one (Nat.dvd_one.mp h)).elim
        have hs : s.prime.Prime := he ▸ hq
        rcases (Nat.dvd_prime hs).mp (hp.dvd_of_dvd_pow h) with h | hp'
        · exact (hp.ne_one h).elim
        · exact ⟨s, by simp, hf, hp'.symm⟩
      · obtain ⟨t, ht, hfix', heq⟩ := hprimes p hp h
        exact ⟨t, List.mem_cons_of_mem _ ht, hfix', heq⟩

private theorem properSum_ratio_of_dvd {m u T : ℕ}
    (hm : 0 < m) (hu : 0 < u) (hdiv : m ∣ u)
    (hT : T = ∑ d ∈ m.properDivisors, d) (hratio : m ≤ 2 * T) :
    u ≤ 2 * ∑ d ∈ u.properDivisors, d := by
  have h := Nat.abundancyIndex_le_of_dvd hu.ne' hdiv
  rw [Nat.abundancyIndex, Nat.abundancyIndex, Nat.sum_divisors_eq_sum_properDivisors_add_self,
    Nat.sum_divisors_eq_sum_properDivisors_add_self, ← hT, Nat.cast_add, Nat.cast_add,
    div_le_div_iff₀ (by exact_mod_cast hm) (by exact_mod_cast hu)] at h
  have hr : (m : ℚ) ≤ 2 * T := by exact_mod_cast hratio
  have hs : (0 : ℚ) < m := by exact_mod_cast hm
  have hineq : (u : ℚ) ≤ 2 * ((∑ d ∈ u.properDivisors, d : ℕ) : ℚ) := by
    by_contra! hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show (0 : ℚ) ≤ u by positivity),
      mul_pos (sub_pos.mpr hh) hs]
  exact_mod_cast hineq

private theorem odd_number_of_factors {xs : Coordinates}
    (h : ∀ x ∈ xs, Odd x.1) : Odd (number xs) := by
  induction xs with
  | nil => simp [number]
  | cons x xs ih =>
    rw [number_cons]
    exact (h x (by simp)).pow.mul (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem odd_of_fits {ss : List Slot} {xs : Coordinates}
    (hfit : List.Forall₂ Slot.Fits ss xs) (h : ∀ s ∈ ss, Odd s.prime) :
    ∀ x ∈ xs, Odd x.1 := by
  induction hfit with
  | nil => simp
  | @cons s x ss xs hx _ ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx.2.1 ▸ h s (by simp)
    · exact ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) y hy

private theorem odd_of_residue_tail {p : ℕ} {ys : Coordinates} (ht : TailFits p ys) :
    ∀ y ∈ ys, Odd y.1 := by
  induction ys generalizing p with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨_, _, _, ho, _, ht⟩ := ht
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ho
    · exact ih ht y hy

private def cofactorHoles (S M C bits : ℕ) : List ℕ :=
  ((List.range (C / M + 1)).map (M * ·)).filter fun e =>
    decide (0 < e ∧ e < C ∧ (¬ 4 ∣ S ∨ e % 4 = 2)) && !bits.testBit e

private theorem mem_cofactorHoles {S M C bits e : ℕ} (he : 0 < e) (hC : e < C)
    (hM : M ∣ e) (h4 : ¬ 4 ∣ S ∨ e % 4 = 2) (hb : bits.testBit e = false) :
    e ∈ cofactorHoles S M C bits := by
  simp only [cofactorHoles, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', he, hC, h4, hb, and_true]
  refine List.mem_map.mpr ⟨e / M, List.mem_range.mpr (Nat.lt_succ_of_le
    (Nat.div_le_div_right hC.le)), ?_⟩
  exact Nat.mul_div_cancel' hM

private def cofactorResiduesOk (A S L H : ℕ) : List ℕ → List ℕ → Bool
  | [], [] => true
  | e :: holes, r :: residues =>
    let M := S / Nat.gcd S A
    decide (S ∣ A * r + e ∧ H < L + ((r % M + M - L % M) % M)) &&
      cofactorResiduesOk A S L H holes residues
  | _, _ => false

private theorem cofactorResiduesOk_excludes {A S L H t : ℕ} {holes residues : List ℕ}
    (hS : 0 < S) (hL : L ≤ t) (hH : t ≤ H)
    (hok : cofactorResiduesOk A S L H holes residues = true) :
    ∀ e ∈ holes, ¬ S ∣ A * t + e := by
  induction holes generalizing residues with
  | nil => simp
  | cons head holes ih =>
    cases residues with
    | nil => simp [cofactorResiduesOk] at hok
    | cons r residues =>
      simp only [cofactorResiduesOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact cofactor_residue_excludes hS hL hH hok.1.1 hok.1.2
      · exact ih hok.2 e he

private def cofactorFixedSigma (b : Box) : ℕ :=
  ((b.slots.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod

def cofactorPaletteOk (B : ℕ) (b : Box) (G k : ℕ) (ceilings residues : List ℕ) : Bool :=
  let pre := b.minimum.take k
  let data := buildCofactorCover8192 pre
  let m := number b.minimum
  let T := divisorSum b.minimum - m
  let S := cofactorFixedSigma b
  let floors := tailPrimeFloor b.next b.remaining
  data.ok (number pre) (divisorSum pre - number pre) &&
    lowDensityOk data.seed data.low G &&
    decide (2 ≤ b.next ∧ Odd b.next ∧ 0 < G ∧ 0 < data.low ∧ data.low ≤ m ∧ 0 < S ∧
      2 * data.low ≤ divisorSum pre - number pre ∧ 2 * data.low ≤ T ∧ m ≤ 2 * T) &&
    b.slots.all (fun s => decide (Odd s.prime) && (s.fixed || decide (0 < s.exponent ∧
      s.prime * G + 2 * data.low ≤ divisorSum (b.minimum.erase s.minimum) + 1))) &&
    knownTailLiftOk data.low G pre (b.minimum.drop k) &&
    freshSizeLiftOk B data.low G m T floors ceilings &&
    cofactorResiduesOk (2 * m) S floors.prod ((B - 1) / m)
      (cofactorHoles S (Nat.gcd S (2 * m)) data.low (subsetBits data.seed)) residues

private theorem odd_excess_mod_four {n E S : ℕ} (hn : Odd n)
    (hS : S ∣ 2 * n + E) : ¬ 4 ∣ S ∨ E % 4 = 2 := by
  by_cases hs : 4 ∣ S
  · right
    obtain ⟨u, hu⟩ := hn
    obtain ⟨v, hv⟩ := hs.trans hS
    omega
  · exact Or.inl hs

private theorem prefixCoverFromCofactorData8192 {b : Box} {G k : ℕ}
    (hv : PrimeCoordinates b.minimum) :
    let pre := b.minimum.take k
    let data := buildCofactorCover8192 pre
    data.ok (number pre) (divisorSum pre - number pre) = true →
    2 * data.low ≤ divisorSum pre - number pre →
    0 < data.low → 0 < G → lowDensityOk data.seed data.low G = true →
    knownTailLiftOk data.low G pre (b.minimum.drop k) = true →
    Covered (number b.minimum).properDivisors data.low
      (divisorSum b.minimum - number b.minimum - data.low) ∧
    data.seed.Nodup ∧ data.seed.toFinset ⊆ (number b.minimum).properDivisors := by
  intro pre data hdata hCT hC hG hlow htail
  let ys := b.minimum.drop k
  have heq : pre ++ ys = b.minimum := List.take_append_drop k _
  have hv' : PrimeCoordinates (pre ++ ys) := heq.symm ▸ hv
  have hpre := primeCoordinates_left hv'
  have hsum := properSum_of_validCoordinates hpre
  have hcovered := CentralCoverData.sound hsum hdata
  have ⟨hnd, hsub⟩ := CentralCoverData.seed_sound hdata
  have hdense := (lowDensityOk_sound hnd hlow).mono hsub
  have hc := knownTailLiftOk_sound hv' hC hG
    (hsum.symm ▸ hCT) hdense (hsum.symm ▸ hcovered) htail
  have hdvd : number pre ∣ number b.minimum := by
    rw [← heq, number_append]
    exact dvd_mul_right _ _
  rw [heq, properSum_of_validCoordinates hv] at hc
  exact ⟨hc, hnd, hsub.trans (properDivisors_subset_of_dvd (number_pos hv.1) hdvd)⟩

set_option maxHeartbeats 0 in
theorem cofactorPaletteOk_closes {B : ℕ} {b : Box} {G k : ℕ}
    {ceilings residues : List ℕ}
    (hok : cofactorPaletteOk B b G k ceilings residues = true) : b.ClosedBelow B := by
  intro xs ys hmatch hv hsize hw _
  let m := number b.minimum
  let u := number xs
  let n := number (xs ++ ys)
  let pre := b.minimum.take k
  let data := buildCofactorCover8192 pre
  let C := data.low
  let T := divisorSum b.minimum - m
  let S := cofactorFixedSigma b
  let floors := tailPrimeFloor b.next b.remaining
  simp only [cofactorPaletteOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.or_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨hdata, hlow⟩, hP, hodd, hG, hC, hCm, hS, hpreT, hCT, hratio⟩, hslots⟩,
    hknown⟩, hfresh⟩, hresidue⟩ := hok
  have hxs := primeCoordinates_left hv
  have hvmin := minimum_valid hmatch.1 hxs
  have hm : 0 < m := number_pos hvmin.1
  have hu : 0 < u := number_pos hxs.1
  have hn : 0 < n := hw.1.pos
  have hnodd : Odd n :=
    odd_number_of_factors fun x hx => (List.mem_append.mp hx).elim
      (odd_of_fits hmatch.1 (fun s hs => (hslots s hs).1) x)
      (odd_of_residue_tail hmatch.2.1 x)
  obtain ⟨hcover, hnd, hseed⟩ := prefixCoverFromCofactorData8192 hvmin hdata hpreT hC hG hlow hknown
  have hTm : (∑ d ∈ m.properDivisors, d) = T := properSum_of_validCoordinates hvmin
  have hdense : DenseLowSums m.properDivisors C G := (lowDensityOk_sound hnd hlow).mono hseed
  obtain ⟨extra, hExtra, hEq, hprimes⟩ := residue_number_of_fits_mul hmatch.1
  change u = m * extra at hEq
  have hmu : m ∣ u := ⟨extra, hEq⟩
  have hsub := properDivisors_subset_of_dvd hu hmu
  have hTu := properSum_of_validCoordinates hxs
  have hleT : T ≤ divisorSum xs - u := hTm ▸ hTu ▸ Finset.sum_le_sum_of_subset hsub
  have hratio' : u ≤ 2 * (divisorSum xs - u) :=
    hTu ▸ properSum_ratio_of_dvd hm hu hmu hTm.symm hratio
  have hcofactor (q : ℕ) (hp : q.Prime) (hd : q ∣ extra) :
      q ∣ m ∧ q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] m).divisors, d) + 1 := by
    obtain ⟨s, hs, hfix, hp'⟩ := hprimes q hp hd
    obtain ⟨he, hbudget⟩ := (hslots s hs).2.resolve_left (by simp [hfix])
    have hsm : (q, s.exponent) ∈ b.minimum := by
      exact List.mem_map.mpr ⟨s, hs, by simp [Slot.minimum, hp']⟩
    let rest := b.minimum.erase (q, s.exponent)
    obtain ⟨hrest, hq, hnot, hnumber⟩ := erase_coordinate hvmin hsm
    have hrest' : PrimeCoordinates rest := hrest
    have hnot' : ¬ q ∣ number rest := hnot
    change m = number rest * q ^ s.exponent at hnumber
    have hc : ordCompl[q] m = number rest := by
      rw [hnumber, Nat.mul_comm, Nat.ordCompl_pow_mul_of_not_dvd _ hq hnot']
    constructor
    · rw [hnumber]
      exact dvd_mul_of_dvd_right (dvd_pow_self q he.ne') _
    · rw [hc, ← divisorSum_eq hrest']
      simpa only [Slot.minimum, hp'] using hbudget
  have hcoverU : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C) := by
    rw [hEq]
    exact cover_mul_existing_prime_factors hm hExtra hG (hTm.symm ▸ hCT)
      (hTm.symm ▸ hcover) hdense hcofactor
  have htail : knownTailLiftOk C G xs ys = true :=
    freshSizeLiftOk_sound hP hmatch.2.1 (tailPrimeFloor_correct hodd hmatch.2.1 _)
      (by rw [tailPrimeFloor_length, hmatch.2.2]) hsize (Nat.le_of_dvd hu hmu) hleT
      (hCT.trans hleT) hratio' hfresh
  have hfull := knownTailLiftOk_sound hv hC hG (hTu.symm ▸ hCT.trans hleT)
    (hdense.mono hsub) hcoverU htail
  have heqN : n = m * (extra * number ys) := by
    change number (xs ++ ys) = _
    rw [number_append]
    change u * number ys = _
    rw [hEq, Nat.mul_assoc]
  have hdivN : m ∣ n := ⟨_, heqN⟩
  have hCN : C ≤ n := hCm.trans (Nat.le_of_dvd hn hdivN)
  have hsubN := properDivisors_subset_of_dvd hn hdivN
  let total := ∑ d ∈ n.properDivisors, d
  let E := total - n
  have ha : n < total := hw.1
  have hE : 0 < E := Nat.sub_pos_of_lt ha
  have hσ : divisorSum (xs ++ ys) = 2 * n + E := by
    rw [divisorSum_eq hv, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change total + n = _
    dsimp only [E]
    omega
  have hfixed : S ∣ 2 * n + E := by
    rw [← hσ, divisorSum_append]
    exact dvd_mul_of_dvd_left (fixedPowerSum_prod_dvd hmatch.1) _
  have hM : Nat.gcd S (2 * m) ∣ E := by
    have h1 := (Nat.gcd_dvd_left S (2 * m)).trans hfixed
    have h2 : Nat.gcd S (2 * m) ∣ 2 * n := by
      rw [heqN, ← Nat.mul_assoc]
      exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
    simpa using Nat.dvd_sub h1 h2
  have hAttained : HasSubsetSum n.properDivisors E := by
    by_cases hEC : E < C
    · by_cases hb : (subsetBits data.seed).testBit E = true
      · obtain ⟨ds, hds, hs⟩ := testBit_subsetBits hnd hb
        exact ⟨ds, hds.trans (hseed.trans hsubN), hs⟩
      · have hhole := mem_cofactorHoles hE hEC hM (odd_excess_mod_four hnodd hfixed)
          (Bool.eq_false_of_not_eq_true hb)
        let t := extra * number ys
        have hL : floors.prod ≤ t :=
          (tailPrimeFloor_product_le hodd hmatch.2.1 hmatch.2.2.ge).trans
            (Nat.le_mul_of_pos_left _ hExtra)
        have hH : t ≤ (B - 1) / m := by
          apply (Nat.le_div_iff_mul_le hm).mpr
          change n < B at hsize
          have hle : n ≤ B - 1 := by omega
          rwa [heqN, Nat.mul_comm] at hle
        have hselected : S ∣ 2 * m * t + E := by
          rw [Nat.mul_assoc, ← heqN]
          exact hfixed
        exact (cofactorResiduesOk_excludes hS hL hH hresidue E hhole hselected).elim
    · change Covered n.properDivisors C (total - C) at hfull
      exact hfull E (by omega) (by dsimp only [E]; omega)
  obtain ⟨ds, hds, hs⟩ := hAttained
  apply hw.2
  refine ⟨hn, n.properDivisors \ ds, Finset.sdiff_subset, ?_⟩
  have hsum := Finset.sum_sdiff (f := fun d : ℕ => d) hds
  change _ + _ = total at hsum
  dsimp only [E] at hs
  omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readCofactorPalette {B : ℕ} (fallback : BoundedBranchPruning B)
    (b : Box) (data : List ℕ) : Option (Bool × List ℕ) :=
  match data with
  | 137 :: 0 :: tail => do
    let (k, tail) ← readVarNat 64 tail
    let (G, tail) ← readVarNat 64 tail
    let (ceilings, tail) ← readNatList b.remaining tail
    let (residues, tail) ← readLengthPrefixed tail
    if cofactorPaletteOk B b G k ceilings residues then some (true, tail) else none
  | _ => fallback.verify b data

def cofactorPalettePruning {B : ℕ} (fallback : BoundedBranchPruning B) :
    BoundedBranchPruning B where
  verify := readCofactorPalette fallback
  sound := by
    intro b data tail h
    unfold readCofactorPalette at h
    split at h
    · obtain ⟨⟨k, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨G, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨ceilings, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨residues, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · exact cofactorPaletteOk_closes ‹_›
      · contradiction
    · exact fallback.sound h

theorem checkRankNineCofactorBlock_closes {B : ℕ} {b : Box} {cuts : List Box}
    (hcuts : ClosedBelowCuts B cuts) (fuel count value : ℕ)
    (hlo : 1 < b.next) (hodd : Odd b.next)
    (hc : checkBoundedBlockWithPruning fangOddSplit true B
        (cofactorPalettePruning (twoTailPruning B)) fuel b cuts count value = true) :
    b.ClosedBelow B :=
  checkBoundedBlockWithPruning_closes hcuts fuel count value hlo hodd hc

end OddWeirdSubproblems

namespace OddWeirdSubproblems

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_37Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨71,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 262 0x505f269019303d502b0346c02c40e000601b0018001fc0c24038d01fc02ff55018f180b020c00000001c16f02e103ac0401951b07d50800000002e9028b01af6d0421028504ba78019013060c3900050101080e01040602000a0e0104060903000d01ac015f027a0e4938300f055301d201d847490c0502000001e8038201e101a00101f003cb0602240005130106e801a01704f0640c04a301f20c0e000511012202993210203a1402b203800c00052b010402fb01901801c2019903ae64080e000b49011d04a5696812048d018403970c000622011402b3551502c103ea200508000000567d2e038201b603e4019e029101010a1f00090d010108008104000f0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨71,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block0 (.nil))
      12 161 0x10400810000059c04c57f03ba02e83101ca56230215000850016d0203e001d83117180602ca030101d42c02dc041e050210056b0203000000005b0206ec02ec01b3018230018301890643070a05023500071d013e03d4535e0c01c14902940d0a0d000f540104c9180c3101a172175e1901b70a0e00102c010604010608000502d14501d0040402e80a75090198010c1400090d01010800810400150101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨61,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 372 0x2f01e81d04ce1e01b20102ef02c06a061000054b010801ac01040671040100004502d92401fd28029b01a91f3a0e040b01010e000000028b01e24c01fc2457610c059c2a00055d0103f602dc3445686e6601d86c02b20e0006360104e702a31c080c0602c41401b2126c01e02e3303011016000c028f01e901ec346f3101c903af01a83e7012010c000000105701ea068503d603b401977613010a24000b01e3010601dd010701d30107008104060906000801010501a40102b62c23140901eb01873702010a055902030000691104f50e1901c803dd01a30800000002d201fd27018f6a1902c003d501d43300056a011701ea04d803e80133019a01aa01a20f0005150102df01e6600183018101b4038b01d7010111000c540174048702ae039001af0186460804010a000000610598180606313b018f01b56c6d6b48250e00000004e001801a080b594906870a030a0000005f02c45402ac2e01f803aa7801ec050a49000d11010108008104000f0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨61,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 300 0x3bd7e02a70d02ab0802ed03f702aa0a7c011200055d01db04ea01f42818080402a4018c0502bf03f8180d0e15000801ed0104008103000601f1010601df010c01e9017b02000004067a04020900062c015f7d028002e40901881b02f96c2d0296020c000000028f02a522018c02a5038901fb0124010a26000a010105040104060900677e03b445019401b501fa01fc02230a00000002ce02a502b20c0601ae5001e923126c02c50c0000000c310187207901f51e620196050a3b000d4f01029504bc060601b601a31c02b073400802a10c00000001a17d02d302ea0183018c77020824000718010896021001bd01dd0293029801de25010a0000001400070a01080100080a010107008104000b01010065021a01e2019510047f41343009373818010e0561020300001a00
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨61,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block3 (.nil))
      13 164 0xc1e01480180165940045e3647014801910c00000012001a01a10155355401c34f3a018701a701010d0008510103a9018c04c901f725476f4b01c00e000527010404a04a780c01df02fd0198481410010c0000004d05c901d401c901d901ef1e3072010a000000038501c201ca5501d95003da2004090a37000b2e0102f805a7551803df27019201e314344a130c00000005061700080601010800810400130101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨61,1,false⟩,⟨73,2,true⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 187 0x5301bd146c0502b60901d836031f150c0000000b01d60286183d6639083a019e019024000501950101c112415a09090b3e26696c244801d90e1100110195013c01e57601e501cb028001b002f9050e180d0c00000008a62301943e058802ba03e4018d16010a00000001c501831a0497701c680d0836000d14010106008105060907000f3a01530201000002e14e445e4e01f601b45601dd01e909010c0000007203f31f01d60191019401c501d072370a2b00100101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨61,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block4 (.cons rankNineBridge3FiveOnlycomponent_37Block2 (.nil)))
      17 219 0x1509d318083924048e2101d8018301a71a600b01011000000001f00a01fb01f902ca02ba5101c001cc250a00000001cf1b07f0048901b401d301af01a15f020a40000901a10105f55375284a048b01f302a044050a00000002a901cc5402f101ff7f02f801ce08210005010106120105560102008101020081000001070b00085a01690201af02de10042501b34b49736548010c0567022101ca38018402e6362201d330019018010c0565026f028901d72f6e4402c31c48010a05063a00081a010106008100050005040105060900010800810800190101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨61,1,false⟩,⟨71,1,false⟩],89,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 320 0x16019f7c2b01af04c02a32040d0a0000003c0f029a722701b760018807021e00051201038f7c461a0c028d01a801ac280a00000002c801dc01fc110d02a60745444e01d201910c24000d0284012c04a3019404040441513202d802c4010c0000005505e703cd213948019d3c35370a0000003d01a67d029b02c40190028301f5028e101d0a0c0000000e01fb6c0501b606b04001906b264a000601ac01072301a402c5019b62010294750101b4250a001000080601010800810400060d010106008104060907000977016b02019801ef087606192b18487818010c0567022c0301a302be2501ad0149080565020500000180018b23252418080401810f05430e01822418080301011400000001b20191200f726c336108000000022f01a3028c5d0183183c015c000510016f604c019d3b01af051212010a0d000e0101000100
      (by decide) ⟨44, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_37Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨61,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 268 0xcb7140901a202cc2f4601c71403d30a00000001de1a01df6803037f6701ca01cc01e1040c27001101cb014d019c1f3c1359240c040202c401a213039d300401021200000005f158026601b20a4f02e304cf7d04290005360103a1351703bd070a02ba01e402cb01d20a11000b2601051e01f03d03da0203b04001a501bf01bf4924010c12000901010c1d01630201b45a3d28380301d402080561020300000108008117000a2c0155023e01be441901bf01060553021c01920d18100402075b240c047417010110050422000901010504010506090051200912141401fc038629020a000000530501c61c01937501aa010800000002ce10145501dc49273003010a3000120101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨61,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block6 (.cons rankNineBridge3FiveOnlycomponent_37Block5 (.nil)))
      14 185 0x40600800506008000000000018f02018202bd02d22402922d01da013c02b60e010c0502000004831e1223018003df08028c36010a0000000406093b000550017102010000010800810000010600810000000069023501cf713765244801d908056702030000000003a101ea01f8090902c401a20a0198787b520c00000008d303cc5303e5323b02dc01084b00091901029e02b3019c5f049c0186196f24130a10001001010057020100000007000504010506080000000600
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩],63,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block1 (.nil))
      19 93 0x50602999d85e7db0116e903e00604008900000108008117000f140104008103001036010102fa4706e202aa01a902e802a0180d0a00000001bb07e3482401d1018a01bf01fe03f8010a260018010105040105060703000a0101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨59,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 137 0x77c010504010506090001b801ca06b5242501d94504a902c445271500052a0109b11a0c01d902801203db0401da4820050c0000002e08b268484d02e801b902da01b86c24010c27000925010a8405d8028c028d7c03a7480901a52a36130c1300060e0107008103000b200104008103000914010801000614010c10010106008104000b0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨59,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 296 0x1ce04a001cf0402ba2b038006ed04010a11000712010601ec010108008104000519010400810004000d530179040103000501bd01f353019402d22401e601cd018d3001a83c0b01010e00000002a603a3741c01a275019801d9482600053801018d02ed01d31a01ea03b902b347241002010c13000a01010504010406090001d703d7371f293703fc02cd041100055501294f02f4482604e24103b80800000001e5018102cb36240c061402b05f79038a240101011025000942014201fb0807f63a02ba0201d502df0d0a00000003d804b85c028902f101d50101d406010a002500070a01080081000400063a01070100103a0163024701bc140f3001b57e2901190a05610203000001a46902080b0501be0a01d6030a23000509010102008104000d0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨59,1,false⟩,⟨79,1,false⟩],83,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 390 0x3d701d101cf02eb47018e0294781d03041100052f016001fc01e012373602b301d7700198140301010e00000001f2019f029301a301df6b018a4e0194029b01010c00000001ff01b17f6101bf04bf05029c04013e0005760102dd01e01f21039401fd775c050d000e018a010406090001040081000001070c000601f9010701f501830100050290010182040200001502b90a01ce012402a102b233031400056501870b0d084202a101d203180b000601a80198038e5b714f02b503a4450b000626014a06943603e259018d5101a010040e000814015242223f02fe7a2701a442070a00000f000b5301740f058005680284018d47029f020a00000002c45b0285181e01f1028501b902a3132200054001e80392018b262401f104a724240d00052d010f3168772901d802b304ae6c02c50a0f000b4c0103f5018403911f7d01b601894602010f00051301d303861703c603950405bf043f0a0a00000001031400090a010800810300060d010106008104060907000a0101006b02000004066a040200000c00
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨59,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block13 (.nil))
      12 222 0x681154901dc035a4104d36c0c00051301058d1601c301ad1d028c01eb51480e000570017a2a01ae01801d02c47317546a020e00051301734d03b00c4901fb01bc0722530d00067d01186903552101bc43028814050a0d000601010c01920105040104060900010206000c01840161020100002d023b1133694003ba0e00062101740c0701ad2901ff053448190a000000120e019c3301d00287124602010a0000003e49161f32455401d801903c0c010c3000113601530201000400081601a44e084d1401944848481030090c0e00070b01010700810400130101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨59,1,false⟩,⟨73,2,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 294 0x40600800506008008000c0286016101e569019002e901b6029a27029f2548250c13000a0197019b0201d803a10c6e01f34d03b11b2e1e06010c05021500087f0179020100000406090800051a016f02205b03a2795a056c46091d01b4250c056d02031500064c015d02010300054a018402e302d20802d0146201ce214b185202010e00000003b5029d750201ec019a01a003d903010a000000039b17019e01f506028d130190019060019c253d00067c01075f0106008100006702214d5901d5029f2722486c01cc0c010c05020000029f038a01901204500293019801f56a022c0005420166058c018819120901d662090301be018602a91c0e15000f2a015702010300061801019c232a04f55f01e4019f3322039551010c120014010100050608000500
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_37Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨59,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 345 0x2c194f5401a34b04a60d0c0b000502b20102f701bc01ad20019a6c01da029f2203100005029e01bd01e81601821a01840103fc2775019501a30c0000006d02d14e0a020b7b02b75302ce02010c2600093b01028f02ad243d77018f038f01b31e070a0000003c039a35069f01f101fa0600000001e7081201a57802e001807001bf01b20a000034000f01cd0108fe03a002ed070402c601c1183601d721018001140005330104d7018d170b7302f93701a231600c010c00000001080081000000004801fb018a04029e01943759183202d97924010e30000b12010107008105060907000b63016902018c2f64029a702c231108010a05670201e201c201c6018d132f1901080565020500004002952f1501090201c001e40d0a0000005b624d4630028f705b06010a000000019c0f28241806030301d85938466d180c011058000e01010059022e01cd1d0a500d32018101010a050200001400
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨59,1,false⟩,⟨71,1,false⟩],93,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 421 0x4404c42a028903ae028c01b2244802c50a00000005a94b0602bb174902a1059702a51b24010c26000801b9010301000501b901a7020213140b01ff3d01d2600802c801d802c46b020e0501a30203000001fb0e01b7591e01d902bf01d504012c000501c601cd018701a802be06790f01bc01cc0c012f02f40d0e0000007602b45a6a03a304c201c26002f80927000501e301fa540a7801de0805f902bc03010a0e000d02940106b92c0198029301d902c201da5f0398180c12000601c301c501fd01c601d1018c4c3010040402c0028001d8028f11301702121b000b01c6010601c0010b01b201a101000501c70101a00402000003930701ec440187137d3c0b020a0000003d02ea039d0a0f04f91001bb0b240005120102a74b0401c27d01a23001ae10030a0f00091a010298062902a0200a01a679018641070f0005300104060200094c0183038e23210d4302e4019001fc250a00000001f86d01b603ae6c442d67332712010c00000001080081000000001c048404d6018a5301d402f33c01fc2102020c40000b12010107008104060907000e0101007d02000004067c040200000c00
      (by decide) ⟨46, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨59,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block16 (.cons rankNineBridge3FiveOnlycomponent_37Block17 (.nil)))
      13 227 0x18a1e49018f2e4401b2266c010a0e00050801090100053001040671040100001f02874108040195018b440401b423020c00000002a101ac096801a41801b501c912022a000862014d02f76d371201a26a01b47f6c01c6130c1100130198015d0201b80236180808036c01b1010a0559020313000824012d764e01333f0288016b0a00054d014354019b330370028a25070b0c00094e010504010506090050190902cf033b0101080e00053301062828042401be0a6e6c01d90a0000006c01b106792a420202bc06010a00000001903d137701d3246c0d02ff250a2e001a0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨23,1,true⟩,⟨37,2,true⟩,⟨59,1,false⟩,⟨61,1,false⟩],173,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 322 0x406008066018403e60b0401ce0483453c0b0113000501ef010789294b1c1a029002f9020202e6018e4c01fc250e0000003e01f901e61b01f206aa0a01ce58150a00000001d101e80d01a85c0202a20188019502a40a00003f000a6901bc02fb4879697f04a202a124010d00096b01030081000005001069010c5e0201ff01f22403a402b87e0d00053f01079b33018e03e002a04902dc02a00800000002d06d02b702c73d0287019a320c6d21000a019d0103d12701b103a74203cc019702b21e07100005018301076601083f01040601b504010000353e3e01a45b6802c032667818010c0000002602ab01c001ff0a3758019f09190a0000002b05af146502b007450408370009390102ce30601810040201f369262e05018d01b8060101011200000001080081000000001201b3206702b27804c25c60050a3000120101000100
      (by decide) ⟨86, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨59,1,false⟩,⟨61,1,false⟩],119,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 231 0x485203b46301d8240c040205881e02a70c00000014038504e73102a201ef018f028d01980a02260007750105080107008100000000019f0236163c01db0403960d01d7020d0a05019d02534502ff1808021201c84801e02e4e0c010e05040000183002912b015f03bc450193010a400005590109003401d8170d791202f7018601d8010a00000001a202812001be02576f01ef1302b00824000b1a010f447a03c030010299040206e3029d0f00084301113d010406019704010000111c02a83663264a1e4c06aa6c150005150101f40d4b04f402c001a202a914010501010c1200100101000100
      (by decide) ⟨59, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨59,1,false⟩,⟨61,1,false⟩],87,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 296 0x1832901ba1101d40c2e01aa02c4482410000524014201fb2a02ad77020193240b000602a301432001bd01be4202c0096a227318010c00000003f06101bd150188029301f96a291b08020c00000002e93d01e702d602a23d09300235000f01e9010606010000010700810506090900091401018b0200052201018a04020400070101072a0105060903000743016f02000005066e0402000001fa0194060c5d2601f832031700050188010506090002f01424064303018b6a630d0a00000037038d655c5a02124923021f000830013b03880901c701a0180301f301e7286802df03010e00000003bc01bf6a5c01ea2c0184018302894d28000535010f31016502267b1218022e65018003090a05610203000002961f2d0184466336019a01010a22000e0101000100
      (by decide) ⟨43, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨59,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block18 (.cons rankNineBridge3FiveOnlycomponent_37Block14 (.cons rankNineBridge3FiveOnlycomponent_37Block11 (.cons rankNineBridge3FiveOnlycomponent_37Block12 (.cons rankNineBridge3FiveOnlycomponent_37Block15 (.nil))))))
      20 131 0x50605060800375c3b04976c1201c5018302ea7820050c00000002e50394277f697d01fc03d412010a000000029c5104a020127301bc2203d96c36010c0000002401df019d01a304ed01850101084e000b0f010107008104000e320104060903000514016f02000004066e04020000010800810f000a0d015d020103001b0101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨59,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block22 (.cons rankNineBridge3FiveOnlycomponent_37Block21 (.cons rankNineBridge3FiveOnlycomponent_37Block20 (.cons rankNineBridge3FiveOnlycomponent_37Block19 (.nil)))))
      19 215 0x4060080040600806a0e05880206025247019005b4019f050c00000001040081200005019b010400810300064d0102890200000406028804020000123604d101a2019a018c01ff230288190a00000033310601be01b961261201e0090a00000001b3029902ab0d06032f029802c401f42c2301010e47000a3f019d01ad3402a7621403930c3c010a0e0005170101b201c903df48182e04ed645302ac02010c1200130101090c01fb01000a0c0101ad040104000501010004067704010000000057020b4f25300d063d2102010a05530203000000001f00
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_37Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨53,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 255 0x7202cb5f036002e903d225462501010f000538018d01b703d202861a03f401e1435102960111000756010a01d40106dd2d01bc3703d001d8470191125603020c000000010417000506010700810000010607000901ab01051b017b0401000001a41c02fa5b6701b24801b406180614000541010406090001800302cb333001ae7b02bb23020a00000001f50404491c02920702019001912f2808010e0000000e1e0c03b902ef01d206039901cb3a0007370102da24244f02a12d01822101fb0a1b0f00062301071f010827015802b005a20c242008088b29180c010c0011000508010801000608010103008104000801010609016502010300050101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨53,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 234 0x604b01e34f01dc783109d30b0006018501010400810000010200810a00050181019302028b02c12c0d01f20c01ac01a602912502a0180c010e05020000091802d302be0a01c205e01606032a000536019f06e801932401a5165c09080000000602802101901550067901f93806010c0000003d7902c3018a3e02ba11029702a0013100054601b001af06c93103e02d12060c010a000010000b4501010700810400083b01018b04010400072f01d93b02db03018601d801b101931e070a000000028501ea03dd3a04ce0501d3361b1c0a23000a010105040104060903000801010004066f040100000800
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨53,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 142 0x2501cb04864803a5051c090800000001910703b8172a01a002c102b5011d0005260101ea01e202d601c51301d8411e01b4250a00000009f901b601c25c02c65b325a060122000a2c0102f4029e2f3c4b2501983801d62412010c000000420d059902c501de2201029a05020a00000026000e220101060200051001050401050609000108008108000d0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨53,1,false⟩,⟨83,1,false⟩],93,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 344 0x7b36c0301d50e04cf01ff028512019e0a000000088e154925210192018f02c30103b0482301010e28000801a7010301000501a701a70202000501b601a604020000018c01a503fa1804c0480301881e1718010c0000002f49018f7d31723a0a2300066c01185307f701933901922501d767070a0000002903a302912901ff01c01b4501a03448050c0000007c05d02002c43404a709180c010a35000d450103a901de01cf040401a103851a01d80246028817020e00000004c03b020a06cf0d01b16b04010a000029000b018701010402000d018101074901019d040100002201a1018402bc01c101ae410190480183311800054c01038506a50401c901fa27060b00051c01051601d801a301fe620c05d901d501c60c010a100005240104060000010806000620010c029801de019b4102f70406ad3301d725250c13000509010107008104000d0101007b02000004067a040200000c00
      (by decide) ⟨46, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨53,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 192 0x1bf5e01d801d85c23191c180d0a0000000107130006210102a602d102ed019c019d04825601fb224a24010c14000509010108008104000c01820169021e02892f450e0c0605670203d16d5a3d0504ad01090805650201d24f7601aa04073c1e72490a0506000058481e110184062a2402831d0190010c00000001038a02fa240801010802c401ca24563f018712011000000003a5440c018149018d039d1113010a0000005c793a018801a00488540d08760014010100570201000000000800
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨53,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block24 (.cons rankNineBridge3FiveOnlycomponent_37Block26 (.cons rankNineBridge3FiveOnlycomponent_37Block25 (.nil))))
      13 263 0x2877802d202b50d79530108000000039710060c680195018b0288181c0005140101d401ae02860a1b3601d903b103ae0f000529012902cd0f0201cb01a50183019002a001910a1200086c01ba01121e3e012405e524010a0c000d01be0144212d596701c746266c1755600c010e00000001081500080a010102008104000a0190016702018d664701cc470701010805650235282401d5028549242508056102051f0008670103c7f8d70118a604b0060400890406796e008234d1eccb014be007dd1c00061e011ec9fda90143e307a80604008921de8bafeb010a87e21ff018000a210135d0daf10120ef058b0604008911c6d5a10104aeeb14ff060400891b00130101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨53,1,false⟩,⟨79,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 343 0x4062e01aa30100401ad01af2e01ba010c01cb430502881004021a00060284010b04bf04b60299442c01fd01da01b40c4819120008029d01029406994002b501fc01f9390502a00110000538010400810300077601b302029a02a131019f081a707b01ab0190018f4948010e0502000004d10c02c41a02de1503fb13250d0a00000001d46e29414801182701c814043a00056f0101f704c6100402a431018f19018001c61d050c13000530010615014706b501aa18019c2307c710020d000c6e0107008103000a010105018e01ad040100000406040609000406090002a401d101fd019901fe1a018f01d83c0b012100054c0102ab2301911521240c06752e01a101d8600c01d83630040102140000002f048b01e74404a02301a7480e010a2c000a1f018005c801a403b901836101c50291331e06010c0000001600090c01080081030007010100018502000004060184040200000e00
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨53,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block30 (.nil))
      13 207 0x38e1c2d02e502c903a3019001a15b2301010c0014000508010701000608010108008100000007000b340177040100000186331201a36a37130201f9370a000000018a01b603863601a301883103bb13230a0a0c2900080101050401040609006801a402bf6c36240c0603b06c57150f5d1224240c040101011600000003900496267b0302b201e40201010a0000001301cd385808ec01805c05083f000b210102ca01eb1b029e6f721202c401a201a20183041b010e16001401010063022c576e2b45321802080561020300001200
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_37Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨53,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block31 (.nil))
      12 179 0xb0292545a12394201cc019f02a901b40a0c000000010419000544010504010506090300072e0105066f0401000005cc127f25028c1e2f02ce1213000512017d01b201cb6e0b02ea03b20d42040a0f00070b010108008104000c59015d02057857153c01880605590203000001933f301004042622303c24022e041401102200052b0102941d440194029802ae301308000000795f32162535240c01dd0101a2361302c744110101122600180101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨53,1,false⟩,⟨73,2,true⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 300 0x40601db04070005018c011b02c970019201a0441f03a501ca01cc0c010c00000003b6562101c83d49246b02920e47020c00000002e401b001e47e2e04c30202d603010a39000c019001eb02cb0c018b01bf37720f205402a62412010e000000038e03f45707018501e502db0c01805802c4250c2a000d5c010950019d02010000000003aa610183019b6601ec02aa01bc10250a0000006301840606411f3d0b7602019001900701f52401100000000973028b074c5601aa71018a028e2f080c00004600095001010600810000018b02018d0d02d728220293019d01b220070a0501890203000000000a5101856402f83624090901a1028f6c600c6c360d1709060202163d00070a010406090300080101006f023e4901806b011401a0381001d206010c050200001700
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨53,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block33 (.nil))
      14 184 0x40600800506008008001201b601530201000001db02ae5a0f29028c03e603b0200412010c1700093d01010600810400052f018102340202f44101fc01b601cc0802010a057f020300001a019b6536240c0601924601d8584a35020e002a0005260108008103000a2d016902632701904b018201e2011e06010a056702030000000001e371782b01de4124130823000b1c0102fa12018528100b018712633f02c3020c110016010100510201000500050401050608000400
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨53,1,false⟩,⟨71,1,false⟩],83,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 302 0x141604930201c03f453001f01e060e0005230169261501b408706f0493060b000501c6010801ec01875b04027a60484901d7010c0000006001b50402980801a0370801ae01b40a00000004bf030370244f01c118604811140c0036000e49010801cd0101807702e90c040201d96b336f3802f83611000545011b02e3024d5d780190039913050a0e000708010501900108008103000c540105060183040100004b0290200202072c5d200187314404010e00000068126c4922576001d7180d0a000000497601a00121704802c348010a0000005b611814020201c001ab61150a00004a000b430102844a0a024d4312018f073024250c00000002cc6f640401da291f0201ec0e22030c22000916010107008100050005040105060903000a0101006b02000005066a040200000c00
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨23,1,true⟩,⟨37,2,true⟩,⟨53,1,false⟩,⟨71,1,false⟩],163,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 296 0x1dd18018e2d01f64803af010800000005cc5b4e4102a44c01bf3601d820161f00054901028f1102801803bb02d648029e02010f000b01c901897804cc4f038301c73b05ac24010a0f000b1d0101b2320401e60401d9018f059a265206010c12000601970107008103000e01d001040601ab040100001101cc0c1501f71804a80c0c010a0000003b1d03d83c0c01b5236e10123001cc24010e00000058018b02d223019d127e3001a80414010c3f00093d010301d40298028d1803d9671d01fd070a000000019b049d03c901018e5f0b304e090a00000002e9028e0c106c03dd2e01b302250a34000a2e01c40299576501b3012e1701b5190c010c000000048b5201be5e01ae36018f387d6d21000c1a0101c901d20201c5270605f70c020d0a0f00140101000100
      (by decide) ⟨81, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨53,1,false⟩,⟨71,1,false⟩],113,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block36 (.nil))
      14 287 0x6ce5702a801b701f202a22101fc14040c110007170105860201820c7902b30401e5048f4824010c1200060101087b01f901000601fd01f8040200003205e301c0604a01d001b5029d02f71e0a00000002fd02b9019f029c0402a2029e01aa161802e00701010e00000004c302e306825520031402083f0009019a01028905b048019118038f697f0802d404100005420103ae7802a54f02ce6a41028f02030e000962010400810300096e01ef04010000040600801402b402aa01c02401f92902e501d94824010c1c00054c0109000702ad04ac01991802a702c02f010315010c1400091d0101ba085b02b201ba46018e05cd10090a00000013000520010800810300100101050f01e504010000000001a3020000040601a2040200001400
      (by decide) ⟨56, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨53,1,false⟩,⟨71,1,false⟩],83,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block35 (.nil))
      12 207 0x1f046230a02026f1301c2034523010f000501a60165652301310b0c02e14f010b000501a5019818610d24080383190c010a00000002ed0402020611494719071069281008011021000b4a0101cf063312019a1202952e0184070e00053001050401050609006c02f401ec01fd2c5701b701a25d45361c0c0000001502a23902f606072a02e811020a000000002b000f4401610201000002f51e113c5c100360214824180c010e0000005e5b410b2914485e0e250a0000000191790903481001a403061506010c35000e0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨53,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block34 (.cons rankNineBridge3FiveOnlycomponent_37Block32 (.cons rankNineBridge3FiveOnlycomponent_37Block29 (.cons rankNineBridge3FiveOnlycomponent_37Block28 (.cons rankNineBridge3FiveOnlycomponent_37Block27 (.nil))))))
      18 149 0x7801b70393542903ce49186501c610000654017603987a6402e401e301886d35010e00095b01050401040609030007320104066f0401000001cc01bb02bd5705be620a2a2a06121600051301029c01d51e05495504d1362f0601010c100007190105ca01a6019d01ae760a028e01a201980b0a12000501010e1e015d0201934d50171b6d0801080559020310000d0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_37Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨23,2,false⟩,⟨37,2,true⟩,⟨53,1,false⟩,⟨61,1,false⟩],139,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 299 0x5060080038701811701f4180802024b01c5346c038c081b02100000000a01b74724282c3c1501806d018a250c000000607536019101991c2a707203d412010c00000003e502940201bd6301a24e0c02c0050a53000f01010501e401c70401000001d139029d3c02946d0293010800000004f4641501cd063401db018d0f0701240006019d01a003cf01b906031c7001af0c03b0600d0c00000002f502912701fe29372d02d018010a23000d7d011201f91806040249622d01d301b21f0b1000051401793c0368481004027501ad53038507020e110009290103a603f94101ac01fa25180d0800000001a32a01ba01da071c0405930196030a20000921010803af03a002c46c3e02a0103c0302020c0000000108008118001101010001bb020000050601ba040200000e00
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨53,1,false⟩,⟨61,1,false⟩],103,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 208 0x62029a0168064b212f01a70b000501c201184f14537801993f016b0a0009580101a76a01f8240c010301a4036a028c5b11020e000000287f6f019c3101b801b5126c230124000563010580465f3201a303087e0182070d000a1a0103a101bd7901ab028e02018b01cb58010a11000d18010506090005060907000f5f0105067d0401000001c2210c0f15244804681a0a13000511016538022036060a020c3c01d8010c0e000812011733032962603534030a0a000718010d454503cb1b3a01a40301b101a551010c1100120101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨23,2,false⟩,⟨37,2,true⟩,⟨53,1,false⟩,⟨61,1,false⟩],153,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 172 0x40600800400056c01b4240701be3803b0018f09160104010c100009710102be01b14001c202833607a70184040701110009190102f801900a1807028603f14c63019924010c1200060101106201e50100063801e404020004000504010406090002de450402038f0f1202ea222301010c1400060e0108008103000b2a01e10100062a01e004020000048f60038f3118114101be18010a13000e01010001d5020000040601d4040200000e00
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨23,1,true⟩,⟨37,2,true⟩,⟨53,1,true⟩,⟨61,1,false⟩],257,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 249 0x7e03d254401de6b019002a001fc1e05020c12000a5a01a30100065a01a20402000001d022019324797201994101e6120007019e0103e002ef0a5301cf048d10130e01010f00071701362302806801b16f029201e9029d3612010c000014000f01aa010293020300056e0192040200007004a6020402cc3201962b47770113000513017004e02f610190032e03c77f3524010c0000003203c001b702db575838551a1f01020c23000b2701090002df01800e084301ce78019a01df0111000629010108008104000a32010406028d040100000e1d5c019403b13801bf28240d15000612014e220e01d710200490180b0e0a0d000e0101000100
      (by decide) ⟨128, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨53,1,false⟩,⟨61,1,false⟩],153,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block43 (.nil))
      15 242 0xb040180040603000535018d0100050801048c02000762010003ff0300065101fe0402000068040220134c01a301ae12607f018918010e1700075b01090003a80c01b35d01f25502ba01b002010a12000e01010b2e0103dd020005080103dc04030005019201008003c61c01c91302fe038604bb063a0d01010c0015000d6001a90401000002d27201e57a2201c35f2301fd01d22a2301010e000000028e240c0302c73850190201871a028e340101011000003300061701a701ca52025f2301e701d10282061e010c1100050901010800810400080101051101990401030005010100028102000004060280040200000e00
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨53,1,false⟩,⟨61,1,false⟩],103,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block44 (.cons rankNineBridge3FiveOnlycomponent_37Block42 (.nil)))
      13 173 0x360397100216018601a84f0d01d612010c00000002aa0e381501880c4802e8018e030a2300085001cd03a40c040201d8393362018b021f35020e00000002ac565d3b018102e201028e330423000a1a0103a902c14401d0019e01d501d90101010a11000a0101082c01a3020200054901a20402000001f5340c01e501a73f510f00051e01683001b51401b7010609000712010102080403b701d83201080b001601010004060199040100000900
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨53,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block39 (.cons rankNineBridge3FiveOnlycomponent_37Block38 (.cons rankNineBridge3FiveOnlycomponent_37Block37 (.nil))))
      18 132 0x50601b828046901ba0c0d6c1301a12410000515010c032001d9038903bc01841656018a4e010c0013000706010b1801010700810400053001052c010108008104000701010b2001018f04010000283601cd01f6410d060f00050c01090100092301040671040100000000530204042803324813180c0d0a054f02031a00090101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨53,1,false⟩,⟨59,1,false⟩],109,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 251 0x50600800506090700094601095e01e10100065e01e00402000003b7243201d3651403d1029b6c011300055e01981145019001a63704ec1901900d000601d0010701b9010104008104000d018f01dd0401000005060506090a00093d0101d1020300057401d0040200005d028e3c023a4a01fc01ec01d4030a00000002c84f01e447240c03031602ae2d02d3306b0101102c000932010b13018f6c0902bb1201c7522701943402010e00000001df04b0019f03110201bc753602bf01c2520c00002b001439019f0401000045390903165f1e482b6104490c1200052101090052490e794a01a813180c010a0e001001010005060197040100000900
      (by decide) ⟨54, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_37Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨37,2,true⟩,⟨53,1,false⟩,⟨59,1,false⟩],167,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 274 0x4502b3344a14441e6e01a6038d0a00000001aa2e01e324029f262720101001b82000093e011a02d1646202972f6c47251e4d020c0000003b582102f70a01d84a480195440a2000081701961f01de7c035965058f7f23360d0009018d0102d6029f01af115102fe01de01c6120110001601b701040601b10401000001cb01840c170201bf484e01420a0000000801fd01dc2c5d1b1603080000000f1901833c06033a3f1a4801805701010e00003a00083c01c93a461402a20301cf07080000000391694f4b3c2603af4001ae0a03010c1e000b42011102ae683803cc543940080b00072c0101a8028708220c7302970192234901d5040c00000002e6018101ac044e02bc284801cc0d0a2500180101000100
      (by decide) ⟨83, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨23,1,true⟩,⟨37,2,true⟩,⟨53,1,false⟩,⟨59,1,false⟩],297,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 191 0x406008004060080000002e30c00064301e20100056501b202f52402c50e01a51c3101a330480110000665013505b708457f730525080a0005090109019601082201cd0100062201cc0402000002c302e54329069848153f60251200083a0102db020300053f01da0402000001ac03e0770c018601c302bf46187a42070c17000514016501ab4e02c6244802d903e322030a0f000b0101091601c50100061601090001020400081401040602bb040100000406010800810e00090101000100
      (by decide) ⟨148, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨53,1,false⟩,⟨59,1,false⟩],167,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block48 (.nil))
      12 261 0x40600800400052d01930401000004bb01d40e120202310701e80601f201b86c1b0802101b000d0101050d018504010000028f0700062c018e0100052c01a402ed01910186084b3101a6019203af0a11000d01b0010281020000040602800402000001dc3f32381e040201e14101d8173001010e0000004301ad0c02023101b801bf01982f0005570101d136361e210301a835029d2248250f000a59012001b73a0804665a01b602da44040e0005140101f2410502882e07019002e30c0408010c1100082e019d02ef1848495701fd019701e4010a0000002603c802a00b1902a801b03e01de600c010c2400090d010108008104000d010100040601ef0401000000000b00
      (by decide) ⟨83, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨53,1,false⟩,⟨59,1,false⟩],61,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block47 (.cons rankNineBridge3FiveOnlycomponent_37Block50 (.cons rankNineBridge3FiveOnlycomponent_37Block49 (.nil))))
      16 207 0xb040180040603000b2801df0401000003ea040201be01ac351601d5019b01db063202010e1a00090101051901c304010000040607000b019701850200000406058404020a00080c0102a904010400063401040601a70401000005060a00087001100701cd019901d5202401080000000224018625396c01d60101010a1c000812010800810004000d3301018702000546010186040200004924390191035b6e0b01010a00000076112a018975111125081f000c010105040105060903000c0101006d02000005066c040200000c00
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩],55,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block23 (.cons rankNineBridge3FiveOnlycomponent_37Block10 (.cons rankNineBridge3FiveOnlycomponent_37Block9 (.cons rankNineBridge3FiveOnlycomponent_37Block8 (.cons rankNineBridge3FiveOnlycomponent_37Block7 (.nil))))))
      21 180 0x506010300810199020185039547490190180802c86f6903af020c0501970201a0091242029602a42401fd04e34824010c0501950205000006ed03da0f01af03ae03f570090800000006c218019d02ac01d34f01bc250c010a00000002bc070388041f02852201b64801ff1f0101010e000000010800817700081c010901000520010108008104001034010406019304010000010700810c00081801750200000406740402000000005902011000110101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨47,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 328 0x40604060406080075025430029f4d01df186c2101931808050c1a0008600106257b01aa028e3602c401a24c039a010c000013000901f8010e01ca2c5301ac080401d86c6c5401850c0502130010028a017701000801880173020e02cc4701981c5802fa4a06030a05710203000001c50303986702a601b801d34272180c010c0000005a02ee01f26c02e26701920285180d0a00000031604810047d64693a6001a41c093f10060102120000003f02b632307810041a3c02de4848781006010101120000006d0012018a017302010004000504010406080002c001f74f029a1c0902c42f73693902b2090a0e00000002882202ed019701827e200190019001d22a1806070e3100060101050401040609000000710201f4050f01874c484802018e320e0701010e056d0204031701c22d172a5210050a056b02050000010800813300110101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨47,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 186 0x40601fc019001df019001ad284801c014050a00000008d31108018e01d022052c01ef02d80184050c290009018401052a01bc5d5904a101d4040808d5131404010c000000028b0282019801e801c540079e3e0822000812010300810300064c01094001af0100065601ae040200054e01040609000406090001961a7d1701fd0861270800000002e8019802295001c87c01a703cc750a26000c160107008100000108008109000b010100018502000004060184040200000e00
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨47,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block54 (.nil))
      11 199 0x623a02af02da0602c501d701ec57020a000000049114630602d9182b04bc1e000701a301040100080a0101020200050199010b26017704010300056e01976d7201be0901e50601bc096c01e12d3611000a4301050401040609006e018e019d01884e0c01a125080000006b3602e7143501a3141b03042000053b01d602bd25240c746a402c01d16d0501010e11000f010108350103a43305b40701820f7302a406010a0000000107008100000019000504010506090300070c0105066f04010500070101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_37Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨47,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 318 0x227029504dd221a019b6c0b000669010f04f5364f02f63101fe600c010a0e000902a40105060000000005ad06019001a55401c329028a7c1400052601396804a501973604c101d3018012270a0000006103a6019b01aa02810190721a0321000501d701049501a801af2e04ab090185350d0011790107008105060906000d65017d02000005067c04020000028b034a073407019648486a26010c0000000506090001a72b22172c241808019448483a034f020101011200000001f57401a01c01dc02c802024500052c01ea03bc01960d03bc2f410601010a000010000c4901c30b039b1201d804a95d030800000001a24e018302ff01ec01dc1e01d83339362412010e0000000106290006210103994b06f83301b64749331d020a0e000b0f010108008104000f0101006502272c06480a6a095a080561020300001200
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨47,1,false⟩,⟨89,1,false⟩],109,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 214 0x4060104008101d9020900054101d8040200000703b401dd6701c402a102b401a9080000004602e72403da491d01c80f6d6d0a25000901b201135801cf0401000004815a038f471902a52803080000001801bd04ab3a4d01d702c0010800000006f10801892c12029c01db01d8362412010c36000b16010606010107008104000d5801a1040100005602b8029946019048790e2d1e06010c1500053d0109003b03a60601dd7204a31405080000002005ff3301f101ad18424801fc250a2000070b010108008104000f01010004060197040100000900
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨47,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block56 (.cons rankNineBridge3FiveOnlycomponent_37Block57 (.nil)))
      13 242 0x40602000801ac01102701984e0601d06c04e202250a000000058c461a372b019002d84a01d81e00055001010400810400071a010200810000010700810406090c000d01bd0101870200056e0101860402000004a57333019702e60147010800000001af482b114501c9193005010a0000006001ea4801a31d500b5e02860a0a33000b2a013339019232028e12281a01966c6c01a224130e00000000170005040104060903000b4c016d02000004066c0402000001aa504e37240c063b671c5001d9019b070e0000001c2f04f16c363732550d73062c00051301029a0301ca375d6c240d01c54a04010c1000140101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨47,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 165 0x38c01a04631320603b36b01010a0e000701950114351e02b91502cd01bd0d02a0180c010c00000001a6630502ce360450190800000003f71d347502cf0801f3020800000002810380060198246a56019a304801d5040c4300101e0107008100000000010600810b000737010b2301018904010000000077060d2f01b30c03a704ff126c0c610c18000801010504010506090300060101006f02000005066e040200000c00
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨23,1,true⟩,⟨37,2,true⟩,⟨47,1,false⟩,⟨83,1,false⟩],171,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 214 0x89903f65b26028b02a1018c018751011000057a0108008100000500051f01070081000004060000010200810000001000087101bb020000040601ba04020000039f480193637201a36b13080000002a5902e601d27e01820186260005570102a13f4e272b325401906401b606010c10000944014b591a018f01b9039202da3001bc050a00000001833002fd0e48273e028301d85f01c1010c250007160101b5018204a1029f01cf01fb770d000b270130038e053c01b401a904e2020800000001fe02d41401cb049302c92801081e00140101000100
      (by decide) ⟨85, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨47,1,false⟩,⟨83,1,false⟩],119,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 169 0x2402e07901c640281808040b03a56c02b80d0e00000002cf4c019c02965903d301a21d73132500054e01040081030007160108008103000e3e01054501a1040103000d010105040104060900018701db048a01ef019502c5660501010a1500084f010c3f0197020000040601960402000001f801916b3601d701eb335508010a0000004f01d702ce018e01af01a801a217018b02c301010c33000b0f010108008104000b0101000100
      (by decide) ⟨59, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨47,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block61 (.cons rankNineBridge3FiveOnlycomponent_37Block60 (.nil)))
      14 257 0x40602de01cd019f018901d80f21100402fc3b018d01d802e0040201021200000001fc3b01863802ba48100402a9029b01c0028d6b070101103900071f016001a21a2304f601a42b4a01be190a0f000601960103008103000d3e01850401000001ce13018901fd7508028702a0322e02a05807020e00000001f0058502e802a00e019401c105301403020c30000d5e0102810401000003b104c56f02f001cb61186d08000000039d02ae018001fb0801952b600288190a2700082e01a13001d80a3e180602ca4f5039412b02c301011014000509010108008104000a0101090c01f90401030005010100040601ab04010000000077020000040676040200001600
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨47,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block58 (.cons rankNineBridge3FiveOnlycomponent_37Block55 (.cons rankNineBridge3FiveOnlycomponent_37Block53 (.nil))))
      16 210 0x406040601ab7f008225a6b6b10155b5089a1200061e0123b6e69b014cb607e2060400893b82949781010bac9421ec18000a6501040604d6eb890129e605df0b00076a01bbbad90105c6d117d70900061e0102e4d49d0167b309840604008901dbf1a8a7010facd827af180006220167828fed010dddf0259f06040089039fd989e597010284f7df01a2ab1c000e4601050608afe2a701048da014ad0c00062c01050600800506080001080081000000006b0201130006170101e3f39d910101c0eee2018bc8060400891100130101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_37Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨47,1,false⟩,⟨79,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 162 0x1c605a23c02826a0101e064019c070a00000001d30283280c3501b101ca01bf1901b424010c002700097501053901054101a10100064101a0040203000615016e5703a3070631018703da018f400a0f0008010105040105060900010700810506090b000931010197020005330101960402000067028003c80184643f6c356c5a12010c000000050600000108008121000b01010077020000050676040200000c00
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨37,2,true⟩,⟨47,1,false⟩,⟨79,1,false⟩],127,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 162 0x47321101ef08019448018d4b0c00060194018c01d701d84839190a05080000007f13126812362418062d694848442818060401021400000002721a5854038c6c252f000c390121092c01c548018c4c485b360c00054801b940029c01b601bf0a01d305010d00053501020903d9331204ac780d080b000d2e0104060406090004060900029302c602fb2602c20101ca0c02010a000000010800812100110101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block66 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨23,1,true⟩,⟨37,2,true⟩,⟨47,1,false⟩,⟨79,1,false⟩],191,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 343 0x40603d001af2e0186018801c803b802b00e0713000501ef018f6c256b028570019d264c050a0000001000083f010801bb01040601d10401000007d3026602b701ec01f205883b0d010a000000070590064601aa02da01e2050828000701e401050189010701000501dc01c70201f701841f18019303941505080501c5021801c8122b2e4a1004018401a060306018100402010101140501c10201f301f90c30020504b30204010a050600004201d426018f24375401dd1a6e503c0c51000514016002e51412674b444c2001b8100701010e000000186e6419557001904801bc1b01010c000025000853018d7502ab4802bd130c5401d6030a0000000502ea0b784801cb4e1d1a3001a8192000082a01028f28019a3501f20401f203b008000000048d01ce2d013502c450018870028a2c0b2200081f0101080081000001ba01ee01913002d50601a242314d06010c1800140101000100
      (by decide) ⟨95, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block67 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨47,1,false⟩,⟨79,1,false⟩],127,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block65 (.nil))
      11 237 0x1be042d5605ca607801a0386c680e00064b01d403028c019c0602c401850b1203b82e10000501b6010a01d46b3301d201d802a405018b019001fc2301010e16000501b3010701ab019d6901b91003940c01e86c014720050f0005018101d0354301d302e3049001b102c2020e00052e010108020007080107010006650101b3020300056e01b2040200002802fd7002a337164a01860811000525017d03e106019147492349018f0c0c4e06010e00000001e26414781a0486681404010a220009210102ac31390381018f02c46c694b1e06010c00000001040081180011010100040601a50401000000000b00
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block68 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨47,1,false⟩,⟨79,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block64 (.cons rankNineBridge3FiveOnlycomponent_37Block67 (.cons rankNineBridge3FiveOnlycomponent_37Block66 (.nil))))
      17 353 0x406040602a004d40182671302ba03cb602c01f50a1500061701ee01db2c038a062105df02a0014714051000063201010400810400075901b70100065901b6040200055101040601c704aa04ac01db02a4602b7b7a5c030213000e2701052c01b10401000001d102e96c212b18315404fb5c0413000552010001000b6d0102a5020000040602a404020b00080c0101bf04010400064b0104067f04010000556b3d01b34809018001bb20050a0000001201ab61611c240369124e0c010c0000003a01b10601df374601b5180c35000526014d1702964c4c1401b809080b000b3c012f01bd0e6c6c4b240184510b0005240101ae5f1158462d76356c1b01bd01a30c000000028a7e196c01ec710201fe07010a000023000923013e04c10919029001d3065333010a0000000012000504010506090004000828016b02018b3b3b1b340c450908056702473b2731291c2f12030301010c056502052000070101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block69 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨47,1,false⟩,⟨73,2,true⟩],101,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 196 0x40600800406000004060285040100004d02d3018606930c01a37d4206010a1f00051b012f03d801d82418061401f81a01d7014801d8460102101600080101102901f90401000004066f01ab03c4019101c65702c65a03030c010c0000001c000c100101cf040104000a47010406090046480196711801d82448018401ae0c070c1500051d01363901a56c36240c060293151d6b036901d836240c050214180008120108008103000d010100019702483d0a50411e2a0a0401830a050195020300001700
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block70 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨47,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block69 (.nil))
      15 212 0x401000a040180050603000e0101054801000001b7020187170292385f651b01bd01d6030a0501b50202df6c72247f5e02bf1a44020c010c0501b3020500000601b20194241e240901e16f076201a224100102104300097e0103b92f440677671e2a0e01820190010c100008100108008103000c370101890201040006270103a701018502a94103ed1e0d01f7130a0000000195048d029005d01e01c6120a08000023000f27017b0201000001ae01a32d4c11126c6c630a0a00000005060918000e010100650201000500050401050608000400
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block71 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨47,1,false⟩,⟨71,1,false⟩],141,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 325 0x506272b29186c0429018c01fb780294251100087c0108010105028401cf04010000029001ce4f1e040802be1c029c1200057e0101b001967930100402023031770290500701011000000052607c0502292e6501bd02a123000a69013d02961f0402c625446f07590c0d0005018201059c1501b601fd180201be6403019f36490c0000000108008119000501bb018e7101f43551048a230208000000028e302b6501cb6b018202a503970d0a00000002be0702df1c1b53039c03b0280f0a30000a4f01ec64202202af57029058080b000b2c01445601b303986604281604f0019024010c00000013048c01e82f03b22202ea180c2100175d0101bf020000050601be04020000723b0186224e5c3501cf041800072e0104b60f018e1701816e645d24130d00051b010504010506090003b902ee104b5e04cd0d451a010a1200140101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_37Block72 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨23,2,false⟩,⟨37,2,true⟩,⟨47,1,false⟩,⟨71,1,false⟩],155,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 192 0x40603bd018e3102ac04a7484701a954010a000000507b05d5410d01837401ac2448180b01010e00000001082c000637011a581b03ef019001b603e4019b01a901a30a00000047018001d202a401902701f9464a1c0394010c00002a000a3401062a01ef020200053501ee0402000400050401054801f32b380f3b3101db018302aa01d90a0f00092b010f3b01e104010000350394721272096c24456c600d0c00000000170009080101070081040609070010010100040601d7040100000900
      (by decide) ⟨77, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block73 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨23,1,true⟩,⟨37,2,true⟩,⟨47,1,false⟩,⟨71,1,false⟩],263,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 178 0x406040604060600097001a90100067001a804020300073101a30401000003ad16320289607a5455018c11000a0196011101920105350193040100006f01da01ba0603130290494c4302c42201020e18000860010d5c01029502000004060294040200004710018401c10801836e5f018c4c18010c1e0005190108018819019f040429019701900401e40701010e140005140101e31f2a01c404822002ba040c010a0f0005080104060903000e0101000100
      (by decide) ⟨131, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block74 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨47,1,false⟩,⟨71,1,false⟩],103,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block72 (.cons rankNineBridge3FiveOnlycomponent_37Block73 (.nil)))
      12 224 0x40602000a1601071401a50401000004060080040600800d00070a0195040103000614010485040104001001ca0103f104010000000002870a00056c010286040200001d06a346335525180d080000003c02cb394303d3121301a234030a00000002a00186066b01c3028b0601913b0253010c36000b6c013401c203b00d1a04fc019a2412010a0f00070801050a010800810300062d0101a7020300054f01a604020000701e0d5f0701ce093108000000035f0a01c302130101e2191d000916012a01c71d01971103e901904206010a0f00160101000406019b040100000900
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block75 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨47,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block74 (.cons rankNineBridge3FiveOnlycomponent_37Block71 (.nil)))
      14 265 0x506018d04010000450191122b01a1063d01b4240117000501b1019a62300f040201865201b41f02040c0000006c7b01056257091d43610a00000046620903521a19530195442b00093401056a013d08600802026c0605332e01b418080201010114000000019f04f2018702ba37029b025d36010a27000d20010506090005060900010800810c0012690105067f04010000100c4659381848018c04010a0000000324024304130b4a4801910a00000001901a480f2c410b3e082f000928017a6f1808022b1f22265639020c0d000512010a018d6a01eb4117221530070a0d001401010067022d1810040202304a090339020c0565027c2f2c0403355009080561020500002200
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block76 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨23,2,false⟩,⟨37,2,true⟩,⟨47,1,false⟩,⟨61,1,false⟩],209,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 238 0x50605060f7d0194310a31180802028f13019003018d029e03101a0005160101b7039d0198664e01c403bd018f02010a11001501ad0103870401000005060080050605060e000f019101ed010005019101c87501f91801910a01fd0701ff620e00060190015b02a8227d02880c02e203da24010a0000006d02d308018721039d0187051e000a400102a91802be01d101fe64694e58090a0f000528015a4f02aa038e1e0402c801987902cf17020c00000003bb038f0801877701e203d30e08000000002700142a01dd0401000001f001d878211a520182111b01ed18010c160010010100050602cd040100000900
      (by decide) ⟨104, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block77 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨47,1,false⟩,⟨61,1,false⟩],135,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 224 0x29f01c3019579711f01a104340d000511010387766e1e043c01c101cb22030d00056201b402920d01800e019e2a01c601a20e000b2a012501ff061e02b92001a003c906010a0f00065e01bc3004ef371f496e3106010b000e019901054701c1040100006c028d32330d01c7473006100005100101a37340204321134d01c0010c00084f01216002ac7f0185320e01080b000b530101b3020005080101b204020000050605060900050609001b701b02070401f125080000001702a663061512192f019001b52a000a160103cd431b01d56f27275e7d1c0a0d00140101000100
      (by decide) ⟨67, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block78 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨37,2,true⟩,⟨47,1,true⟩,⟨61,1,false⟩],239,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 183 0x391f5701a26c242401c10b02f50d000613012302e11d622c01ea01bb78250c000777010785300101c101ce2101a22d090d00053d01127401bb167002ee4e483c0d0a0d000c0101083201810200000406028004020000061302ae0401d2026248021700052601048001dd291224245e6501db130a00001000061301a1132d0198019a20280701010a0d0005270102b001850c18123802e64428250a0000000280019c1d0402223901c701be0101010c2200120101000100
      (by decide) ⟨119, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block79 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨23,2,false⟩,⟨37,2,true⟩,⟨47,1,false⟩,⟨61,1,false⟩],239,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 207 0x4060406040601830298019a040b02bb03bd4d0b060a16000e01d40189010005080104880403000548010080019603836901c90c0483019d304b211e070c1400074d01297d0203851806040202a001820e03ae02010e13000a01010a4701dd0100064701dc040200006e15038201cf3a5a664814050a12000e5f01dd0401000002b6019750018e027e6e01c4484878190c160009330103cd020300053801cc0402000005ba7302b77f01b301fd2d011100061001018b041104c732333b09080b0012010100040603a7040100000900
      (by decide) ⟨119, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_37Block80 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨47,1,false⟩,⟨61,1,false⟩],239,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 238 0x4060406040601a902d00c020201d4420a01853b6061018f310e1c000712011201ae0107890200067f0100800406008006000969018b04010000707004cb2f01018c03a11201c101c10a000000018c02d801955c6205883001b94f192700082701038201e863184704f101982547050a00000003a5696f0e3801fb02d750727f0a20000910010103008104000c2f0106b50200052f01067a02986602c20601da01b50293685602010c13000a01010c2701e104010000047f1d01ff01c01810040201f201c001ba302e0603101b00070101051701c5040103000b010100058702000004060586040200000e00
      (by decide) ⟨119, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block81 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨47,1,false⟩,⟨61,1,false⟩],135,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block77 (.cons rankNineBridge3FiveOnlycomponent_37Block76 (.nil)))
      15 183 0x5b6c6e03bf1001b50191226901a701ea010c12000a01ae01f501000601ae01f40402000003ae01ce0601b91f646201b436010a14000777014301654f0402c40d0294080b000d0101057601e504010000170f0189018b1801de6f0b01110005280101841c019030090c0c018205190a0e000843018a2b01af01af01b47601f53f06010a0f0007140107be33029c04ee3503bb496d080d0006010105040105060903001001010001d1020000050601d00402000000001000
      (by decide) ⟨67, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block82 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨47,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block75 (.cons rankNineBridge3FiveOnlycomponent_37Block70 (.cons rankNineBridge3FiveOnlycomponent_37Block63 (.cons rankNineBridge3FiveOnlycomponent_37Block62 (.cons rankNineBridge3FiveOnlycomponent_37Block59 (.cons rankNineBridge3FiveOnlycomponent_37Block68 (.nil)))))))
      22 156 0x5065b0201ca2101812c6544060559020300003202836d526859070196061e000713010900576317046a6c1002a80c010a00000005061300062701357c01f85505a239690903dd5001010c00000002e402b45102b401905b039b0320000844010106008104000e390165022f2c2a7b7f31570908056102030000333f01803d2f365c01b3080000000101a73a1001860801a237082b00240101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block83 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨23,2,false⟩,⟨37,2,true⟩,⟨47,1,false⟩,⟨59,1,false⟩],145,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 179 0x5a6d7d0102d514018f206f130c00051e01050401050609004902c901db15028603821a01be01cc0d14000f018d01086801d902020005018601d80402000064271e01f029456c6c60020a1100052001272601aa01d80913446108000000029b0406036f1601982a660501010c1d00093d016c372c018122026c1d0198236c010c00000002c51e140a2601b56309081d0007170101b1028d4b2b018d03019602940c010a100012010100050601c5040100000900
      (by decide) ⟨72, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block84 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨23,2,false⟩,⟨37,2,true⟩,⟨47,1,false⟩,⟨59,1,false⟩],235,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 265 0x5060506050602f2432401e903bf01b001bb019708150014029101f104010000050600806a0359294e0b02de0195019015000772013c02c401904901bf21120188039b030f00065d0102cd028706040192018e1b7507018901fc1e06010e15000501010b4b01cd0100064b01cc04020000686101b0603302cf4e083a01d818010c00001700071d01271d0803f4019604bb471108010a0e000701800109000108008106000a5d0103b1020300056901b00402000001e901ee023116067301c001982004050c16000511010196095b5a0f04a801cf03080c00063a01f22a6601f45d2f01b6019703010a0000000395273e02f201c601960201081e001a01010005060397040100000900
      (by decide) ⟨117, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block85 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨47,1,false⟩,⟨59,1,false⟩],145,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block84 (.nil))
      11 225 0x20190380019c039a7e03ab01a9080000000107008100001e1405a1040202c401f623018b0c5a1101010e2a000b01010544019b0401000001b502e448015a3701981b20050a1300066001ea600c496b5b0103c024180c010c0e0007660105060903000b54010287020000050602860402000001024e01d3018902cc028018064101010c00000077245101e9362409060301d802ef0b270c020210350007140101e3725b0e5d0902f72202010a0d00103601fb0401000002c1151b3922053030655c0a1100050f01561e51575702a33205080a0012010100050601eb040100000900
      (by decide) ⟨72, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block86 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨23,2,false⟩,⟨37,2,true⟩,⟨47,1,false⟩,⟨59,1,false⟩],275,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 151 0x4060406040601b802b9440188018201fb03eb01081500090101051901d70100061901d604020005110100800406008000000000058b020d000523018a040200007c01e303d11f7002d53902a201be030a15000d4701058504010000048f520d2f0c1a01c402e22b4d18010c16000c2401e70100060d01e60402000004bf020800051201be040203000b010100040604a5040100000900
      (by decide) ⟨137, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block87 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨47,1,false⟩,⟨59,1,false⟩],275,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 196 0x20006020104060200082b010dff02000508010dfe0403000528010080040600800a01bb03c0296705a8585e02010a14000d4e010aef0200050d010aee040200000bd108000543010bd0040200004601ba01f64330028801ea4e018c050a160005170101b72301d80a02a8018a600c01ac0602010c12000601010a2b01d30100062b01d2040200004e02db0c7b3912061004020201f001c0029c0401101a00091401098702000517010986040204000b01010007e7020000040607e6040200000e00
      (by decide) ⟨137, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_37Block88 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨47,1,false⟩,⟨59,1,false⟩],145,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block87 (.cons rankNineBridge3FiveOnlycomponent_37Block86 (.nil)))
      13 146 0x406000002d90600060d01d80402000002cf0700061101ce0402030006330102bb020300053301ba040200002c03c0012d02f5039a4603080000003201852801f601e8018902fa02ca03010a25000e5601bd04010300094a01ab0401000038401e019c2f02d2111e01010a120008010105040104060900225a019b7b01a0451e05080f001801010004060293040100000900
      (by decide) ⟨72, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block89 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨47,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block82 (.cons rankNineBridge3FiveOnlycomponent_37Block81 (.cons rankNineBridge3FiveOnlycomponent_37Block80 (.cons rankNineBridge3FiveOnlycomponent_37Block79 (.cons rankNineBridge3FiveOnlycomponent_37Block78 (.nil))))))
      19 137 0x18401f60b01f852038602d81601d6030a11000a5b01a10100065b01a00402000022018a02a11c52773d01d83c0d0a000000010800811a0009190190015901d52e084403b06c250a0d00073301040609000106008108000a01010a1501028d0200000406028c04020b0009010100040601ef0401000000000187020000050601860402000000001a00
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block90 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨23,2,false⟩,⟨37,2,true⟩,⟨47,1,false⟩,⟨53,1,false⟩],201,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 175 0x2101e40d1a792601ec01a0290d1302d845010e1300051701029504b80101da01dd01d14837421502010c12000646010600810300061a0103a1020005080103a004020400197b01eb040100002b02e21c4d1d0102b901833958120006140101850501b5018c01a6161a2301010a00001100104201df040100007d434f01bb029717010108000000572901d86c019d2310680c010a20000a010105040105060903000c010100050602b9040100000900
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block91 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨47,1,false⟩,⟨53,1,false⟩],201,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 242 0x5063df3041eff0900051e011ef9040304000532018005060300081e0123c10411e1050005440111e0040300000506050600800c000801a601128f040104000646010f0100064a010ff602000c01a2010ddd02000535010ddc0406f1020100050606ee04040000050601b101932d02cc0a03bb0183018512070a2300052601073501f70100062401f6040200000289039c01c73f01a801d8263b081300052601051101ad0100061101ac01000834010485020300050a018404020300060c0104910401000000000800050d01ed0401000003bf0700061501be040203000901010003a5020000050603a4040200000e00
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block92 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨47,1,false⟩,⟨53,1,false⟩],201,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 231 0x6600101cf01810189090f02f5028556029e030a1100054a01000001070400063c01089b0200057301089a04020000039d018701ca01f3155323170e010a00000003e1042623386b01f401f02a2400096f01010600810400086b01078504010000797401890701f060437d055c12000649014e01913801e8029307060108000d000e6d010681020300050e018004020000010700810000040606bf0401000001c8085a1946019a01b8250a070a21000b0101052301cd040100000418697629050b20304816030c120009140105850200000406058404020b000d010100040604bd040100000900
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block93 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨47,1,false⟩,⟨53,1,false⟩],55,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block92 (.cons rankNineBridge3FiveOnlycomponent_37Block91 (.cons rankNineBridge3FiveOnlycomponent_37Block90 (.nil))))
      15 80 0x6b5901ba01b5091501a61f36010a0e000929010c3f010833016b01d0242101e564018c03080c00130101052301db040100000506050609000506090e000c01010001c9020000050601c8040200000e00
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block94 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩],49,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block52 (.cons rankNineBridge3FiveOnlycomponent_37Block51 (.cons rankNineBridge3FiveOnlycomponent_37Block46 (.cons rankNineBridge3FiveOnlycomponent_37Block45 (.cons rankNineBridge3FiveOnlycomponent_37Block41 (.cons rankNineBridge3FiveOnlycomponent_37Block40 (.nil)))))))
      19 183 0x1940d0201c75a1523290f1001b40e000512016301fb02552514210f18019024250c0000001d03842a2c0830250183181d00054001226e241806030350053b3f714c18060302021213000b2a0101813901d101d85701e805028e34030a00000076370f04520803f23c0c010a1f000e01010504010506090004000c3f010506018b04010600062d01670201c701cc014b313106056502441917181004020230035d04140a060402010101140561020527000b0101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block95 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨23,1,true⟩,⟨37,2,true⟩,⟨43,2,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 169 0x506008005060800730202ae7f02c401cd0b1a042404030a0571020300003f038641586e02bd0601a234030a0000000c018501c501a9120601833945240b2506010e00000045000e6501750201000400050401050608000b03e8019a7601930d291906e2520a0000000017000504010506090000007102019c7b6c0d018a0540019023190c010c056d0202b00e032601e7010f6c20050a056b020500000108008132000d0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_37Block96 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨23,2,false⟩,⟨37,2,true⟩,⟨43,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 252 0x5af81cd012183058d060400890d00097d018d0100064b018c04020300063401053d01850401000049460399363311019305882401ea36010c00000002048c01d60b01a810029c0301010a00290006019d01062201018302000005060182040200004093c0fdf70104b0f016a0180006019b010d7c01060080050608000185023402cd018969019f451a019944050a050183020300000f01de01b203972a01e503c852580a0a0000000687049c3245019302d31a02dc08030a0000006135018601d50602c7037f018c3901b4250c58000b17017f02010000010800817d02010c000b01010005afb0eedd0101d2e79b0191f506040089000000001600
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block97 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨23,2,false⟩,⟨37,2,true⟩,⟨43,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 290 0x199023101f8038f7c03bd656c0c01b21406010c0501970203001a000601bc010700810193020100000180585b35180601eb01cb2506416c01cc0a010210000000048d0901b702971523541c14050a00000006244102811f6c03b06c0801b80184010c000000004700085f018b021d7302940a01d10189766806030a05018902030016000b680101890200063d01000000005eb0e587010cb1cc25b40e001001870106e801f406069c210297490102a0010a1000076b010195020100050005040104060800018f06000629018e040200052101040609000406090001080081000000001000050d018704010000018502000004060184040200007f91bfa1010993fb20950604008903e3f48ffbb70101d2cb8f019aa10604008932000d0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block98 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨37,2,true⟩,⟨43,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 277 0x801e6017b020100007702010000750204ce0b670191400f01b004f10805021b000c71017d01000c7301790247474e446902de16300a030d0005019001730201e8019a115f3503451f1c0d6c2301010e05710201a40a3734018408385c4801ae1e0d0c0504000002a2124b01aa36019801de0299120139000a770171020103000e019e017902010000050008430175027b019430181004393d08463030301810040201010114050200006f02093a01c43c3502a02f0118190a05022d0005010107240100800406080004060800341d3001ff305501da3924250a1700050801090100052d01040671040100001a019701960c06127e03450181331e06010e00000032646d73244c018c5c7c010a2800140101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block99 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨43,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block98 (.cons rankNineBridge3FiveOnlycomponent_37Block97 (.nil)))
      11 337 0x40602950195008255ad870124f405b2100007500106028101910082049fc6fd015daf08ca1000061e010fddd69f0153c5088f060400893ba1a3a7bd010cb39f23b118000d6c01c1018400820d8ed0d10131f806a30e00061e0104a3acbb012cd705f80604008925b39dfda10106d0ff19f0180008330102c3f0f901718309b80604008904fdc491fb0110e3b92994180006130102ddd9c6ab01029d9ad901a9dc0d00085701056c019f02018401e103d1315f038c541801b42202010c05019d02031900053d010001970201ae04a60c017101a801a36c028a2e0c010c0501950203000001930201000002eb95a50124ef05da2c000e5e010406008004060807000611019b01000611019a010005110107008101930500060d019204020000018f0200000406018e0402000014d6b58fa3011ba004f3060400890e9df3dc950104f2ee17c3060400892f00130101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block100 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨23,2,false⟩,⟨37,2,true⟩,⟨43,1,false⟩,⟨97,1,false⟩],179,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 289 0x501a201b101000501c301d8018203f501f002f002bc537701f20f000571013806d91501aa303102e801c701e602b60411000501d20104f703aa03a402df0187120405080e000957011704bc6b0186028903b0018104cf18011000053001f8018b048601d510040404c05f6102e81601020e14000725010bd403dc02805e432802b503d801b249100005018f0104010005018f0104008103000d2101950401000004e1791c66790b08c101c118010a13000e72019104010000018d02ba019401e04b5701a103aa06010a0000000902f901a3312f600380028b14020a000000457a0f1501d801c10183793401df24010c3c0009250106bb2a019f650702c42e1b018f6d0a000000010800810000010700811c000d01010004060287040100000900
      (by decide) ⟨89, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block101 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨43,1,false⟩,⟨97,1,false⟩],121,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block100 (.nil))
      10 306 0x3103bb0302a3311b039901900c02880c1000057b01431d05eb041702ad1401a002e4050a0000001002ae029b01a901a0012701b16c02be01060c00000003de01be0186093002c401f1540836000b01ce01039203801c36720289038a190b020a000000029801ef7677610b02a20b048f252000057901c402c322029b019e01d4452b01e33303010c12000a018e010300810000000007000501a501c5040100001160019301b67c0a1104821514041300054c012a2d1601967902c5019a010800000001d001815501e60182029c5a3a48011e000a3f0164465134181a2f01e97c01930a00000001e3018b0401aa16019010237b2a18010c00000001ed01e27202b40901ac02cb0191028b3a0a360009010106060100000107008104060909000e01010001b3020000040601b2040200000e00
      (by decide) ⟨60, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block102 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨43,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 221 0x3bc01d503dd01c302c803c928731d0f0007018d010107008100000600090c019901000a2c01018d04010000019a01fd294a02b21e0403081200071501080b0171040103000501010504010506090001181c5a244902c003170e0a0000006901ff203c1902018d420190070a0000006e1214446b49161b01cb2e000510016001992201bb17171819010b000f560115029b6304018001b75327080c00073d017f0a02d140240c2f796b013601f43e1101011000000001c76201b9018a0601dc3f02806a040a0000000c03f624657d02b1350202010a36001a0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block103 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨43,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block102 (.cons rankNineBridge3FiveOnlycomponent_37Block101 (.nil)))
      14 192 0x28801de4101e3018501ca02d061462204010c001400080601010700810400095b01a904010000018d0283503b0b0d02e001dc04120005670121019b01fb457601e44d3001b4180c0f00056701562b01b40901c802e42e120b020a0e000b0f01010800810400126301019b0401000068550501e003a501060f00053701067a6e02e502c003185424010a000000237d01f546596e01c20290019a475b010c00000001c7019605d902ef01830a02010832001a0101000406790401000000000a00
      (by decide) ⟨49, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_37Block104 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨43,1,false⟩,⟨89,1,false⟩],95,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 349 0x1c601837967029f390e190c010d00051301e802bc43066d01d50d0d019e03d30a0000000282511902e75b5101ef019402a001840c010c250009018801038a01ce4d30214305c406060c0005110104ef2803ab2101a63b6d66360c000650010800810300095c01b30202000501a101b2040200001802a8374a04486403c4060e040113000501a1018003c206018676019124236c5214070c00000003ba381c5e070e028d01bc041f0005100101fd01a2536c474b400501010c000c420101c301cb02a7140189018603cb72010c0a000000081b2d607d50028a02f11801200008160102853a07038502bb753b02f5246d0a0f000e010107450101a3040100000f01ed410201941e2a093f483c0d0c00000001b2181004081734251c0190481403020e29000517010000000014633801ec3401a401b22708100005130105060506090005060900010700810e00110101007f02000005067e040200000c00
      (by decide) ⟨47, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block105 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨23,1,true⟩,⟨37,2,true⟩,⟨43,1,false⟩,⟨89,1,false⟩],213,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 201 0x3a10926039002770190048f4801fc24010c00000001c202d401fe6202d901ca01cd0804010a2600090a01060101053c01fb04010000069e0901a54a0386018d3e3c0b020a000000452105e3354201db0405e112010a2500060101054901054d01f10100064d01f00100054d01f102e41801f1523d019001b0023f0a00000035018101af2a038b206b01d8019c3c42070c24000601010504010406090001070081080008230101df020000040601de0402000002be04aa1d01f501bc4c02b801081b000e0101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block106 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨43,1,false⟩,⟨89,1,false⟩],137,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 285 0x7e27e66039802fe4c44018a04030e000d01d801c902020005018401c8040200000e19466504ff48482d124904050c0000002102db49244f02e26b3d2f21000501bc01038f64100435017a1460065a019513191000056d01ef2a06360199561f6c01b4250c000c7d01032304970f028606049c01b2170f48250c000000010800811800056101070081030007010109018d0101b50401000004060800080183015501cb3c080478030e071137014701910e00000001854401a70601e16f18190800000001d303860f34029a1c4001a22a0d0a32000b500101f401a75a20046501bb4801d8010a0000007b7837205f04f90c07081c00092901079501cf02f2135004883602bd5a030c040c120006010105040104060903000c0101000100
      (by decide) ⟨68, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block107 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨43,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block104 (.cons rankNineBridge3FiveOnlycomponent_37Block106 (.cons rankNineBridge3FiveOnlycomponent_37Block105 (.nil))))
      17 218 0x60401008002000618010d1601f3010006160104060200080101056801eb04010000040600802601162e028d02a0019802f303020a18000643019501b45401811508019a01c03b25029f0211000670017d02844d01a148100402a41101af605601b21403021016000601010f710102db0200051b0102da0402000000000800050f01d50401000000000189020000040601880402000073020000050672040200004a65174a2f24051f6b190c010c2c0005140103c65c01c02946018b01ef1209010a0f0006010105040105060903000e0101005f020100000600
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block108 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨43,1,false⟩,⟨83,1,false⟩],103,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 258 0x230190018c03ae0401cc1c5e018e02c4601100056c01069c01b55a01c3133101fd176c370a0000000108008116000801810109019301cf0401000001ef31019001900b1c0181039908000000764432475f4815030601de07656c01b4180a0102122b000729011903b46c4a6e024301d702c4164a0d0c0000002602842160018b018d01c3485809210008170109c70281038f029902a011363b020d0a1000070101080601010700810400100101055b01bb040100001e019b100a16018d0703d51000062d017c01b11201da6401c27502af28010a0000000013000504010506090004c42b0903f9250403b00108100014010100018d0200000506018c040200000e00
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block109 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨23,2,false⟩,⟨37,2,true⟩,⟨43,1,false⟩,⟨83,1,false⟩],153,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 258 0x2ab068b372a03c401e66001c0424f0a100008018e01fb01000601fb01fa040200002501c63602d5785e17058f7901f7361400050195012502d10f6c7a018702ac02db01900e000512011b05803166029702c4019579360d000512015401f74f03c0190101c601c010010a0010000a01850107d9432301ae02b908019201a203b06c01a228029c010e00000003a00a0293019c336d03a0010827000601010549010b4b01ef0100054b01ca1a4a03b74e4004ce1c01981d07010c000000200801dd39018b2301940d100403846001c05f01011029000912010900010704000a1601051b01dd040100000108008109000901010001d5020000040601d4040200000e00
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block110 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨43,1,false⟩,⟨83,1,false⟩],257,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 257 0x8040109150191020200051001900402000005000616010508018104010000040604060080040600800010000d250103df040100000e038203ac41702024040384049701e5010c0019000d2501bb0401000002b70700062901b60100062901010802000a3f01051101a9040100000103008102990b000631019804020300074501ce2a01de06491202f002eb23020d00062d010107008100000600072f018f0100062f018e04020000360c04a5018b06018204a90a18030a00001600072a01010800810400063701028b0200000406028a040200007703e72a792e01ee01f301080000000406090003b0102c0655444501904827692b1c020e3100120101000100
      (by decide) ⟨128, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block111 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨43,1,false⟩,⟨83,1,false⟩],103,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block108 (.nil))
      13 166 0x4b204d0195028777040108000000240c01e557196c01cc060619000511017c4f02be0a02a62c3a01ae0c010a0e00060101066d018369021501bd43482401b42301010c0f00072201050609000506090001080081000d0013590105067d040100004c39373f0a0345019048010a00000033301a10571d2507081f000727012e3f5409019019019b25080b00051501019c018d1b7d2720173301a22412010c1000120101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_37Block112 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨43,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block107 (.cons rankNineBridge3FiveOnlycomponent_37Block103 (.cons rankNineBridge3FiveOnlycomponent_37Block99 (.cons rankNineBridge3FiveOnlycomponent_37Block96 (.cons rankNineBridge3FiveOnlycomponent_37Block95 (.nil))))))
      17 120 0x6f0202ac4c01ad0186214a01fc2301010a050213000a740101cf30019301ed3801d7300d0800000001b201a1065e7a233201833e530a1e00122d01050600800400083801560a1e01292c6d01d801c60f03010c0f00090c016b020103000c1c01010800816b02010008000504010506080300140101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block113 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨43,1,false⟩,⟨79,1,false⟩],109,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 297 0x5065601bf02ed180a04e1030208000000018846667c2901980101ee019001cc30252200080197011101e50f01ab6e01df03986c1801c06c600b020e000000018002f06101da7001ae0201082400086c0108008103000d7e01ed0401000006a701a80274711e028f01d101e41300052301021001b202c301ba0e01d06030190a0000000b221b23019401cc059d0e0a010a20000540010718018c4f03dd3702b60e01cc06030201010f000754010908010107008104000979010e7301d3040100005b6501ae01bd28433d2e01956606010c00000001f401a0054205193f3a01b30190018c050c2a0007160102e12b01ae4a473a03ec02fa06010a000011000b230101a7020300051e01a604020000050600080005040105060903000a01010005060199040100000900
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block114 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨37,2,true⟩,⟨43,1,false⟩,⟨79,1,false⟩],169,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 200 0x39b1d2a1804042b01f92721390f6c2301011000000001071800061d016404995a0c01ce0d01db6c6c356d3501010e12000b1e01038b01bc3f706a394c01be049d0d0009018c010108008104000c018101040601b904010000216975120401c430414f1200051201028f284f2c3602b301900198360d00052f0105700a060b303d5c018701880198010c10000b3c01059101b602b401831e01a10e1601d80f000520012601e17d560505be48010800000002bb018730019502cb70713708010a1d00160101000100
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block115 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨23,1,true⟩,⟨37,2,true⟩,⟨43,1,false⟩,⟨79,1,false⟩],305,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 242 0x406008003825d018201933701c211010408b913000e01a001038502000601a001051301fd04010300095e01eb0100060801ea040200065601a4520e02c502ef094102dd1a010d00065d01018e05b30c20045803049102bc1403020c00000008a301c804e51701de01a002eb01a1350218010c280013018a0102c3020300052301c2040200002601bc03c002d901a8180e02860b020a15000b5a01040602bf0401000004066201c25c01843c44018502f808170005140162028201bc041d6e4d01a801bd040a0f000524015101d001e82702a0513e49029b291e0501010e0000003f33049303aa0319061f001c0101000100
      (by decide) ⟨152, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block116 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨43,1,false⟩,⟨79,1,false⟩],109,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block114 (.cons rankNineBridge3FiveOnlycomponent_37Block115 (.nil)))
      13 175 0x802010406008004000a550105a30200050f0105a20200060f0102b1020300050a01b004020300073e01a704010300056301aa02f201b45501d070019c02ae01010a1000063d01f90387067a1903e501e4050800000e00115701029704010400063d0103cd01d503b901c202872426030d000626010107008104000d2a01ff040100003904cf17580386573c010810000712010901000701010b0e01f30401030007010100040601a9040100000900
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block117 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨43,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block116 (.cons rankNineBridge3FiveOnlycomponent_37Block113 (.nil)))
      14 158 0x5060200084e011e01b0302e27080870482401d7020c000000080191243f02883c028d018c0183250a2200057a01061201213601d002a803fe325e13080c000818010700810300145901018902000005060188040200003f4a254718084c1b090321018f01010e0000000b1001ec0601a3520725080000007719136466133004018c010a3a000c010105040105060903000e01010005066d040100000800
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block118 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨43,1,false⟩,⟨73,2,true⟩],125,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 252 0x5060080197e7001af06933f029e761e070a0000005d04a94c01d301d702861a01890601018a0727000801cc015e2b03b9019c028b03842c01080d000f01b8010506029b0401000001ef02d30c067f6c596859018345018111020e1b000a2901d1020000050601d0040200004e0199532601a71002813302940d0a1b000e7101bb0247010180030f7f1c0501fe01b202250c050200000000153c01e601fe066c645001f52c25000c6201103e03cc43043d4c1b018a01ba019c0501010e1300051701733203af01892a019301ba755a02d006010c00000000160011290101a30201040006140120670d2b01c2019f01b4260c070a0e00100101000100
      (by decide) ⟨62, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block119 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨43,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block118 (.nil))
      17 209 0x401000704010501000a19010a2501081d01085b0103e1020005080103e00403000501b1010080040600801602b87b02ea032103aa019601906c15101700062c0102c503e3021e7b4502af029208070a0f000518015303a2018b6d6a01da01830d02a0018f010112000b4d010d430102d902000643010601ad0201b00474120602a00190019001894f4701011017000717013003a207150e0e130487028e042c070c1000090101051301ef040103000701010001d5020000040601d40402000000007d0201001400050401050608000400
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_37Block120 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨23,1,true⟩,⟨37,2,true⟩,⟨43,1,false⟩,⟨71,1,false⟩],195,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 159 0x3e101b546270702b42a36010c0005130103b346018c01db01a1545403e1360e00050189010b0e05b70201cb01b501d0100190110f000b760105040105060900010600810009000f5e0101d9020000050601d80402000001ed26772101ca264029013c0c010c000000206a019d45127731190829000726012601843101a82401b528019716270a0000000f3002c13e6101bf0a0e0a010a1f000e0101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block121 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨43,1,false⟩,⟨71,1,false⟩],129,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 168 0x2843109028b02921801d401c002b24830070c13000716016502a61a1e01b602e57501a20c070a0f000e3e01b90100063e01b80402000026028453247a100601ce0285234a010c0000003b018402b301f0187a2402c103250011550101a9020000050601a80402000001790b020d018102652b01910a000000630a06180281210301082700071f0105060506090005060900175702e10e019201a2300204010a1800120101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block122 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨37,2,true⟩,⟨43,1,true⟩,⟨71,1,false⟩],223,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 102 0x1b501ff2c360254029201b423020a0f0005120101a14f01960601c32203eb010c000611015e03923302d9091f018c25080c000801010b210101e7040100000301ac0c01910c021301e12a6a02250c000000001a00100c0105040104060903000a0101000100
      (by decide) ⟨111, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block123 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨23,2,false⟩,⟨37,2,true⟩,⟨43,1,false⟩,⟨71,1,false⟩],223,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 263 0x4060080040005018201850d48018a01b41701927c1206e30a000000522704a02f01aa03973f456c2010010c22000742013601d702ac029c02750d01a0019001de01c60d0c1400061e019e451a3d536c180802020195018b01907801a8018c04011218000509010106008104000d4201cd0100064201cc040200053a01008001e5018803820801d501b001bd01c11100061201192b02fd0181018605bc6001080d000a01010623018f0202000540018e04020000019a01d103c801e801e602ad651e06010a160005180103eb1e01020101e33f0190137d1c01f80c010e1300090101080c01038f04010005000d080104060903000e01010002f3020000040602f2040200000e00
      (by decide) ⟨111, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block124 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨43,1,false⟩,⟨71,1,false⟩],223,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 149 0x82d01668f0200052f01668e04339302010004063387040400001000080401061d010a3e0105e10200061901e00100084101040601030081000005830a00052801058204020000029b07021a019208059a2808010a0015000d3401cf0100061d01ce040200051501008000000400050d01cf0401000004bd0700061701bc040203000b010100049302000004060492040200000e00
      (by decide) ⟨111, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block125 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨43,1,false⟩,⟨71,1,false⟩],129,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block121 (.cons rankNineBridge3FiveOnlycomponent_37Block120 (.nil)))
      13 172 0x50401060080059e019d2401ef2e3a1c019c363623020c001500050197010600810300095301e50100061301e4040200050b010080000002bf0600064001be04020000038002d51c026e01cd1f6b029e1b04010c0000000108008100006c01c1183275029c7c02a058090a2d000b260102b9020300052901b804020000048e534f01b2018002a301fc0108130012010100050602ab04010000000001c3020000050601c20402000000001a00
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block126 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨43,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block125 (.cons rankNineBridge3FiveOnlycomponent_37Block124 (.cons rankNineBridge3FiveOnlycomponent_37Block123 (.cons rankNineBridge3FiveOnlycomponent_37Block122 (.nil)))))
      16 181 0x7d018c0602a63a01a23604f41501c314010c1200097401028902cd01a94801a8038601c6370e0010720102890200050184010288040200002b02ab30594701e2018a69019a0836010c00000002ab6c3610140c061001c855176c2f4f2435010112000000019601dd038810018401844e0e04010a42000b240109005902bf7701812d01cc02bd08080f00110101051301fb04010000050006110101df020000040601de04020b000501010005060181040100000900
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block127 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨23,1,true⟩,⟨37,2,true⟩,⟨43,1,false⟩,⟨61,1,false⟩],349,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 154 0x5060080000003e10800061b01e0040200000500051101c50401030006410103ab0200060d01aa0402000003950200000506039404020000018c53029501a801b4019b452725130a00000060029a08019a4d104a3f01903132000e4401050602ff0401000001931a01be043e01bb463f021400072101236501953d37317901a8080b000511015b4e081a1b2901fa1018010a0c00120101000100
      (by decide) ⟨174, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_37Block128 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨43,1,false⟩,⟨61,1,false⟩],183,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 239 0x3802cb51018901d802be018510556001a2370c13000658018b440303c24901ab02dd01d9360d000713011602f95e02e3013c7e018076010a0e0014018d01d901000501b0018301a15701ba3802fb015e320c00054a01010800810400072301bd0100062301bc040200002c018c01a124621c01d301ef1114130008650102a5020300054101a404020000404f1b018a172d01d52b06010a120005290109004102c22a6c1806034a4901c401e90201010e14000801010d2301028f040100001501890190018138018b01c40410010a16000b1f01050601c90401000001927e590601d42201d5040814000e0101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block129 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨37,2,true⟩,⟨43,1,false⟩,⟨61,1,false⟩],447,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 275 0x406008001b303d14a019501884701943d530288181500057b0102da60621801d8018a01e0632901920190019113000c6401056701b304010000032303db019602e70294100108000000420387582418080202bb7716122048018e0201102900072b013701ce028b1d01a02003c36001bc050a00000001f7590280040a4c02e620284801900123000c0183010593020005280105920402000003ed5102325c57018101d406010a0000000018000a2501c90100062501c8040200002301d2063202f34a43563909060113000a340104b10200050f0104b004020400052701fb0100062701fa0402000002e3302a4221733c02cc481c2c490c000000170008130103e9020000040603e804020b00070101000100
      (by decide) ⟨223, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block130 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨43,1,false⟩,⟨61,1,false⟩],63,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block128 (.cons rankNineBridge3FiveOnlycomponent_37Block127 (.cons rankNineBridge3FiveOnlycomponent_37Block129 (.nil))))
      14 226 0x601010633012f890417cb050005480117c40403040006190108150120dd020005080120dc040300051d010080000000000406169b04010c000a6f0112950200051b01129404098b0201000406098a04040e0006210103bf020000040603be09000c23010e4a010ec902000508010ec804020400092f01806c018a01ae081d230290015f019001f0310c0014000e350109e1040100000506008005060c000a1f0108b70401000007f7020900051201f60100082101061b01050607ab04010000000002dd0c0005110102dc040204000501010001b7020000050601b6040200000e00
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block131 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨23,2,false⟩,⟨37,2,true⟩,⟨43,1,false⟩,⟨59,1,false⟩],203,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 269 0x2b01b402cf01ea01ab029801bb01e30810000519014702e403aa0401da01a2363d72040a1301e0010e1400051a0112039a752d240c040f01cb564c3601d101a93601101500063d0104008103000a4b0103ad0200054e0103ac040200000e01ff0c4a01b23c0288462901b20a00000024423001e33005c1062100071901018d02150201fa01b401905e320d0182021100085001077e01ff0100067e01fe0402000001d20e621c01c1122303937d11021300052601029a018e283f0901ad01db54763302020c000000362503060192690f5157018f01010c23000b2601090003800183019f307302ed706f50020a1100110101051101dd040103000501010002bf020000050602be040200000e00
      (by decide) ⟨101, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block132 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨23,1,true⟩,⟨37,2,true⟩,⟨43,1,false⟩,⟨59,1,false⟩],431,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 204 0x506008001af2401936301b1547e048a01a63248010c0000007701ed01cd062d4701890803d002c840090c2b000716014b01fa0601d61f03b03d530398190a000011000d0188010593040100000106008104db0c00062801da0402000002a015018201892d01ec023501f0010a15000b540104ad0200060d01ac04020000048d0200000506048c04021000093601e9040100001609205101b47b03e91404010a0000001331241806030c01cf1f01b9470736090301100000002b00080e01050603c904010600070101000100
      (by decide) ⟨215, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block133 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨43,1,false⟩,⟨59,1,false⟩],203,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block131 (.nil))
      15 138 0xc0c010000000300050401050609002b310e1633177f02b06d6d0f00064a010b30019a68018101b6018b0b0007690142560a01bd0a2b6409065204b0010c00000001bb252b01a2392b1f0192018e02a10a00000003af1e1801907c144701913e0b0a33000c01010d250101e3020000050601e2040200000184019c7e1f065429010818000c0101000100
      (by decide) ⟨101, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block134 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨43,1,false⟩,⟨59,1,false⟩],203,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 246 0x6080100800200072c01ed0401030005028401065f0445353d080202c76b034501b424010e000014000f01bc0108830401000004060900051d02020201a377060191018b04180009019301095401db0100065401da040200007a2f56018501d704c247430611000511013220029017019e0d03de5e02010a0e0007200102a12801831301ad04aa01860a080e00074b0101070081040008380106b5020005450106b40402000001831d019d018711131d03ab0185110a00000001b81e0b018717241b04ed2a0903010c29000b0101050d01c504010000059b0700051701059a040204000b01010004cf020000040604ce040200000e00
      (by decide) ⟨101, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block135 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨43,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block130 (.cons rankNineBridge3FiveOnlycomponent_37Block126 (.cons rankNineBridge3FiveOnlycomponent_37Block119 (.cons rankNineBridge3FiveOnlycomponent_37Block117 (.cons rankNineBridge3FiveOnlycomponent_37Block112 (.cons rankNineBridge3FiveOnlycomponent_37Block111 (.cons rankNineBridge3FiveOnlycomponent_37Block109 (.cons rankNineBridge3FiveOnlycomponent_37Block110 (.nil)))))))))
      23 181 0x506000004060281040100000d01cb01e303442502e85b1b1a48010c0000005c01d20702d62f6d01d1070800000002aa02a70603a058142a2d03130a3c0009250102be124201e962640c039a1c6c6c018f4305010110000000010800811c000f3701a704010000141d0d02a124019c1801080000000b04933e0190283201bb1e081f00153c010406019904010000000067020b45015539345519080565020f344334050a0918144d0a056102052700150101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_37Block136 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨43,1,false⟩,⟨53,1,false⟩],327,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 277 0x50614af0401000005063b2f01be06137d2429018b01a80c010c001d000a01a7010bf90200050d010bf8040200000aed0800061301ec040203000867010ad50200053c010ad4040200000f02cf03e901a72003990e0a080000000801a6782a1201a90b313f206602a402010e280007300101070081000009b1020900051b01b004020000019e14551b134276019a02a0310a00001500067801091e0108010006430108c804020400071001cd0100066501083501069904010000571b1318535d42040192484801d848010e000000010800810000000003c9022500050c01c804020004000720010389040100003c038b7801870f1e0c0903010a1300050801090100050b01050602ef04010600070101000100
      (by decide) ⟨163, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block137 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨43,1,false⟩],49,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block135 (.cons rankNineBridge3FiveOnlycomponent_37Block134 (.cons rankNineBridge3FiveOnlycomponent_37Block133 (.cons rankNineBridge3FiveOnlycomponent_37Block132 (.cons rankNineBridge3FiveOnlycomponent_37Block136 (.nil))))))
      21 303 0x84f010801a201539d0200054801539c0429d50500056c0129ce0404000001884101cb327c0e019601c0480f05050c17000601b801b602884a10040201f25e091b6e4818010e11000923011a9f0200050f011a9e0200060f0119cf020005150119ce040204000b019401d1010006019401d00408e9040005360108e80404040006400102c70200051b0102c60402000006000e230121910200055e0121900410d1050005700110c80404000005060080050600800e0008500114c7040100006303e0100402019b57505f41784f29010e1700065701bd504e2d01f001cf091602010a000e000c170111e30200052b0111e20402000006000a3a0105060f890407c7020100050607c404030000000003af160005110103ae020008110101cb020000050601ca04020b00090101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block138 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨23,2,false⟩,⟨37,2,true⟩,⟨41,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 359 0x50604b202922803b503ac12028902020111000b029a01ab0201af01e8314a02b550240580501b01010c050200003fb1c2950122a505ad0604008924000c01be0101ee058706028f3501d92d0d2f0201a26c30070e00000006953773534702a02b35267624010c000000016b051f0c02a02a3a01d53501a216142a4d021000000001de0d01c401e80403b4018b7001b1010a000053000a018d0108008100000500050d01a704010000019f07000611019e04020300067e01019b0200000506019a0402000001c785b8a4f9011ae904ee0604008933c099edc70104e8f717ab270010760105530180050608001f1f01a3018a0c0f3002c1036d0a00000001a201fb4a01b7039801a201cb4516030a2700050101050e019d01000514010400810000000001070081000001950201000001910201000005060000000005c38fb5ad010ab3a322a4060400892e000b01010002fbe180c70101dd8bbc0195b706040089000000001600
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block139 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨41,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 234 0x7901000c01a601750201a72d041b20481808046c232501fa010101100571024d3602019101ce56640308050400000299018401da120701f555034a0c4503e501010e000000019e02b702bc0c01d8302c02d401d8010a00005100083d0109390102801c28029e125313610c010a05020f000a5f01079801ce1001b601d64f21181b05a301d8010c1300054201050609000000710201000a000504010506080001cf311b02bb01f006060e00050d010a0f0b63018e77240108000000041401bf160a5a1101af01bc050a001c000a1d016d02300183600b019c18590602010a056b02031300090101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block140 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨37,2,true⟩,⟨41,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 161 0x18b023b30771c2a01ab2e1a018e030a050189020300001700085b010185023301947f18087c01b20832190a0501830203000001c755253b183c487003ca070a00000067048002c531152d06010832000911017f020200053f010101000e28010080040608000406080003cb5e1b09251f4602c74b6903010c19000901010615010181040100007d02000004067c040200000000040679040118000d0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block141 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨23,2,false⟩,⟨37,2,true⟩,⟨41,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 190 0x5f3810018b01cb02d602a001080d0007250101b302010005000504010406080003a2018d51276902a0019201fa1e070a1400106b01a90401000004060406090a000a57019f040100004b01a503f80c03d501b51501da060501010c000000019301814401c11e03dd1403d4090a0a2a00071b010d075d049e0601a97d01900190692701840c010e00000017000c33010406019b0401000017d9f5d30109cd9020f8060400892ca2b0bf950101dcee80019dfd0604008927000b0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block142 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨23,2,false⟩,⟨37,2,true⟩,⟨41,2,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 226 0x4060104008101c30202e1440440019b2568038c1f4904010c0501c1020695246a01e701b85c7f700c010a0501bf2e00052401b702048803c502e110495c060501b502018d3302b9701a07de1201080501b30205000001b10202ab018201c866247e7f03f76c010a0501ad0203000005c288cd0128c705fd4500086c010818010080040608050007260101070200062001050e01bb0100050e010700810300051701af0401000001080081090006300101ab020000040601aa0402000004d8e1d08b011dfd05920604008903ede6908d0105b1c118d6060400892a000d0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block143 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨37,2,true⟩,⟨41,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block140 (.nil))
      11 163 0x40600800400056501910201000002a1029f01bc0380244b01c61101010a1500055b010900010800810000018902010000018702039c3d687c5f275124200301010c05018302030000040600800406082d00080101083c0193020100040005040104060800018d0600062e018c040200000500052401850401000001e002ae75636c3c3001d4251536010c150007120101830200000406018204020b000f0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_37Block144 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨41,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block143 (.cons rankNineBridge3FiveOnlycomponent_37Block142 (.cons rankNineBridge3FiveOnlycomponent_37Block141 (.nil))))
      15 172 0x1b90201db7f02eb4103ad1a01a901831e0402010c050200000406081c00064301af0233018002f101b41a780e0b080501ad11000529010800810300064a0101a50201a277480b2510047501af3e0a48781402010101120501a3020300000107008101a10247039f02040802a025160d48781404010e05019d0203000004060187020144000a260104060080040608000185026e1701f901fd03971329190805018302031c001b0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block145 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨41,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block139 (.cons rankNineBridge3FiveOnlycomponent_37Block138 (.nil)))
      11 161 0x50600800506080002933e0c019a6704a707039702110a00000003a32c02936c029f01910201d64801910a2b00091b01018302010000010800817d020100007b020112000c450103acc090f9017c83a76ff60b000647017f0201000400050401050608007b020100007502010000730204b5015f5f01d5295e3108057102030000000023000819015cb2afa8a10127dd87e605ccd3060400891100070101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block146 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨41,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 251 0x4921604f702f60d7e028b01a406010f000501f001060a010501ad01010700810400073f01bb0100064d01ba0402000004dc48160206793210018f6c687001b11b0c0110000000222e02c302b710040402a0029d03018e2e04010e3000080e0108008103000a4b0101a902030005019e01a80402000067019901a60471670183121f090d0f0c000000380480037201fd72402508000000351224180601a9351c7b271a0184060302021039000d5701050609000506090002b101fa122101a93e0a018c0401910a0000005802be01ee018f5d029b5b0c05020a0000006f01a502b61e02a4380864018f4a0a3c001801010005060181040100000900
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block147 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨23,2,false⟩,⟨37,2,true⟩,⟨41,1,false⟩,⟨97,1,false⟩],141,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 226 0x640401ff7c2602a90185680402c0040f0005280104d602e50c018c4901bb02e03005020a00000002884901bf028302ad03990a4725232200066d0101da05b301fb01a537080285217b070a10000c5c0104008103000c018a0105019701d30401000001b1018401d4654401d701a50316030a00000003ae01a11c01b101d8600c010800000007a0038101e21e3e4f1202b904a10501010c000000003e000f34010406090002876901b601d901a2029501880c5a070a00000041038e4b1503d879277014050a25000a140107008103000f01010001bd020000040601bc040200000e00
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block148 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨23,1,true⟩,⟨37,2,true⟩,⟨41,1,false⟩,⟨97,1,false⟩],223,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 358 0x2f103be01ea4804d301b81b4802a0010a1100070192015c03a402b83d01bf180803b5018f1701c102a0460101011018000d02cb01028d02000501d401028c0402000001d601cf0102a617019e03ae02950c15000502a00101d81f1723010c4e2d01cf021101c501d041018d0c04010101141a000724016f03d94a01fa285c54484b01b1230e000501b201010800810400066f010a0101056e01ff0401000004ef3401987302996916051000056f01b94b02019801cb3a302601d822020321010e1200072c010d01bb29671810040432048e494701af112e010101120000007977792603fd3405533f5a0a0000002800070a01070081030006360101e9020000040601e80402000004f6039c4e5401bd7401b9230800000001eb018d01e4180601be200d018301a679020c3000093a013402a001b336365f02bf0e049a070e0008220104060900040604060900028f03be01820c3601ee01ba02fc06010a1b00160101000100
      (by decide) ⟨111, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block149 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨41,1,false⟩,⟨97,1,false⟩],141,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block147 (.cons rankNineBridge3FiveOnlycomponent_37Block148 (.nil)))
      14 215 0x6750100807d03a34f01b14301d64702a901b7058814050c1500070e010f3f018f0401000001e202cf01bc01dd02b702cf0286035f190a17000620018c03d84b02b8028c01ee1d02bb0e010a1000112601038704010000040600800a00074a010a01010b300102f304010000000001df020000040601de0402000016018a01f701d803602d14102301010c25000801010504010406090002ae0187019e5201e36137028d6c5d69130c000000544202e70c03b60f5d424e01a211020c0000000197431b02e701a466392105c002810a3c001c0101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block150 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨41,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block145 (.cons rankNineBridge3FiveOnlycomponent_37Block144 (.nil)))
      15 253 0x40602b101a300822eb29b0128cd05d4100008400102e8019d0082179491cf0161f608e50f000610011ec1e0af010d80d6249f0a00061901051701f9018f008209c6a6b90136f706ca0e00066701040601e5023d01cf6f0c01a118080402a001d802a02420020102100501e3020193144301cf462602a501f402010a0501df0205000001d30201000001cd0201ad02b945019502c46b01a73125240a0501c70203000004064b89f6d6d301278b069d6100061d010c4e0126d3bdc4a90107a5eb1b920b0008330101bfd89b0176c409d5060400890595b9c1810111cc9a2a93180006130106a5cfe7d10102ab8fc201ade80604008911000b0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block151 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨41,1,false⟩,⟨89,1,false⟩],105,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 201 0x701d901050601115801e10100065801e00402000001e50288147d5f3838214704018c13000501910101ab028623029332234802c5080000000c028d1e3b01af146064603e22605f020e21000a0e0107008103000b7701c70100067701c6040200056f010506090001080081000000000c00055f019f0401000001ed636410187103af010800000003b0018e05254302a50f3f5f040a2100071501246c01d8417d1a370d124c36010c0e000e010105040105060903000a010100019302000005060192040200000e00
      (by decide) ⟨52, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_37Block152 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨23,2,false⟩,⟨37,2,true⟩,⟨41,1,false⟩,⟨89,1,false⟩],161,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 255 0x43106cb01d10199018b03ec01865e018c04010c14000654010400810300095a019304010000602d02c4382102a26b2a01e201c8121400065b018d1c058801952401ce2903ab010d000b0180017305877806065902c501e401a001a50a100006430107008103000e630102850401000001a303be0701cb0602de764801d807651600053a0101b04e02fc02e3605b01812c17020e0008700101b80389020201e1048f6c2e023d0a000000038301ee21023e207434140301010c2100124e01ed040100001b3201ae01b62e4818060601d86c02be03020101101a0006080107260109002710039e4901e2607f5823270a0f0014010100040601e3040100000900
      (by decide) ⟨80, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block153 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨41,1,false⟩,⟨89,1,false⟩],161,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 257 0x8370101c802ca0d01d33b03f104974008010a0011000f2601f504010300071c01e10100081c010718010b6f0104b104010000040600800a00075f01e30401000002dd0700063301dc0100053301ca3f018708244801a301e00285028e1a1606010e1400050901010700810400095601cd0100062e01cc0100055601da5e02c623185506d21108010a0d00070101050f01b304010300052801a70100062801a60402000005a44502019101945501a2024601ac74010c17000a4601a30100064601a204020000018301aa01890c0202936b01d848010a15000516014a027902f32401cc0c0d018301926a250c110012010100029702000004060296040200000e00
      (by decide) ⟨80, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block154 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨41,1,false⟩,⟨89,1,false⟩],105,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block151 (.nil))
      13 178 0x466d4d145b41723508050a0000001a08507002942b1d2401b41e05020c0000001c1001b1760f0e1002fc04012c000c0185010506090300067f0102885c70250122244a018a02030c0000000012000b3501020000050601820402000001890618084c180c26073f3c0804010e0000004e5e49317d01c4340d08020a00002c0008140183281117272101a90407250b0008140101cb0e464e156603ad4b42070a0d0008010105040105060903000e0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block155 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨41,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block154 (.cons rankNineBridge3FiveOnlycomponent_37Block153 (.cons rankNineBridge3FiveOnlycomponent_37Block152 (.nil))))
      14 177 0x1b3035f028e601501af480180590a0000003601c801b03601ad02832c28160464070c2300073701353701b2482418082a01e119487e021024180a010101140000007c0195032e120601923f4f0190019001d842050101103000143b01b10401000004060406090004060900601702a728480a3e01bc01ac6c170706010e210016010100040601a1040100000000690201dd4e032e0801ac3001080567025b240508021f543318010a0565020500002c00
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block156 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨41,1,false⟩,⟨83,1,false⟩],115,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 321 0x29d020300052f019c0402000501c8014d3101e92518084354018d019001902801d42003021016001102b8010291040100006002c201e102c701b804a70f010814000901a801057901f5023b01a60b2501d82b051004042d01ab48019078160102120501f102018201e45d14354f583801a0018807020c0501ef0205000003f7028d6d462f01ea2b3f000501ba0104cc029465500701bd01c702880d0704011100087c012d06028a4f01a303a92b420b0009019201082701ed020200052c01ec0402000001db01e501c9018f0186072302a302d601800a1800083a010700810300096b01b704010000018537682f08021801cf01812808010c000000020d5d6c533d024601ab091a0b0c260007290101ac6a412071340902cd6c01d86c372c0a0e00000001a04e01ab4f02bc02800c0108220018010100050601a5040100000900
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block157 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨23,2,false⟩,⟨37,2,true⟩,⟨41,1,false⟩,⟨83,1,false⟩],185,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 314 0x7dd01fe5403d65c3001a405080d000c7d01e1040100000406040609004843019001b102f51d01b742200103010c1c000601010a019401cb020200054a01ca040200000406353901a05901d701f305cb050800000007363b5938029e194801840c472400054a012d3201d4194a0701b502e702c3020a0f001201d801a5040100003e0f0195250101fb425f02fb6c600d0c0000006502df3157381b4572356117020c000000079a01da018e18283a018902a76c0138000a6b0102c101d84801970101f90601856c010a00000001ba019c01a0314b03bf1d090820000742015101de3d2e6d01fa016b01cd0606010c0000003f161b03d02401d74901900195018b018a0501010e0000003c02b0110180029c3501a701f070093a000c180105ab5739230804174a029f020a0d001801010004060295040100000900
      (by decide) ⟨92, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block158 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨41,1,false⟩,⟨83,1,false⟩],185,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 156 0x80401062e010406008004000a01950107ff0200050d0107fe0402000003f1020900051601f00402030005240180040600000500091e01c504010000010300810900051001970100061001083e0103810401000004060800074c01f90401000005a10802e72f486501af034a019001847823020e0000001751386402af4c6825082600060101050401040609030014010100040602e7040100000900
      (by decide) ⟨92, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block159 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨41,1,false⟩,⟨83,1,false⟩],115,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block158 (.cons rankNineBridge3FiveOnlycomponent_37Block157 (.nil)))
      13 165 0x4019d01e36c01b5018301eb4120050a0000002f02af56361d070b0143019b6c01d86605010110270007490101070081040009018601cf04010000192f0803f0271901861b01ce018f02010c00000001c5265802c401c8546c1e06010a0000003c5e1401942101f904010835000b33010285019b07014801b5281101c101920f000818010902a16102bb2b019e018401d82d01ac0a11001a010100040601b9040100000900
      (by decide) ⟨57, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_37Block160 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨41,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block155 (.cons rankNineBridge3FiveOnlycomponent_37Block150 (.cons rankNineBridge3FiveOnlycomponent_37Block146 (.cons rankNineBridge3FiveOnlycomponent_37Block149 (.nil)))))
      15 107 0x18d0200000406018c0402000001c647019d4c01f103aa1201080000001905953e6436120901f301a2513702de18091512060201011436000f390175020000050674040209000501010504010506090002b30402c41b1625311b153c01f301871b010e17001c0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block161 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨23,2,false⟩,⟨37,2,true⟩,⟨41,1,false⟩,⟨79,1,false⟩],185,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 188 0x506050603a40804292c01cb0190325e3101455f1b2e021018001201b001c7040100000506101701ed09059001d34c3e06010a150010018b019f04010000485b1d01d3303e53029e187108010c000000712b3502452401bb01b963050a00002600064901a67301d830100401dc2622414f331510300601021200000012018501dc0180256c244a01d602a001cc4e06010e2d00091f0170019601a95f02866b01df09080d000509010108008104000f01010005060293040100000900
      (by decide) ⟨92, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block162 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨41,1,false⟩,⟨79,1,false⟩],125,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 131 0x3ed019b05310193010a3a2a0d0a000000010800811500055601eb03a9290e02c5038d5837080c00060101081d01b10100061d01b0040200051501050609000400053c01062e01a1020000050601a0040200000c170b2d3201900196120c010a1900050f0102ab4830192a190401080a00050c010107008105060907000e0101000100
      (by decide) ⟨62, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block163 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨23,2,false⟩,⟨37,2,true⟩,⟨41,1,false⟩,⟨79,1,false⟩],209,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 176 0x406040602d32426030902fe6c2103650197251300066c0133048d0a1b019c43041805a301be0a0f0013019701039d04010000040606d103bc1b019c01a504ba253008010a180005090101020081000500062301e5020200053f01e40402000002d602a9341c401e03f96b2b01e9130008170102a3762336261e029a019c019402900b020c1200122a01df0401000002e33001a517353c5d01c002835808010c160010010100040602cd040100000900
      (by decide) ⟨104, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block164 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨41,1,false⟩,⟨79,1,false⟩],209,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 152 0x2000602010e01a90114e5020005018e0114e4040ad102010004060ab20404000010000804010406008004000b2301ef0100084b0102b75d02ab6b03d10c0801080c000d2801049b040100005001d602df019202a24f1130305803060c0000001a000f3501f504010300061d01072501ed0401000003e9020800051801e8040200000406008009000b010100040603c9040100000900
      (by decide) ⟨104, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block165 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨41,1,false⟩,⟨79,1,false⟩],125,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block162 (.cons rankNineBridge3FiveOnlycomponent_37Block161 (.cons rankNineBridge3FiveOnlycomponent_37Block164 (.cons rankNineBridge3FiveOnlycomponent_37Block163 (.nil)))))
      14 304 0x3ea5e7c3f24049c0201cb75030a0e00064201070081000000000700053d01f70401000001d502ee1f0701b7742b6c01c91013000614010385018203024f01f23e01986c6d0a0f000e5601ed0100065601ec040200001305246c0104018b1c2c190a000000018f0189414201964801952d030d05020c2500071401028501e340143002c001ac25080000000011001201a701d1020000040601d004020000021d1202ce03ac03267b080000003d01a101a903b401976c2801862a01ac2c010c000000202101df30200c3d01e760457b340c7c0201010112000000486a5b183701e5019f1420055400124001054301cd0401000002e001a20b240282060201a60d01841400081501393550019a0d2464019f1d02a10a0e000b010106110101b9020000050601b804020b00050101000100
      (by decide) ⟨62, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block166 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨41,1,false⟩,⟨73,2,true⟩],147,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 185 0x50600800506008003b03901b80191022b05a5265d07160008140104ed06454b1903fa5173651e06010c0f000a01010631019d0100054f01039c040200002c0e05fa019d01a9703702896c05140006240105cc7d2604f443511a2b080b0005140103dd01d50501d36c3e029e586c020e000b3e01062101930100053e0102920402000002b80901b81e0195097d018e0c0114000613010287684a02c41f291401da260d0a0e000e01010001ed020000050601ec040200000e00
      (by decide) ⟨73, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block167 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨41,1,false⟩,⟨73,2,true⟩],147,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 172 0xe1e010c48010883040100000600080401040600800400072e01af010005080104ae040300050194010080033701861906029f019902903f0a018a070c1400090101057301cb0401000069081602cf16322d01ab02c41e06010c15000518016f0c02b6192f029e02014007486c1e05010110130005250106ae01c5733e66019601eb03c124010a0000000602d041126702d4577f6c6d0a200018010100029702000004060296040200000e00
      (by decide) ⟨73, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_37Block168 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨41,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block167 (.cons rankNineBridge3FiveOnlycomponent_37Block166 (.nil)))
      13 148 0x401000704010506008004000e019801052601e1020000050601e00402000002eb1b018806047e142c6401fc1e070c1c000a6601c7020d363d01ce7901d86a03080501c5023301be1c018a01bb69261f4d010a0501c1024c018a3b7622024f5e01af4806070c05063400090101050401050609006a4a18507e01874224080e001401010001930201000600050401050608000400
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block169 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨23,1,true⟩,⟨37,2,true⟩,⟨41,1,false⟩,⟨71,1,false⟩],247,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 234 0x1b101fe01f3190193039a01fd3525130a000000051c04ee160202a00502dd2e6847020c2400084f0180462503850418018d01a103d24b0e00077c01da0194039b3c060a700601d03e2e03af01010e13000515014e03b102810c71013904c96402060e0006018b010e5d01b30100065d01b20402000001af710389019201d1131029200513000c3401053901a104010000485001b916260c7f0961071000061301019601820e018e1c124e06020c000f3d010285020000050602840402000007254c01a7451602019001924618010c1d0005130103bb546a3003bd01b2342a03010a0e00140101000100
      (by decide) ⟨123, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block170 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨41,1,false⟩,⟨71,1,false⟩],151,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block169 (.nil))
      14 186 0x50600800400121f01040100064f01040100054f010704018005060300060101050d01eb0401000003f10700062801f00402000002c5486e02ee3f01813443480104010c15000c6901df0100066901de040200002e0801df3c01b478597f02a0110007260101dc025e62635d045d183f08010c0e0005130150019e7d57038001b1511a04010a0e000511011801eb018603ec66205c05080c0011010106110103c1020000050603c004020b0005010100050601f7040100000900
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block171 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨23,2,false⟩,⟨37,2,true⟩,⟨41,1,false⟩,⟨71,1,false⟩],295,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 181 0x80401040600801801c00d01ee01a00c018405c4019c1300074d010f018b01ea01df018a02020282200190019002a10c15000901010a01810107d9020005080107d80200083a01251c02f66d01c402f605fd0d0c00064801071101f30100061101f20402030006340105c90200061301c8040200050b010080000005cb020700051f01ca04020000370489750803864a3001b818010a13000a1001060593040105000901010004f3020000040604f2040200000e00
      (by decide) ⟨147, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block172 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨41,1,false⟩,⟨71,1,false⟩],295,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 154 0xa20010801a10127bd0413e3020100040613de0403000010000804010406008004000659010da90200061301a8040200050b01008000000db506000551010db40402000053019a3e16019301aa7501e20e1c14010c170005130107f701c801af02d26d5c660182080e00050f0103b519019b213405d1060000000d000e19010c9b02000004060c9a04020b000d01010004060a85040100000900
      (by decide) ⟨147, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block173 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨41,1,false⟩,⟨71,1,false⟩],151,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block170 (.nil))
      12 139 0xc01f5780b02bf32051301e8060c010c10000b1b0104f9063101a7323a018b196a370a0e00060a010800810300072101eb0100062101ea04020000152c2401ca2703fc060e000b500101cf020000050601ce04020b000a3a01081a01672202270543444924010a00061d010506050609000506090001be100601a35e1501880c02050a1800180101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block174 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨41,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block173 (.cons rankNineBridge3FiveOnlycomponent_37Block172 (.cons rankNineBridge3FiveOnlycomponent_37Block171 (.nil))))
      15 206 0x40600800108008108000b0d01051e01fd0100061101fc040203000701b601e301000601b601e204020000028903a16a02e17e035d26010b0113000513014603943601d8039a12716e691b51010c10000e3a01cb0401000002d91a7c310a01993048070d04010c00000032018e01df0d01f501974a460c18180b01010e2a000b0101054601b704010000040601d201bb1601fc63236701d90800000058019001a11f01d24e1e053d010a25001801010002a7020000040602a6040200000000019702000005060196040200001d00
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block175 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨23,2,false⟩,⟨37,2,true⟩,⟨41,1,false⟩,⟨61,1,false⟩],229,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 266 0x5060080050600000800092601bf040100002302a2092102a901eb6003b2300113000701e5010600810300083c0104870401000002cb4b019401907f4d019d173013000566016001f001b448732f5b01a601e2040a000011000601ab0108008103000b018401f3040100002c4102b1036c18060451416c012301906c18060712000000018a019d78360c1102fe01c02d0a0a00000002cd01dd014f3d494701940190013d000518010614019d028e06433701990701fc22030d00064101025c023001b96a01f907080f06010c0f00071201090100123901af0401000001e1061f430201972909019f190a130005100101885a087d0294060201080b001201010005060383040100000900
      (by decide) ⟨114, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_37Block176 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨41,1,false⟩,⟨61,1,false⟩],229,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 203 0x5320180050602fb3b3e4a48483373039a01ce0a490c130005170102f901f901987e019801a60289019f06030a12000714010701010d550108bd040100000106008107bb0c0005530107ba0200055301080081030008320106cb0401000004bd5001b2343f01ef019001080000003a1e736b02d22d038801ee018a0924000a3101050f01dd040100000000059b0900052701059a0402000001fb01cc7f3403a00191223d0c010a0016000b1501e70100061501e6040203000901010004b7020000050604b6040200000e00
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block177 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨41,1,false⟩,⟨61,1,false⟩],229,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 232 0x2000801f8011b9902000508011b980402040008400100800200086f0115d9040100000ec50800061301c4040203000849010e9502000573010e9404078b0201000406078a04040e000601a501040602ff01c25b027e1e03a73030010f00063f01018c01d41038141e05a001c0560802010c11000601010f60010bc704010000760b0c0c0194584803b001903113000a3d010981020300051d0180040200000181019d24180603019e246148484449040e1700051f01090001a501f61c02b90458122116030a0011000e180108a704010000040600800a000b010100040606f3040100000900
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block178 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨41,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block174 (.cons rankNineBridge3FiveOnlycomponent_37Block168 (.cons rankNineBridge3FiveOnlycomponent_37Block160 (.cons rankNineBridge3FiveOnlycomponent_37Block159 (.cons rankNineBridge3FiveOnlycomponent_37Block156 (.cons rankNineBridge3FiveOnlycomponent_37Block165 (.nil)))))))
      23 136 0x5067d0300057e017c040200002901903c534354416b492004010c0000002701f80201c101ad1e01e63a1e070a00000002d55c28035c02af028b2503010a3600080101091e0100010005040105060900250180661308041803b1080f0006160107008105060906000f290101930200000506019204020b000a0f0105067304010500130101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block179 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨41,1,false⟩,⟨59,1,false⟩],261,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 322 0x5060080019702bc0d1804c91f25018b054003010c150006029201c9510187513f0c24120401da018f014801b1620197041600085101dc019e019d170d5101810601d801901801bf01d94206011018000b01010a01980106d30200050198018b01c0075831200c02022701995b3530018301fa010312170005090101060081000000000800052801d504010000029303b06034432801991602011200067801094601af0100050d0105ae0402000004d50800061301d40402030008340104bb0200050d0104ba0402000003ff020900051401fe04020005410100800200082d01050603eb04010000010800810c00052701cf040100001802b6181a015601936001c001910a000016000a2801b30100062801b2040200002601ed6b45030b5b06240c01f001b301010e00180008130102990200000506029804020b00070101000100
      (by decide) ⟨130, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block180 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨41,1,false⟩,⟨59,1,false⟩],261,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block179 (.nil))
      12 278 0x869010bf2fd0300053c010bf2fc0405f9db0700051b0105f9be04040500061a0106380145fd042381020100040622fe0403000004110007580119e30200050d0119e20402000014b5020000040614b40402110008140113e90200055d010b018c0104060dab0420741f3c01e60e0d1f04010a050100040606d5040300001c000c430115ef0200083301082f010fcb02000552010fca04020400071001bf040103000601010610010c9b040100000506008000000000050609e3040100007901c7135a68104c7401c001902e030c0027000a370108ab020005220108aa0402000001822b018d427102bc0c1e081200091401079d0200051501079c020006150106110106b5020000050606b404020b00050101000100
      (by decide) ⟨130, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block181 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩,⟨41,1,false⟩,⟨53,1,false⟩],55,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 191 0x60101081d0168c50200057b0168c40434a30500051e0134a2040404000601a2010a01810132f90419c7020100050619bc040300005801931c2901ba1e480c3c603001910c00000002993416611801da486101bf010a3100071d012b02a201812d7201907901a8080d0005090101070081040008240107c9020005310107c8040200002f740f041401801001ec34302c050c0016000e250105d30401000004ed080005080104ec04020000050600800a000b010100050603fd040100000900
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block182 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,2,true⟩],43,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block94 (.cons rankNineBridge3FiveOnlycomponent_37Block93 (.cons rankNineBridge3FiveOnlycomponent_37Block89 (.cons rankNineBridge3FiveOnlycomponent_37Block88 (.cons rankNineBridge3FiveOnlycomponent_37Block85 (.cons rankNineBridge3FiveOnlycomponent_37Block83 (.cons rankNineBridge3FiveOnlycomponent_37Block137 (.nil))))))))
      20 194 0x813012e9102000525012e90040204000a01c6012b810415c1020100050615c0040300001ead12000536011eac04020400086b011da304019901832e16615722030805010005060ed1040317000c72010b8102000005060b800405c502030e00061d012a02935b215706060000001e634648023a040a01cc0d0a1700093b01096401b42452018d686d080b00060101050401050609004e1d15018a1c1a155702c4010a1100070b0101080081040008010110160105060191040106000f0101000100
      (by decide) ⟨21, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block183 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,4,true⟩,⟨61,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 69 0x40602000658016502010300050a0108008103001659010833010f1d018000005f0201060014180104060200051201040081000005000c10010106008104000b0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_37Block184 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,4,true⟩,⟨61,1,false⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block183 (.nil))
      12 89 0x406008000007507000a0b016b020100000500193801010400816502010000090006370155020103000501010504010506090300120101071e010406008005060080010800810000000f000504010506080300060101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block185 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,4,true⟩,⟨59,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 36 0x4060200053f01030100063f016b020103002a01010a0e01010700810400090101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block186 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,4,true⟩,⟨59,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 68 0x40600800103008100007d0201000004061100134d015f0201000001040081000a0014390159020103000d01010504010506090300090d01010800810400130101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block187 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,4,true⟩,⟨59,1,false⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block186 (.cons rankNineBridge3FiveOnlycomponent_37Block185 (.nil)))
      16 85 0x40600800506008008000525010801000918010504010506080300052701010302000917010d33010401000a33010406008000005d020109000a1801050609000104008108000c0a01010600810400150101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block188 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,4,true⟩,⟨59,1,false⟩,⟨61,1,false⟩],63,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 64 0x40600800400092201030081030008170199020103000a32010a21018b02010300050f010c1c010506090300090d010107008104001601010057020100000600
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block189 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,4,true⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block184 (.nil))
      16 101 0x40600800506008008001454014b02010300092301052a01028588a30175af08880900075501061a01050401050608000000010300810a000718010401000818010f12010800810004000d1d0101c5ed830158ed07b30604008905060710000c0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block190 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,4,true⟩,⟨53,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 71 0x638010001000e5301670201030006160101040200060c0105060900010806000c1401040600800406010300810a000b180162c194bd0115d10490060400890d000d0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block191 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,4,true⟩,⟨53,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block190 (.nil))
      13 94 0x406010300810000018502010c00073d010901000d27016302010000010400810900090f015d020103000826010e3801050b018000007b0201000004060000000d0005120106010009120169020100000000010800810b00180101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_37Block192 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,4,true⟩,⟨53,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 61 0x406008004000931010300810300052901a301000b0c017301001935010806010107008104000612016b02010000010600816302010c00180101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block193 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,4,true⟩,⟨53,1,false⟩,⟨61,1,false⟩],63,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 65 0x1a6101d5020100000406008009000914010700810300113b010601000518018d020103000a2b010823010f1d011014010108008104000f01010067020100000600
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block194 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,4,true⟩,⟨53,1,false⟩,⟨59,1,false⟩],61,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 79 0x1f102010000040600800d000501010f4601010702000840010a2d01d1020100000506008009000515011101010d290101080081040014010105040105060903000c0101006d020100000600
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block195 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,4,true⟩,⟨47,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 63 0x40600800406010300810a00091501133f0104060903000b29016d020100007d02010000000005060900000001081400060801010600810400160101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block196 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,4,true⟩,⟨47,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 75 0x92601030100054301ad0201000004060000000a000a36017702010300082f01018b02010400051101071e016f0201000000000506090000000108008100000106008117001a0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block197 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,4,true⟩,⟨47,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 99 0x400092c010300810300072201c102010000040601a70900072d01020081000001060700062701051b0181020100000506019702010b000815017702010300050801080081000000000106008100006d02011000070101005b020100000600
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block198 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,4,true⟩,⟨47,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 64 0x1d90201000004060b000601010647010e3001bf020103000b280106008103000718018f02010300141e01010800810000010700810a002f0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block199 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,4,true⟩,⟨47,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block198 (.cons rankNineBridge3FiveOnlycomponent_37Block197 (.cons rankNineBridge3FiveOnlycomponent_37Block196 (.cons rankNineBridge3FiveOnlycomponent_37Block195 (.nil)))))
      20 118 0xc1f0106240175020103000b2b010704010506008000000506090900110101050401050608000406008001030a00071201790201000004060900010600810d00113f0101aeefc0ef0118b204b10604008902e792e3cb01149303fe1800081201338ff88d013dc8a54eed060400890e001d0101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_37Block200 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,4,true⟩,⟨47,1,false⟩,⟨59,1,false⟩],147,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 82 0x50600800506050600800a000c0101091001ed0201000005060008000837010700810300052f01c7021d46307c3701802c0d0a6608010c050212001220010506090300070b01010800810400130101000100
      (by decide) ⟨73, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block201 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,4,true⟩,⟨47,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block199 (.nil))
      13 78 0x58f0201000003ab0201000004060406008012001201010e1d018005060300091b010701000d3b0105060003000d2001091401b30201000005060506090a00090d01010800810400160101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block202 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,4,true⟩,⟨47,1,false⟩,⟨53,1,false⟩],55,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 86 0x5140106040600800406008009000a340104c50200061c010080020009180180010008160103a9020104000717018001001113010506050604000501010e1601dd0201000005060908000c01010001c9020100000700
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block203 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,4,true⟩],49,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block189 (.cons rankNineBridge3FiveOnlycomponent_37Block188 (.cons rankNineBridge3FiveOnlycomponent_37Block187 (.cons rankNineBridge3FiveOnlycomponent_37Block194 (.cons rankNineBridge3FiveOnlycomponent_37Block193 (.cons rankNineBridge3FiveOnlycomponent_37Block192 (.cons rankNineBridge3FiveOnlycomponent_37Block191 (.nil))))))))
      20 73 0x51d010e1901092f01093f010c2601010602000c35015301000b4301111f0104060080050600800000010800810e000901010f1b014f020100040005040105060803000e0101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block204 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,4,true⟩,⟨43,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 60 0x4001a52019d020103001248017b02010000018f02010000000c000f13010504010506090300070101121601010600810400110101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block205 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,4,true⟩,⟨43,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block204 (.nil))
      12 116 0x1d70201000001b7080006480104060903000628010800810300082001123d01050600000400071a010600810300081d017f020100007302010800060d0101070081050609070012340103a3bae10103fad513ff060400893c95cccb0103c5aa12f4060400890506686600822200110101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block206 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,4,true⟩,⟨43,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block205 (.nil))
      13 86 0x28302000725010406008004000a34010930019b0201000001bd07000914010600810300070a018d02010300070c0108008103000815010107008104000609017f020103001c01010609016702010300050101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block207 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,4,true⟩,⟨43,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block206 (.nil))
      13 64 0x4060406008009000501010728010f3b01050600800107008108000b2a010806010107008100000000018902010c001215010506090300130101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_37Block208 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,4,true⟩,⟨43,1,false⟩,⟨71,1,false⟩],129,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 52 0x50600800506008008001301010c1c01008002000a0e0101a9020104000a16010506050609000000010800810c00110101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block209 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,4,true⟩,⟨43,1,false⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block207 (.cons rankNineBridge3FiveOnlycomponent_37Block208 (.nil)))
      15 85 0x4990201000002f502010a0006350101e902000726010504010406090001080081080010270101df020104000713010401000704010506008004000d01010713017f02010004000504010506080300060101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block210 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,4,true⟩,⟨43,1,false⟩,⟨61,1,false⟩],63,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 77 0x2000c04010401000d460103c30200082e01102a01050602000601010d1a01df0201000005060080050600800d000c1e010291020104000b1601cb020103001101010001b7020100000700
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block211 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,4,true⟩,⟨43,1,false⟩,⟨59,1,false⟩],61,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 54 0x400080401040100051d01131b010813010b210105060080050600800000000002c1020100000506050616002f0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block212 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,4,true⟩,⟨43,1,false⟩],49,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block211 (.cons rankNineBridge3FiveOnlycomponent_37Block210 (.cons rankNineBridge3FiveOnlycomponent_37Block209 (.nil))))
      19 77 0x10230112b902010000050700093b01091f010c3001038d0201000002f302010a000c290102c9020100000407000704010506008004000a190109010015010105040105060803000e0101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block213 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,4,false⟩],39,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block203 (.cons rankNineBridge3FiveOnlycomponent_37Block202 (.cons rankNineBridge3FiveOnlycomponent_37Block201 (.cons rankNineBridge3FiveOnlycomponent_37Block200 (.cons rankNineBridge3FiveOnlycomponent_37Block212 (.nil))))))
      23 110 0x1fdf1c5c3010fbf02a401970604008905060600050616000876010080050604000a43010ba9020e30080a1a02870f030805020f0006160107fb02010000040600800406040600801000081401040609030006190108008100040014180101930201040013010100050606000500
      (by decide) ⟨19, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_37Block214 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩],39,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_37Block213 (.cons rankNineBridge3FiveOnlycomponent_37Block182 (.cons rankNineBridge3FiveOnlycomponent_37Block181 (.cons rankNineBridge3FiveOnlycomponent_37Block178 (.cons rankNineBridge3FiveOnlycomponent_37Block177 (.cons rankNineBridge3FiveOnlycomponent_37Block176 (.cons rankNineBridge3FiveOnlycomponent_37Block175 (.cons rankNineBridge3FiveOnlycomponent_37Block180 (.nil)))))))))
      23 149 0x2850200061101840100051101080081029b05000629019a04020000019401974473293c019a0e3e3a018a070c16000b52010287020005600102860200076001050401050609002f01cf501e1a0e090188080f000637018b3e2e1707044a1f01aa0e01010c0e00050f011b235501e86b011114080a00070101121d0101e5020000050601e404020b00110101050401050606000400
      (by decide) ⟨19, rfl⟩ (by decide +kernel)
end

theorem rankNineBridge3FiveOnlycomponent_37_closed : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩],39,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  rankNineBridge3FiveOnlycomponent_37Block214

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  change rawFangClosedBelow [(3, 1, true), (5, 1, true), (17, 1, false), (19, 1, false), (23, 1, false), (37, 1, false)] 39 3 (10 ^ 21)
  exact box_closedBelow_iff_raw.mp rankNineBridge3FiveOnlycomponent_37_closed
