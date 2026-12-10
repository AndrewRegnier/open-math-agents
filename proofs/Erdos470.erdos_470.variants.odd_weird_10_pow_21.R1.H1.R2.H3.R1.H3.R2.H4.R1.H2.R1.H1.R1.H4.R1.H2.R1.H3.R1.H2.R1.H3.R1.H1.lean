import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
  private theorem rankEightThird11component_64Block0 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨211,1,false⟩],943,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      27 825 0xb8ea2f69f01eccad2f9fb2cb9b285b3028df5e2898f6f8fd0a3db0f86ffe9b70190badfb2ef30b28ef8cb2de6dbb901e1ea96df9521d8f5eacd028395a5eea964af9488f504a6c3ced10185daa3988925d1d2dde502acb1eee3ed01cca99ea9c90c97fdb58101edd4adb8dd4eee9bd3a902b0aacbd7857099aae2bd1090daa89902a1d1b2c98701c1c8e28ee301b7c19a9b01e2f3f19df7448ddfb8c302a5ca8fbc9f65b8eec7d705b09e8db30296f0f6aea101b6e8a5f3fd02b89c85bdb501d893b5839101a88f8ce5ff4886bcabdb1882948ec9271cf30ed50302008901de000504cc010504cf010196ffd9c39d4cfe8bb6b10284d6a7cfd901bad4d9c2ed0194a88bb5d14aa6bda8e50281fed9c28d01b7fd8bb5a10192fca4aeeb48fad6a1ff0280d2f2bba701b6d1a4aebb0190a4d6a19f46a38894b301fdfba4addb01b3f9d6a0ef018af5ba868740f3ebf99b01f8cc8892c301aecaba85d701889debf8bb3e9c9debcf01f5f4ba84f701abf2ebf88b0186f284f1d53cf0b6e4e901f4c8d2fe9101aac784f1a501849ab6e4893a98e8d79d01f1f184f0c501a7efb6e3d90182eecfdda338ed81d0b701f0c59de9df01a6c3cfdcf30181c2e8d6bd37c19ac9d112c0b3c39b271b940eb80302008901e8000502e401c7afbacc9b6a94aeece701fdbe8e91ff01a0a382b2cb1bfbbeb9c7028cc0a9be93528a91ffab02c2cefd83f7029481b7949d01b6e6abb4e902ca908ada8101ecf4fefacd68cdbb81c90bb2afa295019edc8ec7ad41c182e7f95fc5b9c0a102aaade0ed0195d48d868538b981a6d10281f1b491cd01a4d6a8b29902b88087d7b101dae4fbf7fd01ac97b688a34efcaaa8ef01e2a689ce8701858afdeed363b9f5cf01f1a8a4fa9b36f28dbbb302a7b6f8bfff01f8e9b2d0a5019bcea6f0f102aef886968901d1dcfab6d501a38fb4c6fb45f4a8e7c717a6e2f7ed271ae30eb2030200890303030012ee8088af0120a10fed0303008943969bece301bdb9cf998d0183d6b788af0360e51bba028b000a2c01199dea829d011fd80fe7030300893088ccd4f92af4c9aed7539f918a9d035f881bb022000a140101f3dc8c81011f980fdb030300890e0005010108040100030303030300010000810b00310101000100
      (by decide) ⟨471, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block1 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨211,1,false⟩],857,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block0 (.nil))
      25 2546 0x30312d4a3cba3012b8011830303008914b7e0c2c7019bc2a891e96f9fc2fba3030181811dbf26000603c2011495a1b2a139cfa1d6fd0ddfddf4b53399de999174d6f8dd26aed79db935f0f5d0f11ff993dfcd15e5a49bd53b9fa4c0b10fafe0dde934e9e182c502c4d9e29127feda86ed37c0f8baa521c996c98134a696dbaf1eaeb4ea8b2df0d39dc317f8f1ac9f2185cca1eb0b8deab0c71ad088e3ff04d8a6f2db35f699c4e31ffeb7d3bf2fc0d686f719c8f495d322d5cf8b9f0cdded99fb1ca08bcdb306a8a9dc8f39969f97cb239ebda6a732e0dbd9df1ce8f9e8bb25f5d4de870ffdf2ece31fc091a09b09c8afaef73ae6a280ff24eec08fdb34b0dec3931eb8fcd1ef27c5d7c7bb11cdf5d69721909489cf0b98b298ab1df5b2aad907fdd0b9b517bfeeeced01c88cfbc90ad4e7f195308ee895f1049fa4b3a929d9a4d8851fc5b5948d09cdd3a2e9198ff1d6a103988fe4fd0ca4eadac931deeaffa505efa79cdd2ba9a7c1b902d4c5bde7288ec5e2c337d0e495fb21d982a4d72ae5dd9aa314edfba8ff24b099dcb70eb8b7eb932195b7fdc10b9dd68c9d1adff4bfd504e892ceb117c592e0df01cdb0efbb14aab181e94f038384338a0390000a03c201139ca7e4950129a110ed030300895a8ec3d69130e4ecccbf4cf4edd495037be31d9822000603c4010dbabbeac7339789f2cb05aec6acd32b8b94b4d731e7cb9beb1af3a9b8ef29dbd5ddf712e7b3fafb01a08aa8b326fcd8b0b735e584d5bf1ef0e2f2c325cd99d9d70ed8f7f6db1dc1a49be306cd82b8e719bba9bce902c787d9ed11afb3fef5378c8286f90197c9838d26f4978b9135dcc3b0991ee8a1cd9d0da0f7fad532fdc682d9059582bce12af1d0c4e531ce87abf91ad9e5c8fd29c291ee8512cdf08b8931bd84e1ad1ac8e2feb129b18fa3b912bcedc0bd1999a4a7d102a582c4d5118daee9dd36e9fcf1e125a2d39f990eaeb1bc9d1d96dde1a506a2bbfea90cfef2e5bd32dbc0edc104f2fda7c92acfcbafcd6d82c8cf26c9d0d0d335b1fcf5db1ebddb92df259a91f9f30ea5f096f71d8e9cbbff0699fad98331a3c0f1bb1aaf9f8ebf2997cbb3c712a3a9d0cb18ffe0b7df028bbed4e310f3eaf9eb36d0b981ef0cedf09af132cabea2f504e1fadcfd2abec8e581319affcc951aa6dde999298f8a8ea1129ae8aba525898fafa70e94edccab1cfd99f1b30688f88eb718f79f92b90282fdafbd14f1a4b3bf4f02f3ab32c70390000a08ec010bd7fd988b0128d910e50a000508ec01b0c1a5e98f0199bbf598a1709ca1e88b037a8d1d8b15000605aa0128ade6f99901f6e48e952f94c79c8d08ddc4b1893ce287e1f516ab84f6f106c2f3d2e91d91e599e528c4d581ad028dd296a92fabb5a4a108f4b2b99d3cf8f5ea8916c1f2ff8506d9e1dafd1da8d3a1f928d08c85b70299899ab32fb6eca8ab08ffe9bda73d84acee9316cdaa838f06e598df871db48aa68328e6fa8dcb02aff7a2c72fcddab0bf0996d7c5bb15a6c4a716e4988ba306fc86e79b1dcaf8ae972994d69df302ddd3b2ef2ffbb6c0e709c4b3d5e34382d4cf1791f49bcb07a9e2f7c31df8d4bebf29abc4a68702f4c1bb833092a4c8fb09dba1ddf759f0dce317a8e2a3df07c0d0ffd71e8fc2c6d329b6fbaa9102fff8bf8d309ddbcd8509e6d8e28165a7e0ed17b499a7e907cc8883e11e9af9cadd29cde9b2a50396e6c7a130b4c9d59909fdc6ea957c95e98117cb87affd07e2f68bf51eb1e7d2f129d9a0b6af03a29dcbab30c080d9a30a88fdee9f0187cced8b17d6beb48707eead8fff1ebd9ed6fb29e4d7bab903add4cfb530cbb7ddad0a94b4f2a915bbedd5e72c8adf9ce337b29880a14f02eea932b1038c000805ac0101f8e38b89fb01e382fde1c701b7c2e390df01a1e2d5e8ab3582939ea71fa285f5f302a0f9fbf98b028b99eed0d70280a9e7fcbd01eac9dad48901bf89c083a101a9a9b2daed3cc8f090e926e8e2e8b502a8c0d8ebcd0292e0cbc399028fb7a1e1c101f9d794b98d01ce96f9e8a501b8b6ecbff14bd6a9f5ed35f69ccdb90ab681fcd102a1ee85a89d0296fdfed48302819df1abcf01d5ddd6dae701bffdc9b2b3539d86e8af3dbcf9bffb11fcdeef9302a9b4e29adf029ec4dbc6c50288e4ce9e9101dda4b3cda901c7c4a6a4f501bcd49fd0db01a6f492a8a7019c848bd48d2720b50f9401e5000805cf0105ba848ff30126ca10c90303008978f5d1bed7019e96ab9fd934dce3dff30373df1cd923000603c10129abc5b59118dc95b8ad3697bc8ce525c88c90811195a2ee8d45f2f1a91e8199c5e10db1e9c8fd1fc2e4ae850ef3b4b1a12caedb85d91bdfab88f507acc1e78135b798b89d1498b8bed503c988c1f11aceb3eabf09ff83eddb27baaac29316eafac5af02b891a3bb30c2e7f4d70fa487fb8f3daedeccab10e5d2e3b316a2e6cf1dd1c9bb870d8299bea337a9b6eaaf26da86edcb05bba6f48333c5fdc59f3bee97a39b2b9ee7a6b70a8087acef388addfe8b23d7f4dc971388c4dfb330c3ebb3eb1ff4bbb7873285b69c8f21b6869fab17a6a5e32ea1fcf6ff19ef93d58b099fe3d8a726db8aacdf168bdaaffb2d9185d8c91cc1d5dbe539fcfcb09d29adccb3b914fae391c504abb394e121e6d9e9991197a9ecb523a8a4d1bd12d8f4d4d930949ba9911fc4ebacad0b92828ab9399cd8dbd517fdf8e28d07aec8e5a91eb3f48df70de4c491932b9feae5cb1ad0bae8e7069dd1c6f334a8a8988f1389c89ec702ba98a1e319bfc3cab108f093cdcd26abbaa28515dc8aa5a12ce1b5cdef1c9285d18b3397b0f9d94f02db9e31db0302039000062d01030310e5d28fb70125ab10bb030300890185d8b788cb1eed82eea50aa4abcfb70370821cc10303008929000603d601658bcc8a8d01afd1d2cfe109a69ab08953eca0f5dd018d92fca78101d7d982ecd531adcaccfd7bf3d192d103baf1dffb4e80f8a5cf01e38d85b0f702add38bf6cb2bc2a1fcef7688a8c2c3028b94b5cdeb1aa2f6e8bf7bd182b6d701c69788fcab1febd0dcd36ab1d7a2a701a3d8b2d3cb01ee9eb9999f47f380f9c70192b987bf9b1a80a88cc564c6aed29901f9d2bbddc108e0fcf8954287d8a9b9018ccddeef8d02a1d9ebfab530e8ad958901f3e7938db302f5d4a887019881e1b3af01e2c7e7f9836a8f88c6ad01b4d58f8c813c9cafd9ab271dfb0ee701d9000801f001030301d49d87aa8102b2e9cfbba501b0c29dd0ed028f8ee5e291698cca9ec501c7d992afe945b1e0c5b101a3fea8d6d501d3a4ccdfa702b1f194f0cb01afc9e38693028e96ab97b768948fd3eb01c6e0d7e58f44b9a5fad701a385ee8bfb01d1b3d7c9f302b0809fdb9701add8edf0df028ca5b6828366a39abeb701c4efe2cfdb42c8b0e5a301a194f8f6c701d0bb9cff9902af87e590bd01ace0b3a685028bacfbb7a965aadff3dd01c3f7a8858141cff69ac901a09cbeabed01cfc2e2b4bf02ae8faac5e301abe7f8dbab028ab4c0eccf02b9dae4f5a158e6eaf9c501888d8f8297271da20edb0302008903030301ef002e0101000100
      (by decide) ⟨428, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block2 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨211,1,false⟩],753,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block1 (.nil))
      27 2288 0x1e8defb8d0137ab12910303008915abb3b0a97de0f9e1a70192d287eb8d0301a6811fb524000605b4012bffe6dbef28edd088d322c9a2e29b1fb78c8eff0fdc9aeef30cca849bd706a5d6f59f0393c0a2830bc197f3fb08af81a0df028ad3faa733a4d2868b23c9e0e5ff20b7ca92e31a939cecab178186998f15b7faefc112a5e49ca50c81b6f5ed08efa0a2d12dc0c3e1c52aaead8ea92489ffe7f120f7e994d529a5c0e6cd2693aa93b11feefcecf91cdce699dd0d81f4f9d109efdea6b503cbb0fffd399aace11cd4b7f5e519c2a1a2c9139df3fc91108bdda8f530ec88e931caea94cd2ba6bcee952894a69af930c1fdecf12dafe799d5278bb9f39d23f9a3a081149eb1fff5118c9bacd90ae7ee86a107d5d7b385068ccc89b702fab5b69b31829ceee32df0869bc71e9594fbbb1b82fea89f14ded181e711ccbaaecb19fa9280c316e7fbada710c3ce86ef0db1b7b3d33282daf2c72ef0c49fab28cc96f8f325ba80a5d723f0f4fc8920dedea8ed1abab182b517a89aaf9907cda98f8d04bb92bbf132c2f9f4b92fb0e3a19d2de7d7f7cf2ad5c1a4b324b193fdfb219efdaadf1fd5f281911cc3dbadf51afad084a74f03f28536b5038f000a05b60101a6c5b3d9d543f4dddec901818da4b7b11ebccebca5369d85f2e901d686a2c6dd10e4f6d0c501b0ce93a4b97fa5e8a6f31cd592abe759edd984cf01f9d6f5d8c30efdbac08701aee6d793fb01ebff9dece30189aec7f1d730e6d1c1af01d0cfee95a30baec29f8b01ab97def2ff01c2f896a9c360a7c0aeb7019dc087879f3aefb18c9309c7868ecd01a9b0a2e2c101e6c8e9bba90183f893c09d019bd8caf6e13987f4fbd576a0bbd4bd13cfe5d9b101e4e1adaaeb018290d7afdf01bfa99e88c75cd8c88dbb2bb09d8ff501cb99b9e3e90199f18ee6a3272cc910ae01dd000705bb01000303000400050401030306000c97a0a6eb0132e911e5030300890180f1d3d8ef36eef3d4c148dcb7a6eb030198bc1ee728000605b0012edb81fdb905fda9c7b521accfdfad2f84a2eba906cfeba39514a7beaf912fd6e4c78906f98c918523a494f2cd30fbe7fec915f5e2d4c123cdb5e0bd31cea9daa908f0d1a4a5249ff7bc9d31f7cac8991dc8dead972ba0b1b993109aac8f8b1df1ff9b872bf2f394f303959adeef1ec4c0f6e72c9c9482e31291f1a2ab1fe9c4aea704e3bf849f12bb92909b20bc868a872e93d99683138dd3ebfb20e5a6f7f731d9c2ced308fbea98cf24ab90b0c73282e3bcc309ceabf4af17a5ff80ab32d5a598a309f7cce29f26a2d5c3e733faa8cfe318f4a3a5db26cbf6b1d734cceaabc30bef91f5bf279eb88db734f68b99b320c79efeb12e9ef28aad1398ece0a520f0bfeca12ef1b3e68d0693dbb08921c381c8812f9ad4d3fd1590b1f3c522e884ffc107e1ffd5b915b9d2e1b523bac6dba1319299e79d168c94bd9523e3e7c9910fb4fbae8f1d8cceba8b0286c990830fde9c9bff1ddf9095eb2bb6e3a1e710b0ddf7df1e88b183db09d9c4e8d917b197f4d532e0be8ccd0a82e5d6c92c89a4fdc703abccc7c325b28beec14f03c9b635af0391000b05af010501e50102938ec69d9937f3b6af9d01af8adbc5a501ead6ae90a901fde9e8cebd22ced8e0c10199e5fdf6c901d5b1d0c1cd67e488cacf01a3afdb95d303e09df2db3fabf0bddf52bfaafbf3018e8afdc6f70285a2a2dcff2a8792ef8327f5efdebb63c1c2a9bf01dad8e7bfc70296a4ba8acb12d1928fdf4e9ce4dae301c5b489f0eb0280ffdcbbef0193b294c4f101cefde78ff52faea9ecfd6af9fcb8817e8db6f69501b9d989c1991a89cc9ea155d59ee9a501feeeb9aba723d3a9bdab019aeaced3b301d6b6a19eb768e8d9a7b901a4b4abf2bd36e6e3fbbf2726cd0fe0030200890301e10005078e011788a7d097012eeb11b20303008970ebcbb2ab41b99190c515e8b0b09703018cc11e9023000603c50119dddeb79d27c0e5c1890a93ace8e117f6b3f2cd23f290b7e931d597c1d514a7dee9ad228ae5f399389af4b9810d8ab4d6ed28d0c2eac536b3c9f4b109bbdfcdcd179ee6d7b932e4f4eb9107d4b588fd2affdc83f338e2e38ddf1bb5aab5b72998b1bfa335948e84bf0a83cea2ab25c9dcb68333ace3bfef10c9ab99d71eacb2a3c37ef9cb9b0ee280d5871adddd9aa328c0e4a48f0b93abcbe718f6b2d5d314d090b19f22b397bb8b0585dee2e312e8e5eccf1ee4c2b1eb2cc7c9bbd70f9a90e3af1cfd97ed9b338da6b38307fce6d0ef23c2f4e4c731a5fbeeb304ae91c7cf129198d1bb2dd7a6e59302c6e782ff25f28dfdf533d59587e116a7dcafb9248ae3b9a53086bffec104f6809cad20bc8eb0852e9f95b9f10bbbdd93d9199ee49dc534e4f2b19d09d4b2cf8915d08f94a523b3969e910685ddc5e913e8e4cfd537948bcacb0c83cbe8b727c9d9fc8f35ace185fb08b4f6df971697fde98331de8bfcdb06cdcc9ac729f8f395bd37dbfa9fa91aaec1c7812891c8d0ed12c9a8dfe320acafe9cf0ae48ff8c54f03a5c534980390000c03c60115a0f699c5012dea11aa0303008935ffd6dc8176a7cdbccf60e2d8f9c5030189c01e8203030089000010dac7bcd72e94d2889b2fe09beca313f1db84e734c2f998bb18d4b8b0ff1aa082958737da8ce0cb09c2c5ea8326fcd0b5c728c89a99cf0cd9d9b2932daaf7c5e711bcb6deab138880c2b330c28b8df705f6c580d923b0cfcc9d24fc99b0a5098dd8c8e929def6dcbd0df0b5f5810fbbffd9892cf68aa4cd38878ee1851c98cdf9c91de497ddd101f5d6f69522c6f589e906d8b4a2ad08a3fe86b525de88d1f929d78bbbdd0de8cad4a10fb494b8a92cee9f83ed1496f1e4c131d0fcb085339cc6948d17ae85acd122bf89e98906d0c981cd089c92e5d525d69db1990cfef091ed2ab8faddb12c84c4c1b9109683d9fd1ef388ffdf0384c898a304d091fcab228a9cc7ef09b2efa8c326ecf9f48728b8c3d88f0cca82f0d317db87ad8b359591f8cf36e0dbdcd71af29af59b029aedd5ef1fd4f8a1b321a0c285bb05b2819dff148f86c3e131c9918fa53394daf3ad17a69a8bf137f7b89fc51c88f7b8891dd4c19c9101e680b4d510c385dab72dfd90a5fb2fc8da8a8313da99a2c722b79ec8a906c8dde0ed15a5e386cf4f039cc133ff030200890000030300000303030303c800330101000100
      (by decide) ⟨376, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block3 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨211,1,false⟩],683,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block2 (.nil))
      24 984 0x701b001f29dcb0394ed990241e812fe030400897babb7d8cf018ae397c0e1018deeaad5cb0301c5b820f12700061b0122fde0d3ed25bdbfa8a31cb68ba8e10304d0a838fa15001459010582d9b302f6babd04e6e5bf033ec412df030300895addd598997ae6c8bfb728f7c2eabd0301bbcd20bb2a00061b01269baba8cb08e8e2cea502f8a0efb70304b2e9389d150008049a010503cd0107060103030303060007f4b9d8a5013aed12b7030300893dd2dbb3e131aa81a0ef10b8d5e0a50301b0c71ff629000603c201048cfedaf71dabd8b0bb1d918998c303d7e0ab871cc19bd0db0387f2e39f02eda3cba71c8bfda0eb1ad1d2f9a30198aa8be77ddaf3ef1a9cb4c9b32dedac8719ccc781cb19b1f7e9d332d0d1bf9725f3fd88b90cbad49afd0ca085838525beded8c90bd097bb9d24eef190e124d4a1f8e90b9af98bad09e0cee3e522ffa8b9a922e4d9a1b109abb0b3f52294ebd9c908dbc2ec8d08c0f3d49521dfcda9d90491f4ddbd1db0ceb3811d95ff9b8903dcd6adcd1cc691d3a1038ce8e5e502f299cded1c90f3a3b11ad6c8fbe9019da08ead0182d0f6b51aa1aacbf932e3aecd19d1bd849119b6edec9932d5c7c1dd25f8f38aff0cbfca9dc30ca4fb85cb25c3d4db8f0bd58dbde324f3e793a724d997fbaf0b9fef8df309e5c4e6ab23849ebbef22e9cfa3f709b0a6b6bb2299e1dc8f08e0b8eed308c5e9d6db21e4c3ac9f1587eef5c12ea6c8cb852e8bf9b38d14d2d0c5d12dbc8beba51482e2fde913e893e5f12d86edbbb520aa9984d706f0f0979b06d6a0ffa31ff4fad4e71398a69e892cb6fff3cd1fdaabbcef4f0491d537a6030203900008490109a9b5c89b013a8712ad0303008935c0f1dadf5ef68788d10185f08f989b0301ae961fe62400061b0127bce6d69d0596efe1f312e1a7ced103048ac4378915000a02ae014ac2acb8cb01c3eac1c2d701ba8eb49aef378a91e8fb019cfa8ca3b719f5e9f1c31099dcc9db0189c1f1d3e747ffe0baed01c1a7f5c4f901b7cbe89d9134c7c5eb9d019ab7c0a5d917b39df3e50dd790cbfd0186ffa5d68942fac8bfb101bca2ddc9bd01b2c6d0a1d52fc2adefe10195b2a8aa9d12ae85f8a908d1f8d0c10181fa8ddacd40b7fcc1d301b9e091cbdf01b08484a3f72cffe1f2830192efdcacbf0febb9facb068facd2e37fb7c1dcef3df5b0c3f501b79dc5ce8101adc1b8a6992abd95f4a501e5a7bc97ab62a399e5b720e188ccbd272edf10c70302008903030301e1000548010d90b4b29f013889129a030300894bd29e8d934db2bb96dd4ddfa7b29f0301a89c1fc52300061b012bca83ffb91285efdc9717a9d5a6dd0303f8d636d003030089000003031d00290101000100
      (by decide) ⟨341, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block4 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨211,1,false⟩],633,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block3 (.nil))
      18 1614 0x1b2a1caad019dedfff28123a596cba901bfe0f4f2fd678b80cda129e6cbf9f50188fdf5ce9d4bd9c0faf10199f7b08edb5cd2fbbbaf01bbeaa58fd77ec5f0bcab25effc96cf01c2abdabea347e2f197cb0abebcc49f17c1a7a1b701b3fd85c98b39b49ca2b301d5effaca877d9a86a4ab3ff5d1d0ff019f8cfba5a761e8c6d1fb01b086b5e5e572e28192b901d1f9aae6e10194d4f693b53bff81edd901d8bae095ad5df1f6eed520cdc29ba96eebb1af9331c6fcdbe70190dea6b08f53b9f1dce301a1d7e0f0cd64b3ac9da101b2d19bb18b273fa411ea01d8001901f9010701f301018ad0c2cba101c192c0f4c550adadea8d0186efac93b101b9d09484e512a982d1897facffa3d101b5eefdccf5629bb4f3870198ddb39cab27f8a091f35eba9ebb9701919b86accb01c7dd84d5ef56f7f1cbb7018db9eff4db11b199c2d347f397ebf701b4f794bebf0dd0838ae340b0eafc9776f2e9a5bb068dd69b833ccfd4c4a701c6e59bc7b91fbe8a93dd018cc286e6a501c384858fc917fbdda3fd4ebddbcda101bbc1d89fe9149ac6ec8d019eb08def9f01d4f28c98c3648cf98e8b019acef7b7af46fbaeddc17dbdad86e529e9e4acf7273cce11d501d90008098801060984010803ca010303060003b69aed04daf5cf0247d413b4030400890cf7fc848937e085c9c740a887bded0301d6fe21cf2a000603cc0112b0dda78f06a1f3d6f31bdfeca5bb0fd182d59f62beb39322afa0d1f70a91cdb1bf2bdeafd0a30ba1ccba9b2ceeaed8ff14d0dbb8c708c1f1e8ab27aef9b59f1ba08fe5830382bcc4cb24cf9ee3af1ec7e9fba112b980ab8527f6f8f9cd1be88fa9b10cf9cb87a56ae1b78916a8da85d10a99f0b5b517b8d98ead0ba9efbe9120e7e88cd914d8febcbd05eaba9ab127b79cb9950f99c998dd038adfc8c1099ab7b4c52ae799d3a912c9c6b2f106badce2d525a7e4afc91998fadfad7ba7bef522c889ddd9028ba6c7d123d888e6b50bbab5c5fd2d8797e4e11e98d3c2d51289e9f2b927c7e2c1811bb8f8f0e515b1c488d709a2dab8bb1ee0d3878312d1e9b6e703e3a594db25b087b3bf0d92b493870183cac2eb0ea2b39be30293c9cbc717d1c29a8f0bc2d8c9f32aafe096e71ea0f6c6cb0683a3a69327d085c4f721c8d0dce915b9e78ccd2af7dfdb951ee8f68af90ffab1e8ed03ebc898d119a9c0e7990d9ad796fd0793a2aeef28e084cdd310c2b1ad9b04b3c7dcff2c87dee3f11ff8f593d519f1c0abc74f0584fb3a9d038e000803ce010703ca01eca8df03e9a5d104f49d9b0345fb139e0303008962f1a28a9d41e5fbdff37386a4aad10301d1f321a803030089000001c69df4db21b6c9de8f048bf7b6f723fca3a0ab0997aabbaf2987d6a4e30bdd83fdcb2bcdafe6ff18b9c3c8d709e49ab58b1aff9d8af30ca9f3f7a7208ad08fab11b5a6fbdf22d0a9d1c713fb80bdfb0cd0abf4952cc0d7ddc90f9685b6b140dca2e514a1b8bae905cc8fa79d16e791fd850891e8e9b923c3d1c89114eea8b4c52689ab8aad17b481f6e12b94de8ee51cbfb4fb992ddab7d1811f858ebdb522e4c7f389148f9edfbd25aaa1b5a516d4f8a1d92ab5d4b9dd1be0aba6912cfbadfbf91ea684e8ad0b9298ca852b82c4b3b90dd7f28ca12dc89df5d512e3a590d9048dfbfd8d15a8fed2f506d3d5bfa92deed5f2c31f99acdef701eedab7df21df86a19306fa8dbc9726eab9a5cb09bfe6feb329b092e7e7169ca6c9bf07c6fdb5f318e2808bdb0a8cd6f88f1dedb390930f9889fcc720b38cd2af11dde3bee30ab38ef4fd2aa3badeb10cf8e8b7992ce994a0cd12849bbbd103aef2a88514c9f4fded05f4cbeaa12d8fcc9dbb1ebaa389ef018fd0e2d720fffccc8b19d5a882a50afffeeed903d5aaa4f34f04f5db39db030200890003c4000901e80101cdf8a2abe929e4b39fad01adb2e7c8b5099ef8bbf96ca7f281cd01ae8f8c96914be2b79e99018dc9d1b2dd01aebd9ebcff0aa9afb0c3018df7e3d9cb01cfdefdee8f4cecee92e3018ed488a7a72ca7b3afaf6e8ecdc3f36fc796dfab01b1aeb0f3ef4f81dbfbf70190e8f690bb0df6e6b58f4fde80c9d301d3acb4f2db2f98c5e69f508c92f0c10191f3ad85852fc6d88d8d71adf2a1d101d4b6ebe7a530a2fcdae901b3f1b183f10fddc1f7b530d18f81d772b8a9969b108bd49ea351f2eeb2e772e6bbbd8901b4cdd5d1cd01d5c1a2dbef2738b411ac0302008903030301df00050401030302001f0101000100
      (by decide) ⟨316, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block5 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨211,1,false⟩],595,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block4 (.nil))
      20 1448 0x39f3acdf9b01cbaed09be757a3daccff1d9e9fe5cb019284b6a8c757fefbc19301afb4e496ab75afa9aef701be8cfb8d9d018487c0a5e90ffccad78101a1b7ee93cd4adda6b2c910d7ebcb95688dd4a0ad2e8899b8f92fbedba1a101c0f9fedded4cef898f8512e9cea7d10187cfe4eacd4dcaaa839901a58092d8b16afad7f0fd01b3d8a9cfa379d2eee7ef05c7f999870197839cd5d340a8d4f4cf06a39a8d9b5dd982e2b323d3c7faff6cb199d9a532abdef1f10189e1c7c7894fdc8cdfd50198b9debdfb5eb4a3d6c701a791f5b4ed2748b912b801d6001305ca01070601030303030605000705be010feca79d9d0143d014940a00081d0152e5c183f930bc8bdfd7109483f59d0301dc8622f415000805a1010cc5b8f09f03a3fbaec31b94a7e28b11f2eaa0af0dfede8ee304dda0cd871ccdcd80cf13ac8fbef310f1a8cbeb07cfeb8a8f1fc097bdd7169ed9fbfb12aacdeaaf098990a8d320f9bcdc9b17d7ff9abf28a0f495911effb6d3b50cbcbbcffd039afe8ea129da99b3d520b8dbf1f90df5e0eec104d4a3ace50299bcb9dd23aba6af8110e8ababc907c6ede9ed03d2e1d8a124e4cbcdc512a1d0ca8d09809388b10af19bf0f501cfdeaf9919c08ae2e1109ecda1850caac18fb9038983cddd1af9b081a511d7f2bfc90f9d8bccc105fbce8ae51debfabead14cabcfcd110d6b0eb8507b4f3a9a91fa59fdcf11683e29b9526ccd795e71dab99d48b0ae89ed0d301c6e18ef72885fcb4ab1ee4bef2cf0ca1c3ef97038086adbb459fbab321d789afd70f948eac9f05f2d0eac301fec4d8f72390aece9b10cdb3cae307abf6898717f4eb83d90ed3adc1fd26c3d9f5c51da29cb3e919ae90a29d108cd2e0c127fcff94891edbc1d2ad04f18f95ff2682f98ba313bffe87eb0a9ec0c68f1ae7b5c0e111c5f7ff85228eecf9d74f05f6ca3cbc0390000e06940177d8f3f4a51beac4d6d935dbffd2c101abbbe9ebf50183b0b0c5f927c281a8ad41b3bca49501b793a6bdc920b58293a3019694ecacd701b086a7a8bf5497f88af32c8cbee4f701a1eca8feab01bbdde3fa935fefb4dcc743bbb8889f01b99ba2a1d301bec3e6bb779eadffef4f92f4d9f301c4f2def3a70d9680b88f0182f5ead1c301bde5dfde9d61f7b0c0d17be8ebbcb91ffabc9eed01c9bd9caff16dceed92a50187c0a88e8d2bd1f8f0c166c1edfd9b0ad3bedfcf24c4f9dbb7019aa4e3f4eb03c6bfcac579a6a9e3f901b4969ef0d32744a512960302008901db000604010301000f570103e8fab89301448414870a00081d012da2eeb9f745dfe188b9179ff5d8930301dcb322df1500083a016097dde50a86f28bab03acfbaeb90305dec83c96030316001103d201820ef6bbe1d70144ae13ee0b00081d014ce5f6d5eb448ca3858542adc5c1d70301dbab22b403030089000000000ef3cb87dd26ebec9fc92b89f9c3a117afe5cf8d0c91eca2a9248a8dba9528a89added14ce86e9d906ceaed7c11ec6cfefad22e4dd93850f8ac99ef103eccff28d1be4f189f92082feadd10ca8eab9bd02bbe0bfb31ab481d79f1ed28efaf70af7fb86e32bacb6e5ff17d2a2f1eb1bf0b095c308969ca1af25e8f99b97128ee5a78316acf2cadb02d2ded6c723879ab5e30fad86c1cf13cb93e5a72bc3b4fd93159ec0badf01c4acc6cb05e2b9eaa31ddadb828f12bce1d5ab2ab582ed970380db84ef1af8fc9cdb0cf9a48ac324f1c5a2af298fd2c68715b5bed1f30a97c5a58f228fe6bcfb26adf3e0d312d3dfecbf08e6d5f2b520def78aa124fd84adf911a2f0b9e50684f78d811dfd98a4ed229ba5c8c50ec191d4b141b9c29918b9dada851cd7e7fddd08fdd489c929b28fe8e515d7fbf4d119f68998a9069bf5a4952881a0b68b14a78cc1f718c599e5cf04eb85f1bb259fc1d0d711c5addcc315e3bb809b0289a78c8723eed29dfd1094bea9e914b2cbcdc158b7d9ad22bde2eba30ee3cef78f04f6c4fd854f05c5ad3bcc0302008903b00006040103030200190101000100
      (by decide) ⟨297, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block6 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨211,1,false⟩],525,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block5 (.nil))
      21 1615 0x5ac9795e501469d15ba0303008949869af3a110eddee9af05cf9fcde50301d2d9259423000803d5011ec3ac9a8507e99cdad125a2dfa1e90ec8cfe2b50daad4ceb11c87b5f1fd148a87d69522e6e8f9e110b0969a891f8cf7bdd5178fc9a1ed35b9e2b924ceafb1b50df49ff28105f6f1d69914d3d2f9e509a6cb9a8b1883acbdd71085fea1ef1ee2dfc5bb1dc4e4b1b706ead4f28324a497b99b0dca87f9e720caa5fd8f09f096bddb01f2e8a1f310cfc9c5bf0fb1ceb1bb1e8eafd587169181b99f24ede2dceb04a3f9fd971380dba0e30b83ad84fb19e08ea8c718c29394c301e883d58f1fa1c69ca708c7b6dcf31bc7d4e09b04edc5a0e722a787e7ff0bccf8a8cb0aaefd94c7198bdeb893118eb09cab1feb91bff714be89e09d239aeb83e91b9dbce88104c3ada8cd03a5b294c9128293b8950a84e59cad18e1c6bff906aaf3e0a11587d583ed0d8aa6e8851be7888bd11ac98cf7cd03eefdb89921a8bfffb10aceb0bffd24d899c3a30dfe8a83ef0680dbe88714ddbd8bd313bfc1f7cf229ca39b9b1a9ef4ffb303c4e5bfff1dcecec3a506f4bf83f124ae81cb890dd3f28bd502a6eaabfb1183cbcfc705d6c3efed4f47d113b4038f000605c20104cf900ab60082000009000d03cc01e3fbe5db0146bc15ab030300894d90b7fa9f3dbd8c81913aacb6b5db0301d3b524fa22000805c90102cadeb58915bcbdf0c515b487bdbd02b9f1cef9159ae4a4a502a0ceb5e102989882d91589f7be9514cefad8dd01d4e4ea9901ccaeb79114be8df2cd01b38b9df914a4ead9b5149cb4a6ad01a29eb7e90adb8e95c71dccedd1831dc4b79dfb0acaa1afb71dab9484e30ab0fe969f0aa8c7e3971d9aa79ed31cdfaab99b09e594cad709dcde97cf1ccebdd38b09c3bafeb71cb59ab9f31cace486eb09b2ce98a71afbedd6c30881d7e7ff07f9a1b4f71aeb80f0b307dffe9bdf1ad1ddd79b1ac9a7a49307cf91b5cf079494d0971a85f48bd319fdbdd8cb0783a7ea8719e49abfb306ea84d0ef06e1ce9de719d3add9a3238c9db781109287c8bd1089d195b522fbb0d0f10ff0adfc9d22e28db7d922d9d784d10fdfc1968d0fa4c4b0d52296a3ec91228dedb9890f93d7cac521f4ca9ff10efab4b1ad0ef1fdfea521e3ddb9e105b0d7edbf18a2b7a8fb189a80f5f3059feb87af1880dddcdb0586c7ee9704fe91bb8f17eff0f6cb21a8e0d4a90eaecae5e50ea694b2dd2197f3ee9904e4eea1f717d6cdddb3218fbdbb914f069bf740810391001605c80135e0a8f19f42d28aecfb5cb5cee4b369a7b0e08f01a9e09acadb01b6d1fcc6b7118fd8bfef1e81babbcb01848d9fb8b90190ff81b49501aae2c5abcd01b7d4a7a7a938e7a993f545d98b8fd15fbccf87896caeb182e561c1a4c8ed6eb386c4c9018896cabc81019588acb7dd169baea4a9238d90a0853cf0d497bd49e2b6939901afee9b908701bcdffd8be3179dd9859b248fbb80f764c8a4ebc371ba86e79f018b9dcaded701988facdab33ef5a9d9a14be78bd4fd65cacfccb572bcb1c89119a2aec6ff269490c2db018c9ff5bfc92751b513830302008901d9000604010301001503d9010ddaf7e7b10142d214e30a00061b010ac5b6cffd70fffde69325d5a9f7b10301d7c523fe0303170006039801088ffa94fb1dfa8983af21d99ad3970fce9db4cb0581c3b5cf1aebd2a4831ecae3f3eb0cbfe6d59f26d9e283f714cee4e5ab18adf6b59306a2f996c723cbaba4cb11c0ae85ff159fbfd5e70394c2b79b22848ff4f50ff992d6a913d8a4a69101cda787c51ef5d995c90ceadbf6fd10c9edc6e526b3fcb59918d8ebd6f106cdeeb8a50aad80888d20978ef6c115cab4f7c503bfb7d8f9079ec9a8e11d88d897950682a39ae91becb2899d1fcbc3d9850dc0c6bab902f3ecbbbd18ddfba9f11cbd8cf9d90ab28fdb8d24cc8b89e512c18deb9916a09fbb810495a29cb521bdd4aab90fb2d78bed1391e8dbd50186ebbd891ff6b8fae30debbbdc9711cacdabff27b4dc9ab31ce8829bb70add84fceb0ebc96ccd324a6a5bb8716cb94dcdf04c097be93089fa98dfb1e89b7fcaf13bcddfdb301b1e0dee70590f2aecf1afb819d8311f5c2cddd27dfd1bc9103c9d6fef919b3e5edad0ee78beeb124d19adce53ba09fcd16a5af8e810d9ff0bedb2389ffad8f26e990fcf714de93deab0bd8d58f8521c2e3fdb918bda5ae934f0694843ea903020089000003960008040100010007060103030303060500220101000100
      (by decide) ⟨262, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block7 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨211,1,false⟩],481,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block6 (.nil))
      20 1871 0x3c7c2e4e70140cf16ce0303008945d992febb1fd29aceb52ca0f984e70301c1ee279523000805b4010da8b0e68d01c0c5f4b90bcab7f59121bc94e7bd088ec693991e80a385c506b0cda29d1ca2aa94c91fb4b8d1b113cccddfdd1dd6bfe0b511eed4eee11a9acdfebd0eb2e38ce918bcd58dc10cd4ea9bed06e0f4e3831cd2d1d5af0582fbf2871af4d8e4b301c78a908f17b8e782bb21c2d9839315daee91bf18ecfccea70d8591dcd3178f83ddab0ba798ebd713d391fbb307eba789df11f5998ab7068dae98e31babc4c0ef0fc3d9cf9b19cdcbcff30de5e0de9f1691d9edfb0aa9eefca714b3e0fcff08cbf68bab0bde84c89321cfe1babf0a808bd7971ff1e8c9c306c499f59f1cb5f6e7cb04e6a184a31ad7fdf6cf14e488bde508fc9dcc9113868fcce9079ea4db950fca9deaf103e2b2f99d0deca4f9f50284ba88a10596c8c5891b88a5b7b503b8cfd48d19aaacc6b921d6a5d69515eebae4c11ff8ace5991490c1f3c50e9cccbadb02b4e1c9870cbed3c9df56e8d88b0982e1e7e71ef4beda9307a4e8f6eb1d96c5e99717a2d0b0ad0bbae5bed915c4d7bfb109dceccddd03e8f794f319dad4879f13e6deceb54f05fa9343eb0390000705b4010b01e70134bdecd1c70182fbd8bec37987b4e6bb20d5a5a1b75baac9dea302f8ba999f019ff491f39747c282ae936ee0f8a4d116aee8dfcd0cbac587c55af8b0f4c10195cdd5b1ad3d9bc5eca933a7a294a10181e58e819d3cb79498e5018af58085e1018180dcadd928cecce8d563a3f1a5c10af1e1e0bd7dbe88b54fbba9f5b176da9febef1ea890a6eb14b3eccee362f1d8bbdf019dc6fcf8cb4594edb3c73ba0c9dbbf0189deb5c8bb0a8db08cf958cb9bf9f54ed6f8a1ed019d94e48ee91dc3ded3a76c81cac0a30193a0c0b6e12769ce14af01d1000e05d3010803c70102da82f38b01428816ab0303008949e7d1a88f38f1ada9a135c08cc38b0301c69926d923000805ed01078aafb6990a8f84ef951098afe18d139d859a8922b4b0b6f502f5b4fdf108fedfefe90c83b5a8e5148190d4ad1785e68da91d8f90ffa12093e6b89d0ce7c0e3890fec969c8515f5c18dfd18fa96c6f9099ad8eab70c9faea3b312a8d995ab15adaecea7028188f9930585deb28f0b8f89a4870e93dedd831691ba88cb19968fc1c71f9fbab3bf22a48fecbb0ef7ea97a711fcbfd0a31885eac29b1b8abffb970dbbabd2f310c0818bef16c9abfde719ce81b6e306a1dbe1cf09a6b19acb0fafdc8cc312b4b1c5bf1ab28cf1871db6e2aa837cbca9fb048191e2f71398bcffe3169d92b8df1ca6bdaad71fab92e3d30fcbd5879112d0aac08d18d9d5b2851bdeaaeb8108b28595ed0bb6dacee911c085c0e114c4daf9dd1cc2b6a5a51fc78bdea1038ce5de990691bb979515a8e6b48118adbbecfd1eb6e6def521bbbc97f111dbfebbaf14e0d3f4ab1ae9fee6a31deed49f9f0ac2aeca8b0dc784838713d0aef4ff16d584adfb06f5c6d1b909fa9c8ab51083c6fcad13889cb5a903a8ded8e706adb491e31991c7a7a14f05fdce43820390001005ee01049ef0c0e705f48e91c90cd2eb8bc30349c2118c1400080286016aa99284f10191f6c181d53493e8b69d5be197b38174e6cbddf5019cb3fadad93ed1a28fa1669ed18c857a85a8cab701a1d2d7c79b43effefbe36bbdadf8c70184c2e2a3bb01ac9091a09f4eadb8d4e775fae7d1cb0199bdd5d5c3148dce8da763a8ac86ef018af5db83d301a3fb8faec71ecb87e6ab6de5e5dff30195b394dcd701a999ec9b8923e9e4d2ed7384c2ccb5019ad1f1c99906d9efaf8d2ea79eabf17dc1fca5b901a58faba29d0bf8cc9bcf33c5fb98b30182e0d991fb01aaae888edf1197a9889138e4d884f54ccbafc3a72762ad14810302008901da000604010301000903e8010fe996cae707cef3dc8902c4fbf4830342d810c0030300890303060007dbe8eaf30144dc15e90303008923d9dbadd74b889080d93d9bf2caf30301ce9425e603034100060399010ffac1d091108694edad109dbba7e510a98ec58110e3aed78d10ef81f4a91186a8aee11191fbcbfd12b588e58512c0dc82a112d882bcd912e3d5d9f5139df5ec8113a9c9899d13c0efc3d513ccc2e0f113d2acafbf13ddffccdb13f5a687931480f9a4af14bb99b6bb14c6ecd3d714de938e8f14e9e6abab168cf3c4b31698c6e1cf16afed9c8716bbc0b9a316f5e0cbaf1781b3e8cb1798daa38317a4adc09f1b8281ee9b1b8dd58bb71ba4fbc5ef1bb0cee38b1beaeef5971bf6c292b31c8de8cceb1c99bbea871dbcc9838f1dc89ca0ab1ddfc2dae31deb95f7ff1ea5b68a8b1eb189a7a71ec8afe1df1ed482fefb1ed9eccdc91ee5bfeae51efce6a59d1f88b9c2b91fc2d9d4c51fceacf1e11fe5d3ac991ff1a6c9b52194b3e2bd21a086ffd921b7adba9121c380d7ad21fda0e9b92288f486d522a09ac18d22abeddea922b1d7acf722bdaaca9322d4d184cb22e0a4a1e7239ac4b3f323a697d18f23bdbe8bc723c991a8e323cefaf7b123dace94cd23f1f4cf8523fdc7eca12483b1baef248f84d88b2494eea6d94f068eca41bb030200890000039700060401030302001b0101000100
      (by decide) ⟨240, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_64Block8 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨211,1,false⟩],433,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block7 (.nil))
      22 1049 0x53d0abb901738413ee090008120101c881a889016ef313cb0a000802de014bc7f895b72cf6f699f30186a0facceb67cff8d1a76586f791d346b5f5968f0993f19f8701818ef7cdc371e6b6cfe15395b4d49d15f3b0dd95018deeb78bd1018ba5b5cbfd6cd4b3d0b92fb2afd9b110e1addded27d7ab9ab50986a99ef162b0add1e943dfabd6a54196aa96d122c5a89b8d7befacce855d9eaad2c14df5e9d4df2fa4e7d99b0188ceec8c9369fdea90cf67b4e8d0fb48e3e6d5b70bc1e2deaf0183bce98ceb7494a88f8955c3a693c518a1a29cbd01909ca8caf90180f3e7cd9762a2e5d1d352faa4d3f12767bc15b901d0000b06b1010d04c4010604be0106000881e8a5e9013bc917ac030300893884a2ebd50cf791f1bb04a7dba5e90301b2db28b72500081d010bcaa995ff09fca8c0b103a9b895bb0305d7bd4684030317001003e80108c5b8f5ff068ea7e7b10b818787bb03609c12d4030300890303060006a48880bf013be917980303008945f7eb86b317c4ca81bd47f9c480bf0301b3bb289503034100060397010ad2f990d51de7e8f2e10486dda6f9179bcd898516f3db9bc10a8395b5cd10a7bfb1e503b6f9cbf10fafe9e99902bfa483a508e3cdffbd1bf8bde1c91bd0cbf4850ee0868e911584b08aa90893eaa4b501dbc7b1bb14f0b793c71b94e18fdf0ea49ba9eb0dfca9bca7018be3d6b307b08dd2cb1ac4fdb4d706b8b889ff19cda7ec8b1ff1d1e8a313818c82af12d99a94eb05e8d4aef70c8cfeab8f1fa1ee8d9b0ff299bb870381d3d59309a5fdd1ab1cbaedb3b71c92fbc5f30fa2b5dfff15c6dfdc9708d699f6a314cf8a93cb07dec4add70e82eea9ef0192a8c3fb6ab6d6b713ffa6b8c31aa3d0b4db0db38acee706fae7dbed1a8fd7bdf92ecbf29113c3bbd49d139bc9e6d906ab8480e50ccfadfcfd1fe49ddf890bd7d8b4b11eecc896bd058bbccad518a0acace117f8babf9d0b87f4d9a911ac9ed5c104bbd8efcd1e88ebc4d31198a5dedf17bccfdaf70acc89f5830aa49887bf1db987e9cb03d7fc9de316ecebffef10b4c98cf503c483a78109e8ada3991cfd9d85a516c4fa92ab09d4b4acb7039c91b9bd4f05d6bc45ca030200890000000396000b01ed0103030303060005aed3ebf362c7ceb99f7a92c583f734c4c181a31e8caa93ff7ba5a4e1ab0192f09bac834da297a9af2abb95a8850187d48ff5b1019f9f86c08959d182bdb54398ebd09101a0b1e69dbd1595de989572aed8e5c174d498a0a92f86949dd546d18ae8ad018386e5d9018db1eec8b547e3eac5e15faee190b919e0dd8de50199e0d9dcbb5492d5d9e76bddcca4bf268fc8a1eb0fd7b1b4c76cf0ac81f30184bba2cccb3eed9ec9f71c869cc8cd799f9795f90190ea8de0d14b9c89ddfd28b587dcd30185ce82a9ff62e780a8d52768c214d00302008901db0006040103010007060103030200210101000100
      (by decide) ⟨216, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block9 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨211,1,false⟩],381,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block8 (.nil))
      17 1175 0x63dbd3b5d34fe987d1ff2883f08ad71491a4a78332f3c1f4df1f80f6918b79baf789e365c8aba68f5bcf85b4a547dcb9d0d11ff7a289a90c84d6a5d52ae6f3f3b116f4a88fdd71aea988b55dbbdda4e14bb5e9b1c937c39dcdf50fde8686cd7e8ad2e2f91acdd7f0d506db8c8d8161958d85d94da2c1a28543a99bb09b2fb6cfccc707d1b8859f75fe84e1cb12c189efa70180edd6cbd35988bf84ab4595f3a0d73b9ccdaeed27aa81cb990181e482c3f16df1b6e09d63f890eeb35085c58adf468c9f98f5276086178801ca001801e20123d1fe9e890180b6b2ebcd31b7eea4d509f8cc81994d83ceb1ed25c4ac8eb15ae9beb8b933aa9c94fd61dcb6bbdf3a9d9498a36fc2a6c2ab4883849eef06eaafdec363cee4ac8714d09fe58f71b4d4b2d359cdd0868b328eade2cf67b3c08cd73ff49de99b0182ffa099ef5bbffdf6b30cc1b9afbb69a5edfcff13b4b1b2e17098e680a5219aa1b9ad7dfed686f13ce681c6c515a6dfa3894acbf1cd91238ccfa9d551bee9d0b729ffc7acfb5fa4d9d78337e5b7b3c76697d1daa93ed8afb6ed6d8ac9ddcf27618416f101ca00180595010b85c3d9df017df62bb00a00060596010ac7b190e711d7b2b1eb04b9b1b8f30bc9b2d9f713dbb5c48b1aebb6e58f0dcdb5ec9714ddb78d9b0ac5baefd311d5bc90d704b7bb97df0bc7bcb8e313d9bfa2f71ae9c0c3fb0dcbbfcb8314dbc0ec8718a3c1bcc903f5bfa2cd1295c1e4d519a5c385d905f9c2b4ed0d89c3d5f11ba9c697f906fbc3fdfd18a1cb9bb503f3c981b91293cbc3c119a3cce4c505f7cc93d90d87cdb4dd1ba7cff6e506f9cddce9189dded98d03efdcbf91128fdf8199199fe0a29d05f3dfd1b10d83e0f2b51ba3e3b4bd06f5e19ac1189be8b7f903ede69dfd128de8e085199dea818905f1e9b09d0d81ead1a11ba1ed93a906f3eaf9ad0abbebc9ef11cbeceaf304adebf1fb0bbded92ff13cfeffd931adff19e970dc1f0a59f14d1f1c6a30ab9f5a8db11c9f6c9df04abf5d0e70bbbf6f1eb13cdf9dbff1addfafd830dbffa848b14cffba58f1897fbf5d103e9f9dbd51289fc9ddd1999fdbee105edfcedf50cfdfe8ef91b9e80d18106effeb7850ab7ff87c711c880a8cb04a9ffafd30bba80d0d70f8281a199169282c29d19da8392df4f04d3e64b920302039300050299010d01e0012c84a7f6dd33e0e5e1f14399e1b8994af69fa3ad71c4d4bb9179a192a6a52dbaa9cd0889f894e10bf8978aab13d4d4f5bf238dd0cbe72aea8eb6fb51b8c3cedf599581b9f368cdfd909b70aabafbaf548cc984c75be986efdb6ba282c68372fec0b19711a0a1f5fb18fcdfe18f28b5dbb7b7309299a2cb3480b898953bdcf683a94b95f1d9d152f2afc4e579c0e4dcc901819da2c7dd08a9cacb85108688b69913f4a7abe31bd0e596f72b89e0ed9f32e69ed8b336d4bdcdfd3eb0fbb991429f9aaedb2763cd16c50302008901cc000604010300030304000a330102a4e594cb01018a8f2ade0b00061a012af590cf1a9b9ce4e108deb4a1cb0304f8c64a8303030089180008060100000303000005ad82839f0889f1cc9106b383929b0301808c14c31b000812010299ff8481017bf814b60303008903030600030303030617001e0101000100
      (by decide) ⟨190, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block10 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,2,false⟩,⟨211,1,true⟩],889,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      39 79 0x30336c225e8060006120138b725c80082030339f125af0c000612013bc92590008203033cb5258100820303030312000d26010b0401000100070601080801060601030303030305004a0101000100
      (by decide) ⟨444, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block11 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,2,false⟩,⟨211,1,true⟩],729,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block10 (.nil))
      47 72 0x1806010e1c010c1a01080e01080801053001820100070101032dda26ee0500060a01319d26ba00820303030332b226aa008203033381269e00821800570101000303000000000700
      (by decide) ⟨364, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block12 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,2,false⟩,⟨211,1,false⟩],619,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block11 (.nil))
      30 39 0x172601051e01121a01081201060101030100090a01060401060801030303030400390101000100
      (by decide) ⟨309, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block13 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,2,false⟩,⟨211,1,false⟩],505,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block12 (.nil))
      33 37 0xa2401100801081601121801081a01081401060f01080b01030303030305003e0101000100
      (by decide) ⟨252, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block14 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨211,1,false⟩],359,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block9 (.cons rankEightThird11component_64Block13 (.nil)))
      29 518 0x629010c0601053d0182030364bb5d8d00820303018d8f5ca500821200080a01070482010b04010603f0010301000503dc012101011103dc0102b7cdefdd0152b12d8f0303008900000392d794f50ce9a2be8106e1ccb89910b897e1a50dffb6fee117d682a7ed11ceaca28501f08af3910aa489fab913fad5a3c50df2ff9ddd17c9cac6e91590e9e4a505b2c8b5b118dfdf87c90981bdd8d50192ad819b0ae8f8aaa704e1a2a4bf0eb7edcdcb0bff8ceb8715d5d894930fce828eab19a4cdb7b708a3dfe6df11faab8feb0bf2d58a8315c9a0b38f1390bfd0cb03b29ea1d716dfb4f3ef078193c4fb16c6c5b1e706e8a482f360cdfd8b0ab799a69707feb8c3d311d583ecdf0bcdade6f715a3f9908304a38bbfab0df9d6e8b707f280e2cf11c8cc8bdb0f8feba99718e6b6d2a312dee0ccbb0380bf9dc714c69b9e8d04e7f9ef99189590c1b108b6ef92bd05fe8eaff90fd4d9d98509cd83d39d13a3cefca902a2e1abd10bf9acd4dd05f1d6cef50fc8a1f8810d8fc195bd16e68cbec910deb6b8e101809589ed12c5f18ab302e7cfdbbf1694e6add706b6c4fee303fde49c9f0dd4afc5ab07ccd9bfc311a3a4e8cf09b4949195138adfbaa10d8389b4b916d9d4ddc50eeac4868b18c18faf9710d1fed7dd4f03e6bd4e930302008903a4000c0601000000000303030306001f94a0c10101ac8d16d8030300890303061b00100101000100
      (by decide) ⟨179, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block15 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨211,1,false⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block14 (.nil))
      18 489 0x601010503f201172b010625010303029ca52fce008209000501011603e9018211a6e38acb0887f5f2bf0cf5f1b7a703d7849f9b04948e90df12a0f6edd3178ef2b2bb0df0859aaf019aba92870fa7a2eefb14959eb3e30af6b19bd70bb3bb8d9b0294cdf58f0782c9b9f7158fb296eb04ea90d0a512f6f9ad99399efd810ec687d9f50f8391cbb905e4a4b3ad0ad29ff89501b3b2e0890c89bdcce102ead0b4d507d8cbf9bd15e5b4d6b116a2bec7f50d83d1afe911f1ccf4d108d2dfdcc5039cc1d0d911a9aaadcd1697a5f2b50cf8b8daa90db5c2cbed0496d5b3e10984d0f8c91791b9d5bd0abbeecd95019d81b589068afcf9f11497e5d6e514d4efc8a90bb682b09d10a3fdf585078590dcf90e8bc58bb304ecd7f3a709dad3b88f3be6a08378f091c70f85d8eebb13f3d4b3a30ad4e79b9715aaf287ef0c8c84efe310fa80b4cb07db939cbf08989d8e8316a585eaf703e7abbadf11f49497d301cef2d18d0fdbdbae8114c9d6f2e90baae9dadd0be7f3cca102c986b49507b781f8fd15c3ead5f1059ec98fab13abb1ec9f6dd7bc870efac098fb1680f4c7b50ce287afa913e8bbdde34f02c4e951c7030200890000000395000b1c01081a011eb2189c0400102201061a01030306030005120121bd188200820303030900070601030302001d0101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_64Block16 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨211,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block15 (.nil))
      18 84 0x1612011269010e3e011f9dffff14cdb9e112bdabdb0302e79f1dad03030089030306001a0006010103000303060500050e017be854f104000e1901060f01018dd954ce00820700060601030302001d0101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block17 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨211,1,false⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block16 (.nil))
      21 135 0x56d010b018c010c01a2015b8fad8a8b8301108d05cf030300890f0005320109220102b8c19daf02b49b8b8166deaeab03018eff22a1030300891800063f010303060300071001030100050801084b0106230103eb80abff0380b3fcb1018091a9bb03019faf1ffc030300891900060801060100071e010e18010e1001030302000d0101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block18 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨199,1,false⟩],1041,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      27 110 0x3031dd0d1cadd015af71bba0c000c3c010de294dceb0157a21b9c0a000812011ed7eeb6f10155c01aff0a000a14011ce2d180830154c91af60a00081c010303030303000303030005d59ba69b0150eb1ad00303008900001a000906010200810000010000810900310101000100
      (by decide) ⟨520, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block19 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨199,1,false⟩],949,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block18 (.nil))
      30 1721 0x5010103028188c4a9e101cffbd88e856de1ffd6cd3cd593baf101808d808ea54f8093f2c902a5dec5999101f4d1d8fdb53fcf9e80c70ec2b1e4eb01e5a0e38bb301b493f6efd701f7cbe3c38b01c6bef7a7af64a59eeff73398b2d49b02aecce4ea9301fdbff8ceb7019ba6a096ff6a99b3fba301add1a0ced77cc4b4b2fb1aaadbfbc302a295f9bde76d93bec0f93c86d2a59d0292e583cbe501e1d897b08902a5908483bd01f48397e7e10191e9bfb0a960dcd394cd01e4d2a1f5df01b3c5b5da8351abdda2cb209ef186ef01a494bfe8817387d3cca501f6fda2adb7271ce50eef01e0000801e701019caac89db71dab8fe5f35a9a87deeb029688b88fa70290e6efc9d30191e7b7928f01ced6af8b874fd6f6d3c301adce8eebe12eced6b49d6bbdcead9502a7abfeddd102a28ab697fd01a38afde0b901dff9f5d9b160fabda1ed01d0959c88b55195e3d0f1018e84dbc9e90f85a392a509e3daccd101c5d28afd8d0282c182f6850183c1cabec101e1b8e2d6df62b9aa9f9b019fa8a2989320a8e9e0cf1b87a19afb01d6f5d1cbb70293e4c9c4af0194e5918ceb01f2dca9a58973dcf0edc501b0cbe8e6bd31ccb0aef9018fc3c8c79710c4908fd36ebba8a7f1271cb10ee901df000805ee011490a2e8db01229b10a90303008940b3bed19f68afd6ba9122e59ce8db0366d11ca322000603c20138eea7a0891ba7ce97c520eab7e6bd03a3deddf931b2f4d3a513ec9bcae119af8599d93cb8c7f19522bc8fb9dd04f5b6b1990ab8a080912dc1e2d7cd1b80dcecf93e8a9fc4b502fcedb3ad2686b08ae937cb91b6c71a84b8ae831fc7a1fcfb0280c8f4b7308fdee9e312c985e19f188befb0973b95b287d32198f9d09b03d2a0c7d709958a96cf2c9eccee8b19ddc783b73ce789daf301d9d7c9eb24e39aa1a73584e5e3c317be8cdaff1d80f6a9f7408ab981b32dc9b396df1082da8e9b15c5c3dd9338cf86b4cf1ed2cdfd97018bf4f4d306cedec3cb29d8a19b8717979bb0b33aa0de87ef3fe3c7d6e7229ceecea333e1cffa81169af6f1bd1bdde0c0b53ee7a397f12ca69dad9d0edfc4a4d914a2adf3d137abf0cb8d1dafb893d540b8faeb9105abc8da8928b58bb1c515f485c6f138fdc89ead3ec0b1eda520f9d8e4e132beba90bf14f7e187fb1abacad6f33dc48daeaf2b8387c3db0dbcaebb9712ff988a8f3688dae1cb06fda0ada92a86e384e52fc9ccd3dd1282f3cb9923c7d4f6f70680fbeeb317c5dd9a914f02b3f330fc0302039300062b010eafad81e10121cc10a3030300895fb8a196ed018e8bfd85a370b3b9a1e10364e61c9823000a0682010692af9107ac97bf07caf99503639a1c8211000805e7010998f98ecd018fa0a9e7a156f4c6fec901dcfbf7d79d01f2abe2dec133f8cf9d9502c087b0cebd0181d49d8d9101c4d7f5b9bb06a4e1f88f0292b3c3a9b75480afe88b69b09aefaf01efb7cbc88301b78be8dfab02bd9399b7ff01f79ba9f59738e896b3eb3cb3cb930186c3e4a3e7019bf3cfab8b02a1fb8083df01e9cf9d9b872b9c89d9db6e9fe2868501f4a792ded901bbfbaff68102c282e0ced512f887bbf90198ffb894cd60d3d5abf501e6db8684c902a9dedeb0f36babcaefc732ffe886ef01b98798dfc301fc8af18bed3dd7ddcac10180dbb5f6eb271ae50ecd01df000801e80102b2d8a5a4c301fefaca94af0197bf93f48763e1b8e3f301a7bd94b78f73dfb9a6fb0ca48386d3029ef6cb9abf61efcc80b52e91f0f0a1028d86ddf3f901d9a982e3e5029d84deb78101e9a783a6ed0181ebcd86c54e8df1f6b106cebcdc990299a184f08501b1e5cecfdd7e87f3bfc901c1e3cf92e5018e85f482d126cabde2a902b99d85f6957c9686dc8b48b8abcbf702a7ad98cfcf01f3cfbdbfbb02b7ab9992d70283cdbe82c3019c9287e29b68b4acd28701f1ddd0dbfd01bdfff5cbe956c4bfabc122e6e49bad01ac9088a5a378b2ad958f0281dbd19f85271aca0ec701e0000a01ea0101e7aaaebf8702c4baff9a8301b4c0bf97fb0291d18ff2f74eece0c9e301abfdb1a4df1c82f1a2d77993c1fdd301a7dbeaab910284ecbb868d74f1fb848501d282cbdf810f9e9cb5ed6caeed90e902a6d08ec6e139c4fde9dd28bee283a50185cfb2dea102bff0d4949952e5c3b79501da9cf5c68102b7adc6a0fd01a7b3869ef50284c3d6f9f102b38bffa7af4680eecaab0280a29080a31396ffa39f019aceb1b28b01f7df828d8767e4c28aff01c4f592e5fb01f3bdbb93b906b2aab6b501c0d3cbecad029de49cc7a90290e3bce75fa1b497e3018de9dcc5a12719fb0ebc030200890303030003031aaafecceb011f810ff80303008901c8858ae6ef018c80cae6c12ed5c3cceb035d851bce03030089029200390101000100
      (by decide) ⟨474, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block20 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨199,1,false⟩],861,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block19 (.nil))
      25 2362 0x303529ecab9012bdf11ad030300890188f0f1d7e554b3dccfab018ec8eedab90301839f1e8726000603c60115d3f1abd337f5a6daa70a84fd9bcf2ca6b2caa32c80df89c71588caaa9b20b1eaf9c309b9d69a971fc0f0b7af08c8dbd88313f1fca7ab3693b1d5ff35edde95a31ef5c9b5f72a9eea859f13a6d5a5f324b7affd9d0dbf9b9df118e8bbed9901f0a78ded01cad3cd9123ec88fbe52f95a9cb8d189d94ebe12ea4af88f917ac9aa9cd22d5baf8f50bdda699c90bb7d2d8ed2dd98887c13982a8d6e9228a93f7bd08e4e392b12b8698c18536afb990ad1fb7a4b1811f91d0f0a50899bc90f913c2dce0a135e4928ef512d1e29e8d34f397cce10782ee8e8929a4a3bcdd28fecffc811286bb9cd51dafdbebfd06b7c78cd117c8a1e3fb508d84cf0bf9add3f72e9ae382cb2df58fc1ef16fcfae2c322a69bb1eb0bae86d2bf21b5a0efd70abd8c90ab15e6acdfd33887e28ea737e28ecdcb20e9f9ee9f2c939abdc7159b85de9b26abe0b5c50fb3cbd6991adceca5c103e4d7c69503bf8485b925e0b9b48d3189da83b51a91c5a4892ba29ffbb314aa8b9c871fd3abebaf08db978c8319ebf1e3ad02f3dd84811484b7dbab4f0389de34870390000d05ef01d484a6e7012b9411a503030089449f95b8bb6ce7b6f4b50197be99a6e7030181bc1dfa2300061b010badce91b118e2d7c99f1bba8cd4b5030384b533f0030317000805a40117e4b1ae9774f284a1d312fbb2c0cb708985b48709a9b4e5b366b787d8ef04c0b5f7e761ce88eba3028bf6c1815f99c9b4bd0299b4ef9bb55ab0cac6f1028fe2f1c09d50deccebd9028af9f2d2d14bf5cdfe8d01f2ecf8aed533e8d3da9101ee83f9c1892effd4ecc501e4b1fbe5f125add791ad01dfc8fcf8a520c4d8a3e101dd94bdc1bf1e9098ecfb01d8abbed3f319a799ffaf01ced9c0f8db0fd59ca49701c9f0c28b8f0aec9db6cb01c7bc82d4a908b7ddffe501c2d383e6dd03cedf929901c09ec4aff7019a9fdbb301bdea84f9912722b00fcd01d7000708ee0103030013c3df92ef0128f411880303008966abd8b5a3779a82b8cd019e8a8f92ef037adc1dc626000603c50129ba9ec2e51cf29698b103e285c3c932addce5952ed992dd9122918ab2dd0980f9ddf537ccd0ffc13996fb91e92ccef2e7b513bee292cd06f6d9e89903a28fe09531ede781e118ddd6acf90c95ce82c505f1c9edab34bda18ef71bad90ba8f0ee5888fdb0b90be87d739dc95a9a320cc84d4bb1483fcaa8715cea6bcaf09869e91fb2b89ed89931ec1e4dedf1aed9ad6db0ea592aca730a8e1a3bf23e0d8f98b3587dfdab728bfd7b0830fafc6db9b02e7beb0e73aa6d3f4e32ddecbcaaf14cebaf5c70886b2cb9309d0dcddbb389cb3ff871f8ca3aa9f12c49affeb0eefd0f7e702a7c8cdb324ab97c4cb17e38f9a9711bf8b84fd04f782dac926fad1d1e11ab2c9a7ad16ddff9fa90a95f6f4f52c99c5ec8d1fd1bdc1d9219be7d48114d3dfa9cd36d7aea0e52a8fa5f6b126badbeead19f2d3c3f962c2ef912fae9a90dd298a95fbc31cc28dd18f03b1fcfca731fdd49df32ea98a95ef21e181ebbb08d0f196d3379cc8b89f30f8c4a38524b0bbf8d10ba0aba3e939ec82c5b533c7feb09b26fff685e720dbf1f0cd4f02f09633980390000603c50103030000030315b0b7b5830127cb10f903030089458d8eb1a7018cbbe79f892ee9a2b5830376e31dae03030089000032eda5edc12da6a1a99d229898a0d51cd193dcb16dfd86fd379ee0dad92c90d7d29126c9d38ded14defbe9f50f97f7a5d10489ee9d893abad1f0e51ed7bb9bb11990b6d78d0e82adcec508bba98aa123d3daf48f1e8cd6afeb12fecda7a30db7c8e2ff2dcc9aa5cb288595e1a71cf78cd8df17b08894bb05c5b0f0c33bf694c49f30e88bbbd72ba186f7b30fbdf0a1ff09f6ebdddb3ae0caed933599c6a8ef05a0c581ab3bd1a8d58730c39fccbf2afc9b889b0f9984b2e709d1ffeec33abbdefdfb34f4dab9d7238a8395df1dc2fed1bb12b4f5c8f30cedf184cf2d82c2c79b27bbbe82f71cadb4faaf16e6b0b68b31fee29ff92cb7dddbd521a9d4d38d1be2d08ee93bf7a1d1b536b09d8d912ba29484c925db8fc0a513f0b89cad0ea9b3d889039baacfc139cc8ea39d1de8f7cde918a1f389c50d93ea80fd07cce5bcd922e597a6c71d9e92e2a3129089d9db0cc98595b72cddd6d8832796d293df1c88c98b9716c1c4c6f331d9f6b0e12c92f1ecbd2184e8e3f51bbde49fd136d69689bf318f91c59b10afdb97894f02e4a932ed030200890000000001bfa8bc84914addfbb1f5018b938b9bbd16c8cac9a122e8a9ca9501d7e7fa85f902989d89efc101a3d2c99da501fe92b1bb970189c7f0e8fb01c9fd80d2c355b2c080a761d29f819b0296d1efbcff2dbcee98c701e2bcbed4ab529c8b9ba302879bdbd7871e86dab2cf01d386aaeeb301dfa689efa76adbc99d8b01ab90d986d336c698b4b701918680d2a91cbbc0808d5cf0cfe9d50291f0a0a5b9029e8fffa6ad01a9c5bed49101e9facebdd975b08debbd01cfeff689af5ba5b5b793019bdac5a0db279084cebf0181cfececb10d85ac9a9567c594b887271fe20fa005a5000801e70103035ebaf4df9501ba94b5a2894491e785f1019feba7c8e50fbfcbd3a96b998c969d02a2cc8d9c8550effebcf90295b7c6afb343dbb7d0a701fb8eb8d68f29b2a9f78301c6bc9da3c702a295dde6bb01ac938fcaa30287ecd08d9728c5cb8bef01849f8bcee30e9cbdb2cb69f5fdf5bf0286fff1a28335a3e2c2f701ecd6e3c8df1afad4e9d301dfc29cdc8d0de68dfd8101c5998f82e902a0f2cfc5dd0190c6f3d0a101eca0b49395769de5f6fd01d1f7a6b9f169899f8aab01c4e2dfcd9f4ee091b18701aab9d1f3fb41cbcac4b5019da58b87a934b783d7e3271f840f9301df000801f701029db6ce9c8b01b7efbffc97029c8cd1e8af01b6c5c3c8bb0299b8d980f701b3f1cae18302988edccd9b01b2c7ceada70297b9deb3ad01b1f2d093b902968fe1ffd101b0c8d3dfdd0293bbe9989901adf4daf8a5029291ece4bd01accadec4c9028bbffee1f101a5f8f0c1fd028a9682ae9501a4cef48ea10287c289c6dd01a1fafba6e90286988d938101a0d0fef38d0285c38ef993019ffc80d99f02849992c5b7019ed284a5c30281c599ddff019bfe8bbe8b02809b9daaa3019ad48f8aaf01ffc69f90b50199ff90f0c101fe9ca2dcd90198d594bce501fdc7a4c2eb01988096a2f701fcf2a6a8fd271ed20f8d0302008903030301f6002e0101000100
      (by decide) ⟨430, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block21 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨199,1,false⟩],761,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block20 (.nil))
      29 1903 0x1db8cf3f0f95fbad4b1fd5bffc0aa8501d496cbe18951ce84929d01c9e58fc9a101c6a9fbc1a94ad7dc82ad0ceecca2ef018585d7d9f30181cac3d1fb05f8a492ff779987ba9301efb092f19701ebf4fee99f70a2dfaaa35884d2f2db01d09bdea9df01cce0caa1e7518eaae2eb01c2af8e89ff46dceecb8343a1dac38b01bbb8e5fa8f7dcfd69ad101fdb6dbd501f2abcdc9dd76d9ae8ae101e7fa91b1f56ca7f1f2f968ecddeb8101e183e9a28501a39ad9c2c727c8ba83cb248da5fbd3019ca4b1b2d75ebba1d39901d6d2ad8a9d0198e99daadf272fa110ec01db000705c1010703d1010803cf0106000affaeecc70135f112a80303008926ed9fe39b018ba997a5d561e5bcccc70301a1d51fdd26000605b2010892b4fbad2ca0e9ccd90de7bfc7b131f5f498dd1991d4dfb909f4ffdce51ee6dfabbd0fca8aa8e907e58ad3d12bf3bfa4fd0dba959fd531c8c9f18118e4aab7dd09c7d5b5891eb9b583e10f9ce0818d21a3faa9e31287a5a78f26f984f5e717dcaff39332a39a8def2386c58b9b04cd9b85f328dbcfd79f20f6d0828711d9faffb326cbdace8b17af85cbb731f5efe69322d99ae3bf049ff0de9728aea5afc3209bfbb2cf10ffa6affb25f185fed316d4b0fbff319b9b96db21fec6948703c59c8edf27d3d0e08b1feed18af310d1fc889f25c3dbd6f716a786d4a330edf0eeff21d19becab0397f1e78327a6a6b8af0682b78d852a90ebdeb10bd7c1d9892fe5f6aab51781d6f19107e581eebd1cd6e1bd950dba8cbac105d58ce5a929e3c1b6d50baa97b1ad2fb8cc82d916d4acc9b507b7d7c6e11ca9b795b90d8ce292e51f93fcbbbb0ff7a7b8e724e98787bf15ccb284eb30939c9fc720f6c79cf302bd9d97cb26cbd1e8f705a7e2bdcd29b6978ef90afced89d12f8ba1dafd0de7b2afd331f5e780ff10d1f7d5d54f03e58036fa0391000c05fb010601000505f70101f4c5dabc8d6bbecadae160b38cf28901deaedeeadd3f90d3b88101bd8ca5b0d501b280e7c7fd28f9d7e6d101ebb8f1cffb62b1e1eecf57a6a485f701d5a1f5fecb3683eacbef01b3ffbcc4c301a8f3fedbeb1feceefabf01d99f9ff7d750989096ab458cd2add301c388a4a6a723ea98f3cb01a1e5eaec9f0196daad83c70dd39da29b01d092b78bc5478ba7aa993bffe9c1c101b9fbbbba951addb087b90198d982808d018dcdc497b504c6b4b68901c785ce9fb33dfebebe8732f380d5af01b0eed2ce836cab8addad01eaa6dcd68101a5e394e5ab2728f7109c0302008901e000050493010060d8c4e30131d4110900056501369c8cbe870194e9ad8ea967a79484e3030194fe1f831600061b011789dbca9505a9d09afb01e39adea90303befb35de030317000a03c50105fef1aba90130cc11ec03030089018ffdcc839514dfa2d1fb3d80c1bba9030191e51ef424000603c8012ceacdc9a331cf9995b7058f88cfdf09f3d49bf321eace98d726cf99e4eb3098b0fd9334fcfcc9a70beacfb7bf10cf9b83d31a98b29bfb1efcfde88f6ad086f305cf9bd3870f98b2ebaf13fcfeb7c316afa49dcd1b93efe9e124dd87828929c1d2ce9d0bafa4ed811093f0b99519dd87d1bd1ec1d39dd12bb8cde9e9309d99b5fd03dd88f0a508c1d4bcb920b8ceb99d259d9a85b12ee6b19dd933cafce9ed1fc1f9a4a124a6c4f0b52defdc88dd32d4a7d4f114c1f9f3d519a6c5bfe922efdcd89127d4a8a4a534cba2f0bd03a6c6ded10cefddf6f911d4a9c38d29cba3bff12eafef8c8501efdec6ad06d4aa92c10986cff8cb0deb9bc4df17b4b2dd871c98fea99b348ff8a5ff02eb9c94930cb4b3acbb1198fef8cf1e8ff9c4e722f4c590fb2cbddca9a331a2a7f5b7138ffa949b17f4c5e0af21bddcf8d726a2a8c4eb28d4ceaaf52db999f7897989b1b105ddd4fdc51dd4cefaa922b99ac6bd2c82b1dee530e6fdaaf93399a3918301f4c6ff970bbdde97bf10a2a9e3d312d4cfc9dd17b99b95f119ebc0fbfb4f03b5b135c5038f000a03c801050101030b8ac681df012dcc11c40303008925b9d396d308d29d859d02f0df81df030188e51eaf03030089000030b099aab519ccb19dc124889e9fd90da4b692e50bb8a88aa12cd7fd99ad3793ea9bc520b0828ed131cfc081f91aebd7f58525a7c4f79d0ec3dceaa90cd7cee1e52df7a3f0f12fd3d78921cfa8e695169db4dfdb37bd89eee709f5b9d4ff2b958ee48b29a980dbc712c598ced31d8185d0eb069d9dc3f717bcdbb79f58f3aaab0b94e0acc32cb4b5bbcf2ac8a7b38b13e4bfa6971ea0aca8af07bcc49bbb19fba8e6a70397c0d9b30dd3addbcb2ef382ead72d86f4e29316a38cd59f20def9d7b709fb91cac31b9acfbdeb04b6e7b0f70ef2d4b38f3092a9c29b2ea69bb9d717c2b3ace321fea0aefb0b9ab8a28737ec81b7cd218899aad92bc486acf114e09e9ffd12f49097b93493e5a6c506cc958cdd27ebea9be90187eaf39122a7c0829d2ce3ad84b515ffc4f7c11493b6eefd35b38bfe8907ebbbe4a1298b90f3ad1dd99cecf306f5b4dfff11b1a1e29732d0f6f1a330e4e8e8df1a8180dbeb24bcedde830dd985d18f02a791cad523c6e6d9e12e82d3dbf9179eebcf850becf7c8cb2d8cccd7d721dad8d19d4f039aaf34cc030200890000030303c100330101000100
      (by decide) ⟨380, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block22 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨199,1,false⟩],693,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block21 (.nil))
      23 2507 0x603cb0109d5d9c78101409513a6030300891993ceab8d10bddaa58362848ff7810301c0bf21b623000603d101000025f1f4bfeb0a8bd891df5ff19bc7139aa6d3bb12fd8e9eff25b7c3d6f31c8bdce0db25c0b2cf1bb493c3a72deec8fb9b24c2e2858308dcc5d6f708bfada2bb1af9e2daaf11cdfbe4972488b19c8b2da5cbf88511bfafc9f90893c8d3e11acdfe8bd51ab0e5d7992ceb9b8f8d23bfb498f507d997eae922e7eafbc10781cecdb52bf6b9bd9d10909d8f910ff384dad522adba92c91981d39cb12bbc88d4a50deca982b920a6debaad16faf7c49529b5acfc89299894c7cd0db1f899c1048691a3a916c0c6db9d03aec885f515e8fdbde90cbd96c7d11ef7cbffc51edab3cb8902f4979cfd27e9828ce50c82e5ded915a080bad327dab5f2c71eaecefcaf02c8b2cea302ab9a99e714e5cfd1db0bb9e8dbc31df49e93b70ae29fbe8f1d9cd4f68313f0edffeb26aba3b7df268e8b83a30aa7eed5977c87deff13b6bd96f31cd3d7f2ed6dbbc4e125e2a6b4c909fc8a86bd09def1d2811c99a789f512edc093dd25a7f5cbd124bec1cb12def3f9bf09b38d83a71bedc2bb9b258add979509a4c0e98912c1dbc5834f04d4e239f2038e000803d2010503ce010706010303030306000de2cdb989013eb312fd0303008964a1f4b5f50187eb9b9b6082c7c9890301bb9920f029000603c201108ec5b6c305efffb3d7219bd6abff16fd90a99313cd9598f709aecf968b24daa68eb31abbe08bc71acab4dddf10abeedaf32bd7c5d39b21b8ffd0af1e8984c09313eabebda72f9695b5cf24f7cfb2e307f3faf2ad2dbe97edc119818be7e90ee2c5e4fd0bb2cad4e1019484d1f51cbfdbca9d12a195c7b112afea99c90891a496dd23bcfb8f85199eb58c9915eeb9fbfd0bcff3f99126fbcaf1b91cdd84eecd27a7c8e8811d8982e59508cbf6dfbd2e9693dad12ae698cab520c7d2c7c90c8ac6c1f101ec80bf8501fad5919d27c4f28cb11387e686d908e9a083ed05b9a4f3d12b83c1eee516c6b5e98d0ca7efe6a11f8cfea3eb14eeb8a0ff31ac9ba725fbc996bb22cbce869f18ad8883b303effbfddb29ba98f8ef29c8edcb871faaa7c89b0aed9bc2c34ed5bfd72d87bdadbb22e8f7aacf0eabeba4f7048da5a28b16f2b3dfd50cd3eddce927ffc4d5911de0fed2a51ab183c2891092bdbf9d2bbe94b7c5219fceb4d9049bf9f4a329e696efb715a98ae9df0b8ac4e6f31defd3a4bd13d18da1d126b69bdf9b4f04b1cd38f8038f000a03c20108b28689b7013dc712f30303008960dde79acb2ccaa2fca53f8ae3e9b70301b8d720de23000605ac012da5c8f0fd27ea96ebe91cf3b2e1c117b880dcad2ca9ede6c926eebbe1b51bf7d7d78d16bca5d1f92ab2b7d1e124f785cccd1a80a1c2a514c4efbd9129b6dcc7ad23fbaac2991984c6b7f113c994b2dd28f8ef829323bdbcfcff18c6d8f2d7138ba6edc327fd93f7df22c1e1f2cb17cafde8a3128fcbe38f2685dde2f720caabdde315d3c7d3bb109895cea7258a82d8c31fced0d3af14d7ecc9870f9cbac3f3209fbba4bf1ae4899fab0feda595830ab1f38fef1fa3e09a8b19e8ae94f70ef1ca8acf09b69885bb1dacaa85a317f0f8808f0cfa93f5e707bee1f0d31cb0cefaef16f59cf5db0bfeb8ebb306c386e69f1bf2e1b5d516b7afb0c10bc0cba699068599a1851af786aba115bbd4a68d0ac4f09be50589be96d118ffd096b913c49e91a508cdba86fd03928881e91883f58c8512c8c386f107d1defcc90296acf7b517c687c6eb128ad5c1d70793f1b7af01d8bfb29b16caacbcb7118efab7a3069896acfb5ce4a7e7168cbef79d10d18cf28905daa8e7e11ef6e2cd15ced1b28310939facef25c2f9fca54f04aa8538da038f000a05ae012fc39f91a752b1e08da301988ee2859b01bafda381977b9dda9583019e8c9b90ff01e3e99d88f718cfd0acf32a86f0eaf14cf5b1e6ed0192d2b3dee501b5c0f4dae175e1abeecd0198cfeceac901deaceee2c11393a286bd1f8e949e8541fcd59a810187d9d791f901aac8988df56ae8cfa1e1018dd7909ddd01d3b49295d5089ac5b9d119d1e5f7cf3cc0a6f3cb01829da8ebc301a58be9e7bf65aca0fbab01889ae1f7a701cdf7e3ef9f02de97939b1495b7d1993783f8cd957ce0fac58d019fcfbbc18901b186dbff8701d3f59cfb8301e5acbdb9812731c811860302008903030301e3000503c6010f9690e88b013bba12e00303008965eedcc98f0188ccccb8a1018fc5e2e88b0301b2af20bd25000603c40111c09fbd9909d3c9ac952af98cfa8d238cb6e9892cebf883f524ffa1f2f115a5f5d0e90db99fbfe501c5c9b1ad2ad7e390a91afeb6eea11391e0dd9d1cf1a1f8891584cbe78505ab9fc4fd2ebdb9a3f91287d6a3b70a9b8092b32bc0c3e0ab23d3edcfa72db3aeea9325c6d8d98f15edacb7870e80d6a683028d8097cb2b9f99f6c71bc5edd4bf13d997c3bb1db8d8dea715cc82cda305f2d6ab9b2f84f08a971396c3eff30ba9eddeef2ccfb1ace724e2db9be32ec29cb6cf26d5c6a5cb16fc9a83c30f8fc3f2bf039bede4872cae87c3831cd4dba0fb14e8858ff71ec7c6aae316daf099df0781c3f7d73093ddd6d313ddfad6910bf1a4c58d2d96e8938525aa9282812f89d39ced279cfd8be917c3d0e9e10fd6fad8dd03e3a4caa52cf5bea9a11d9c92879915afbbf6951f8efd918117a2a6fffd07c8faddf530db94bcf114a5b1bcaf0cb8dbabab2dde9ef9a325f1c8e89f2fd18a838b27e4b3f287188b87cfff109eb1befb24e7beaeb91cfae89db50da1bbfbad05b4e5eaa919fdf2d9e712919cc8e326daa9b8a14f04978e38a00391000a03c401049ef1e491013ad612d6030300896abb91b5dd5cfbb5ccb31efebcc4910301b08320ac03030089000007bdf0de9b27f8ffe2cf068db5bfb726c8c4c3eb03acbf81ef23e7ce86a301fc83e38b22b792e7bf2cbacfdf971bc4eacdcb2b8a94c0b31a94afaee728a99e82eb17b3b8f19f26f8e2e4871682fdd2bb0dc88b89d52e839a8e890c97cfeaf12cd2deefa509b6d9ada929f1e8b1dd08869e8ec528c1ad92f90193f5f4d121cf84f9853194aeebed209ec9daa12eb3b8aea51dbdd39cd92d82fd8fc11c8d97fdf519dcbfe0c908e6dacefd18ac84c1e507b69fb09915cb8e849d04d5a8f2d1149ad2e5b903a4edd3ed0da8aacbc52de3b9cff90bf7eface12cb2feb1950996f8ef9929d287f3cd07e6bdd0b528a1ccd4e91fe6da8c830ef0f4fab71eb69eed9f0dc0b9dbd31bd5a8afd70adfc39e8b1aa4ed90f309af87ffa713b2c4f6ff02bcdfe5b3128289d89b018ca4c6cf0fa1939ad32fdca29f870df0d7fbef2eabe780a325f0f4b7bd14fb8fa5f124c0b998d913cad4878d21dfc2db9110e9ddc9c520af87bcad0fb9a2aae106feafe1fb27b9bee6af05cdf4c397268983c7cb1dce90fee50cd8abed99049db9a4b34f04908a38840302008903be0006180114160103030200130101000100
      (by decide) ⟨346, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block23 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨199,1,false⟩],643,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block22 (.nil))
      22 1447 0x506010701f20101b2a9dab1b550ed82d7a95f95cee59101cefaf2cd85018a8fb38ec928d2dbb4bd36fba7c2a501a6e0cbaa9976829fbd9314c5c7e38722ee93f0ef0192d3b7d8e34de7f89aa701bdcd9c829b01cbf5e890836ab990b5f701ced5a596cf6d98cdbcc37bc199caab1a84c1f09f01a6bafdf3e344fea699d753a6f2a7bf01c38c968fb30192adeaa2ad30f192c8a13f99ded68901aeff82bdfd6a93c2ffc108d6eba5b516ffb7b39d0186e4db9b915686afae8b01c5ebd395ff02f2a3e1e772d7c7c9db41f99bdcd501b1debfc4c901818093d7c32740a2129801d8001a09820106caf88df1013f9a13fe030300891fa8bef4bd3980d1c9d33e92a28df10301bdd022cf23000803c9011e8b8edfbb0ad2acecef0ef198bdd726c8e6818b1bcddbb08f0894f9bdc30cb3e58eab248bb2d1df16d2f4d1b7039a92deeb07b8feafd31f90cbf3871495c1a28b5cdfafbf04fbcb80a71cd398c3db12f6e7cab52aceb58de903dcf1a8d11bb4beec8510b9b49b89289181debd019fbdf9a518f78bbcd90bbecdbcb123969affe527b586d0cd13fca4de8109819a8d8520d8e7d0b924f7d3a1a111bef1aed527dec8d6a914a5e6e3dd18c4d2b4c5058bf0c1f925a195a6fd11e8b3b4b116879f859902cebd92cd20a6aec8a50cedccd5d9118cb8a6c128e485e9f51de8fb98f90ab099a6ad0ecf84f79526a6d2bac91ccaa1c1a30991bfced70db0ab9fbf2587f8e2f31a8cee91f706d48c9fab0af2f7f09322cac5b3c7159287b39f01d9a5c0d305f89191bb1dcfded4ef12d4d483f32aaca1c7a703badde28f1b92aba5c311b5faac9d298dc7efd1029c848ab919f3d1cded0ef8c6fcf126d094c0a52aef80918d17b69e9ec10dd9eda59b25b1bae8cf29d0a6b9b71697c4c6eb0cbb93cdc52492e190f91ab6b097d34f05abed3bfb0390000e03ca011288ecf6a5013fe813e70303008959d0e9c1e165e2f7a2ef4decbb96a50301bfba22a723000805b90108918df0f729caf0a1bb14d5c4fec30a9aefad8701e9fb97db23a3ddc89f0eaeb2a5a703f3dcd3eb21908de7a316d5b895e701e08cf2ef2399efa3b31ae8fb8e8710aea5bccb27adb29bd31cf2dcca9701db95e0b92394f890fd0e9fccee8503e4f79cc927a8bb899d1cede5b7e107f8ba94e929b29cc5ad1ada95d6e5109fc085a9279ecce4b11ce3f792f514b382fdc909f8adac8d20f7ba8b9516bce4b9d920e3ddc1bd16a987f08101b3dccd8922edbefdcd1abccae8a11081f596e5278181f5ed1cc6aca4b10deea5b5e903b3cfe4ad1ab2dcc3b50ff886f1f907c792dccd2980f58d91148bc9ea9909d0f498dd1aade5b0ff0ff38fdfc326f29cbecb1cb7c6ed8f1486d2d7e309cbfd86a720cb89e5af1690b493f307b8ada5ab28f28fd5ef13fce4b2f709c28ee1bb01919acc8f22cafcfcd30dd5d1d9db039afc889f13f7eda0c109bd97cf8520bca4ae8d1681cedcd10dd0dac7a5039684f5e91a9591d4f10fdabc83b520b7ad9bd715fcd7ca9b0187aca7a322c18ed7e707a9c7ee8928e3aa9ecd0dcbe3b4ef4f059bd83bb603020393000c02bd011a9fd5fe9d01a5cf98f1b10abcaf83d90195ebf1f6ed01c3eed8f8d176a5a481e501b48bb1fe8d66c1fd87a101ac99dec0eb5ed0a9c9ff019cb6b7c6a74eed82cfbb7cefe9d19f2fa6b4dab36d8cc2d6db1fc38ddfef1e9bfff28701a9cbc2e59b0eb8d8f7c30199e89bead701c7eb82ecbb7aa1cdf5cf01b887dbf1f76abea6fb8b01b09688b4d562ccd3bde901a0b2e1ba9152e9acc3a50180ec93c58933a2dece9d7188eccac523bfb7d3d96997998da31bcde496b759b3f292df0beabd9bf351c29ed5bd03f8e9ded149d0cb989b273be711ee0302008901d9000604010300030304000850010303060002ecc5c2a7013fce13c6030300896cd0abfdfb04a0c7a6f55bce8ee2a70301beea21ee2700061d01000007e59af9f127f8f1e0df1cabe7c6f50304f4843ad2030300891b0006040103030200210101000100
      (by decide) ⟨321, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_64Block24 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨199,1,false⟩],601,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block23 (.nil))
      17 1821 0x6060103030303060009de8bd8e1013ce514e00303008927ccf891ed12afd6daa356939c88e10301b6b123f929000805af0115f684cb8b15c6eda5ff14e8bedbe714b9a7b6db12cdb2fd9f129e9bd89311bfed8dfb1190d5e8ef0bfc8fe1c70bccf8bcbb0aeec9f2a30abfb2cd9708d3be93db08a4a6eecf07c5f8a4b70796e0ffab06ff95ace506cffe87d905f1cfbdc105c2b898b503d6c3def903a7acb9ed02c8fdefd50299e6cac92585adc9a124d696a49523f7e7d9fd23c8d0b4f121dcdbfbb521adc4d6a920cf968c91209ffee7851191c3f69910e2acd18d1083fe86f50fd4e6e1e90de8f2a8ad0db9db83a10cdbacb9890cac9593fd0797cf8cd506e8b7e7c9068a899db105daf1f8a503eefdbee903bfe699dd02e1b7cfc502b2a0aab9029ad4d7f301ebbdb2e7018d8ee8cf5df7c3c326f290908726c2f8eafb25e4caa0e325b5b2fbd720a0ecf4af1ff1d5cfa31f93a7858b1ee48fdfff1cf89ba6c31cc98481b71bead5b79f1bbbbe92931ba3f2bfcd1af4db9ac11a96acd0a919e795ab9d17fba0f1e117cc89ccd516eddb82bd16bec3ddb116a6f88aeb15f7e0e5df1599b29bc714ea9af6bb14d2cfa3f514a3b7fee9148becaca34f05c3f93ea20390001005b00158d4ba89679f8fc1cd6eccc4cad50fb3becc990184d4e3e5ed25bbdde7b12ce992f0b90193afcdf7fd63e38af8df04ca84faa30bf7ba83ab72bdf58aef21ffd99ec30188c694a687018ff3c9af8f30dac3b0d36498b6f08b04ffb0f1cf0cace5fad772f3a1829b22b58595ef0188fbc09db30190a8f5a6bb318fefa7ff01c3aca8e16889e7b0a56fb79cb9ad109e96baf10185bfbbd4c526a6b5d6892dd3eadf9101949aa5e6d564cde2e7b705b4dce8fb0ce291f28373a8ccf9c743dc89faa901aaa2c581ed7ad68282cf2748b412db01d000140984010eb4c3908f013ea114d3030300894792fef1c33f84fcd0ad3db5afb08f0301bae523e323000803cc0118f2ad98c520d290b39107dfc5bca90fbfa8d6f50dec87aff115cbeacabd258bb0ffd504b982eea12091cd8ac927f1b0a5950efee5aead16dec8c8f9158ba7a1f51ceb8abcc103f8bfc5d90bd8a2e0a523e19d83cb038eeef29712ceb5a7af1aae98c1fb18daf79af720badab5c307c88fbedb0fa7f2d9a702ceabc9cf0aae8ee49b19edd599b321cdb8b3ff1ffa978cfb27d9faa7c70ee7afb0df16c792cbab118cebadd718eccec8a328ac94fdbb07d9e6ec870686c5c5830de6a8dfcf1da5ef94e72585d2afb318ac8b9fdb208beebaa70799a3c3bf0ef986de8b0da5e5b7871585c8d1d324c58f86eb03f2e0f5b71bfbdb98dd23dbbeb3a90ae8f3bcc112c8d6d78d10f5b5b08918d598cad52894deffed07c2b0eeb9239afb8ae102c8ccf9ad128893aec519e7f6c9911894d5a28d1ff4b8bcd90781edc5f10ee1d0e0bd26eacb83e306989cf2af15d7e3a7c71db7c6c2931be4a59b8f23c488b5db0ad1bdbef312b1a0d9bf028889d0e509e7ecebb119a7b3a0c9218796bb9510ddffb2bb18bde2cd870894cbc4ad4f05bd8a3dfb0391001003cc011281b7b4a3013ee614ba0303008941b188a7c7488ee09ce91884f5b4a30301bcb323b7030325000603990104d4dfeda112958df9fd03ffd09bb511bffea89102d5b0f7dd1095df84b90280a1a5f10fc0cfb2cd27eced84d50c978199b12797ddb2e90bc1f1c7c525edbe8f910a97d2a3ed2598aebda509c2c2d28110a2d9d8af1de387e58b0fcdca86c31d8df8939f0ea3aae2eb1be3d8efc70dce9b90ff1b8ec99ddb0aa4ccf7e317e4fb84bf09cfbda5f7178febb2d308a59e829f15e5cc8efb07d08eb0b31590bcbd8f27becdaecb0be8e1c3a726e9bddcdf0b93d1f1bb25bf9eb98709e9b2cde324ea8ee79b0994a2fbf721c0c0cdff05ead4e2db20ebb0fc930595c590ef1fc191d8bb03eba5ed971eec8286cf0396969bab09f6ada1d917b6dbaeb509a19dcfed16e1cbdcc907f6feac9515b7acb8f107a1eedaa914e29ce78503f8a0c18d11b8cecde903a390efa110e3befbfd01f8f1cbc90fb99fd8a501a3e1f9dd0ee49086b915c4a78ce72384d599c314ef97bafb22afc5c7d713c4f897a32185a6a3ff12efe8c5b720b096d2932790add8c10bbac1ed9d26bb9e86d50ae5b29bb111c5c9a1df1f85f7aebb25e68eb4e94f05c8913daf030200890000000398000901ec01019affebd0b1018afc9391956af4e292dd5af189d3c10adecf97b501c891b4869901a88a8387e1019886aac8c5019084bea8f7018080e5e9db5ff9b4eba34ff5dcac8701cd99df9dfb01bd9686dedf019d8ed5e0a7018d8afda18b7a8de3da836a8a8b9ae74a82da9caf39ff81dd9301b7a384cf8701a79fac8feb018797fb91b37794a2d2976f92b6b2c95f8eddf3ad3f87acf4f52f83d4b5d901aca7d7a7cd019ca3fee8b17c9ccde9f96c98f5aadd6497898b8f5493b0cbf3348bffcdbb2488a78e9f1c86baeed10c82e2afb50480f68fe727438c12ae0302008901dc0006040103010005040103030200190101000100
      (by decide) ⟨300, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block25 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨199,1,false⟩],543,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block24 (.nil))
      22 610 0xc90fd94f70138ec15fc0303008924ded0b08b52d38cdee51bc6aef4f70301aac526872300081d011187f7c0a114b58be4af06e783f6e50305ade141f515001602cb016bf69ec38b5eeb928f9744d4f9a7af37c9ecf3bb01aace989bf7019dc38be8830183acf3809b76a1e6cca715beabdcad08b39fa8b901a2d8efecd10195cde3b8dd5496a5b599478b9981a52cf58099bd1fe9f3e5c91d8aafbaf10fffa386fd01aaa4f3cb95019d99e797a15be2a993dd4ed79cdfe934c183f88127b5f7c48d7b8ea680936e8399cc9f53ed80e4b746e1f4b0c305aab6acff01acdb93a58b0192c4fabda30185b9ee89af24d6b399b517cba6e5c101b1f0f7a9d901a4e5eaf5e54482b085eb36f7a3d1f7018acfd28dfd2756aa13cb01d5000b02cf01155c0109bb87c285013bfa15b2030300893eaec49ac14b9ebee68f64b4f3e2850301b3f025862300081d01059ca8c9c31ba38ab2ad098bd8e68f0305b8bd4096030300890000001c000801f30107060103030303060063e7cbd0b7019d83ccecf34fbdabbdeb0188d9acdaa726e8eb98d36084ecb58f12becb86874bdacca2c368a8ccf0e101a1c4ce8d9d53feacde95018d9aadfad12ba9ecb8fd64c5edd5b916ffcca6b1509bcdc2ed71aacfb1b501aac6d0cdf15d80af9ee901969cb0bba534abeef9d16dc7f0968d2081cee785599dd083c175ebd0d1df01af87d1ee9b61c1b0bf93019addb1dbcf38ecf099fb7288f1b6b724c2d087af5dded1a3eb7aacd1f28901b3c8d38ec56682b1dfbd019f9eb2fbf901bbecb3ca97358a90fed351d891ccf1274ce912ff0302008901dd0006040103010005040103030200230101000100
      (by decide) ⟨271, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block26 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨199,1,false⟩],489,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block25 (.nil))
      20 1096 0x41baca99d370ccdabdff31ba86d2d760cc96f78311b8ffc4df40cb8fe98b01b8bbfde330cacca28f4893d4b4a577a5e4d8d1389390eda967a5a191d5189289dfb147a49a83dd0891c698b537a3d6bce155c5e8e9c90184d7f98df545c5a5a2cd74d7b5c6f925c49e94d554d6aeb98115c3dacdd944d5eaf2855c9ef3849b018bb183a8c74c9eafbd9f7bb0bfe1cb2c9da8afa75bafb8d3d31c9ce4e8ab4baef58cd762f7fd9eed01928a8dc39952f7b9d7f1018289c9fc9d0199d2d28eb32badedfedf42f6f690f5275ffa14fd01cd000e02d30109078701ccffbde70133851780030300894ffaf283bb03b4f8d9b542a78f9de70301999127ec2200081d0119ebc292b117c0afa09f1dc6b7adb5030583e2458115001202ee0104a8a4fdf30ef8e98dfd04fdcdd9ff034dfa11cd1400080280016ff4e9efc501919fb9b7f930dcc6f6e1528796bf9555c492d79976eee29fcd16abefdeb537d6bfa6e90199f7eff483188aadeab75adfccfb9f7c8a9cc3d37fc798dbd701a0f1e8a48b40aef5e2f361d9c5aba74ae5eaaaff6c90b9f3b30bcdc7b29b2cf896facf30b59392d351dfe2db870194b581ebef12c7bfe2a374e8f0afbd019693bff7f135d0cdb6d956fb9cff8d5ab89997917be2e8dfc51b9ff69ead3ccac5e6e1019eebf6b3fb1cfeb4aaaf5fd3d3bb970180fea383cb4087c1fee561b291c79920bbb0c2b32760c014cd0302008901d3000604010301000b6d0102a8ccf301a092adfd0b9cd483ff0346db10ff030300890303060005a7f8f9ef0136b916bc0303008931e8d1d0a342d4a28dcd5ac1f9d9ef0301a3ac26f53e00081d01169eeeb4e912a1cad0e711bbdd89cd030597a043b4030317000803cd010803c7010eafbbc4c90138d2168b030300892ebe84abb54bf7d89ddb3cd0fcd4c90301a9f726a2030325000603980120aed1b983098d8bfe972199b484bf09f7eec9d322eef99bb70bcdb3e0cb3282a8f30cb896ac8704c7efa29f10ce83a5b305b2d1eddb11b8e5f0ef07889784d3138eab87e707f2f9d08f13f98dd3a308a8aaf5ed14aebef98109938dc1a91599a1c4bd0ae8d2d8a116eee6dbb50bd3b5a3dd17d9c9a6f10fe9a29d891befb6a09d10d484e8c51cda98ebd912a9c9ffbd1eafde82d11394accaf91f9ac0ce8d1eeb90ebc107c9cbb0d51fd5f3b6fd08b4adfc9121abb8cdf50a89f3938922969b99b10af4d5dec50384aed4dd0f8ac2d7f103ef91a0990ff5a5a3ad05c4d6b79111caeabaa506afb982cd12b5cd85e106e4eaa8ab12eafeabbf07cfccf3e713d5e0f6fb09a5928adf15aba68df30a8ff4d69b169688d9af0ea5e1cfc71aabf5d2db0f90c49b831b96d89e9710e689b1fb1cec9db58f11d0ebfdb71dd78080cb12869da3951e8cb1a6a912f0ffeed11ef793f1e514c6c585c920ccd988dd15b1a7d18521b7bbd49915e6d8f6e321ececf9f716d1bbc29f22d7cfc5b31786ece7fd238d80eb9117bc9e8ddb4f05a7f942a3030200890000039600060401030302001b0101000100
      (by decide) ⟨244, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block27 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨199,1,false⟩],441,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block26 (.nil))
      23 1798 0x34b7b1c9833982bc82ef4298d0f6c746e3dbb0b35ddb8fd1cf62a69a8bbb6bbcaeff937087b9b8ff2ba8c0e3f52ff3cb9de13989e091b93dd4eacba554cc9eecc15997a9a6ad62adbe9a8566f8c8d3f1198adf99d91dd5e9d3c526ebfec79d2bb789818942aebda2a546f9c7dc91508fdccfe954dae789d50ffbeeb4cb14c6f8eeb71ddd8de28f22a8989bfb399fccbd973dead6f7834780ebeadb4bcbf6a4c706ecfdcfbd0bb88889a914ce9cfd811999a7b6ed62c3aac5e3678eb4ffcf22afbcaac5275ce1168a01c8001609850107ea8ea4e303d4b5878d059dfdbfaf036cfb13dc14000803cd0102a2d49bd7017e9229d10a000603ce010df79fa39f118386f0c3179ad68b8b1aa6bdd8af0bf6a6b0e30f828dfe871599dd98cf18a5c4e5f307f4b4cbeb0b809c998f1197ebb3d714a3d380fb05f3bbd9af08ffa3a6d30f96f2c19b12a2da8ebf13e8cdf59116f4b5c2b51d8c84dcfd02accf80a111e7d582d514f3bccff91b8b8beac12bd68de50de5e39ddd10f1caeb8117899a85c91a9581d2ed0be4eaaba10ef0d1f8c51588a1938d189488e0b101e08deef504ebf5bc990b83c4d6e10e8faca4851dcab2a6b902eafcc9dd0982cbe4a50c8eb3b1c919c8c0c1c11cd4a88ee50580d9ffad088cc1ccd117c7c7cf851ad3af9ca902ffe18cf1068bc8da9507d1bcc0e70adda48e8b10f4f3a8d31480daf5f705d0c3ceab08dcab9bcf0ef3fab69711ffe283bb01ced1e9b304dab9b6d70af288d19f0dfdf09ec31db8f6a0f702d9c0c49b08f18fdee30bfcf7ac870dc2eb92d910ced2dffd16e6a1fac519f289c7e90bc1f2a09d0ecdd9edc114e5a9888917f190d5ad19b784bbff1cc2ec89a304ef9df9eb07fb85c78f09c0f9ade10ccce0fb850e92d4e1d74f04c2ac488e0390001203cc017fe0beab0788b8f5c50ae8e2b997036683139a030300890303060005ffcd9a81010181ae29ae26000605b40116c1cfd0f91a828188f502e5c2a8ed06a5f3e0e917e7eaf8d51ba89cb0d1048bddd0c907cc8f88c51ab4a1c88d1df4d3808906d894a0810a98c5d7fd1bdabcefe97dccd7e507feafc7dd0bbee0ffd90d9ef9dbd710dfab93d317e08e83cb1ba0bfbbc70ec59583b31285c6bbaf1986a9aba71cc6dae3a31191cbd2eb14d1fd8ae71bd2dffadf75efe2db12b7e6fac715f898b2c31cf8fba2bb029c8b8ab718f6efc1931cb7a0f98f059ae2998708db93d1831a9d8ae8ef1dddbca0eb06c0fdc0e30a81aef8df1ce9c1b8a7028cd1a0a3098db4909b0ccde5c8971e8fdce08303b2ecc7ff0ab3cfb7f70df480eff30fd499cbf11394cb83ed1a95adf3e51dd5dfabe110fab4f3cd14bae6abc91bbbc99bc15ed983bd13c6ebc38517879cfb811e87ffeaf903ab8fd2f514ed86eae118adb8a2dd0190f9c2d504d1aafad106b1c3d6cf09f1f58ecb10f2d7fec314b389b6bf07d7defeab0b9890b6a71298f3a69f15d9a4de9b17b9bdba991af9eef29503ddb0928d079de1ca8908fdfaa6870cbeabde830e9ec4ba814f04d0bc47d2038e001205b8010303030306003483bd8eef08d0c3ab8b4bb68683c320838c9fdf7a9b97eceb4ee89e89870191cde0e1bf669ae6fddb50c1aa8be9258eb0a88567f3f380bd3cc0f99cd90196d984e9e56ba68b868114c097beb90182d8d3fad50189bd8485dd5e8a8aa1f907a496dab175bcd396cd3689a8c3d90ad6aedff54dbbf1b8ad2288f7d4c90cafbae2d77ac7f79ef323e283d7ab0191fac093c752c795c0d327949bdcef69f9deb5a73ec6e4d1c328eda7dfd1019785e49bed409ff0d4a514ecf6f0c10198def09ecf6dabf6baeb57d2b9c8f9275f8f159e0302008901d9000604010301000b03cd0106d8b4e5f30130e317a403030089558f8aacd755d8d3b1d91cc89be5f3030192a928aa0303250006039801128f9abb911b9484acad0db8a5a6e516bd8f9881048abafe8d0d8fa4efa91f98f8d1e108b8afdafd07e6aeec8510eb98dda1038fb9d7d90c94a3c8f519c782978102e6b9a09d14f08d82d51df4f6f3f112c4d2b8bf1bc9bca9db0deddda49316f2c795af04bff2fbbb0dc4dcecd71fceb0cf8f08ede7d8ab089be6e9b311a0d0dacf03c4f1d5870cc9dbc6a319fcba94af039bf19dcb15a5c580831eaaaef19f13afc2b39b1cb4aca4b70ed8cd9eef17ddb7908b05aae2f6970eafcce7b353ede1eb09d8d7d3870986d6e48f128bc0d5ab04afe1cfe30db4cbc0ff1ae7aa8f8b0486e198a71690b4fadf1f959eebfb13e4fab0c91ce9e4a1e50f8e859c9d1892ef8db905e09af3c50ee584e4e10189a5df990a8e8fd0b509bc8ee1bd12c0f8d2d904e599cd910dea83bead1b9ce28cb904bc9995d516c5ecf88d1fcad6e9a9149ab2adf71d9f9c9f930fc3bd99cb18c8a78ae70695d2f0f30f9abce28f01bedddcc70ac3c7cde31ef8d5fab108988d83cd1aa1e0e68503c197efa117f6a69bef0195dda58b15caebd1d94f04f6ab45ed030200890394000a0601030302001f0101000100
      (by decide) ⟨220, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block28 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨199,1,false⟩],385,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block27 (.nil))
      19 587 0x3031ebc17c70600122b01018c87d2c501019eeb16a70b00086e01030322fa179a00820303030b000e3901a29fc5a7014dd92c810900061b010eb2f9b2fb01a2a69ff509a9e0b3a70303cbb54c9d030317001203d00104f0b982cb07caaafca50682febcb7030187e9159115000903cb0198f584e3015c852bb003030089000018ecbc89cb1391d7f0bf07dc8fbea70281aba59b7ab9eddf16ded99ad30ba990e8bb05ceaccfaf0894bcc28702b9d8a8fb12c393bce30ce8afa3d70be1bdec9b0686d9d38f169094e6f710b5b0cdeb1ba7c0a4a515ccdc8b990a9793d98104bcafbff503b5be88b91999ddb5ad0de49583950889b0ea890acfc0dce104f4dcc3d514fe97d7bd0fa3b3beb10e9cc286f508c1ddede918cb9981d112f0b4e8c504dec593d91ac2e4c0cd0f8d9c8eb509b2b7f5a908abc6bded02d0e2a4e112da9db8c90cffb99fbd0fc5c9929509eae4f98919f4a08cf11499bbf3e51392cabca90db7e6a39d02829df18517e6bd9df90799c9aeb301bee595a711c8a0a98f0bedbc90830ae6cad8c7058be6bfbb1595a1d3a30fbabdba971280cdacef0ca5e993e370a0e1cb16d4c08ebf15cdced7830ff2eabdf704bda28bdf1aa1c1b8d309d4cdc98d03f9e9b0811483a4c3e90ea8c0aadd0da1cef3a107c6eada9517d0a5edfd11f5c1d4f101a8cde5ab178ced929f0bd7a4e08705fcc0c6fb10eed09db50b93ec84a91685fbdae34f03efa24b910302008903a2000c06010000000003030303060002f9dcd2ad0179fc14b9140008120101de98cafd0175cb1496030300890303061100200101000100
      (by decide) ⟨192, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block29 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,2,false⟩,⟨199,1,true⟩],733,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 36 0x160e010d3001054701240601160801070b01820303030303060058010100030300000500
      (by decide) ⟨366, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block30 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,2,false⟩,⟨199,1,false⟩],619,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block29 (.nil))
      31 42 0x51201122601050601101a01081801081a01030100090a010604010608010303030304003b0101000100
      (by decide) ⟨309, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block31 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,2,false⟩,⟨199,1,false⟩],367,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block30 (.nil))
      38 50 0xc0601053f01820303030379e958ea00820b000804010c14010a0601071401050e010a0a0103030303030500480101000100
      (by decide) ⟨183, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_64Block32 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨199,1,false⟩],337,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block31 (.cons rankEightThird11component_64Block28 (.nil)))
      23 492 0x30357ef53fc00820a000d1a012020010701011003df010903ad010603d401820ee0c5929917bdaddd9510faa2838d01daadde8915addbe4f5068de7bff117c7b8d5e908a7c4b0e50acbac9aad13a894e5a90ce5898ba115c1f1d69d1198c2ed8901f8cec88513b29fddfd0492abb8f908c0dfdeb7119dc8a9b30adabccfab13b7a59aa70f8df6b19317eadefc8f11a7d3a2870287defd8304abc6e6cb0d88afb1c706c5a3d7bf0fa28ca2bb0af8ddb9a713d5c684a30d92baaa9b15efa2f59713fdf1e6f304ddfdc1ef1697ced7e706f7dab2e302ceabc9cf0bab9494cb04e888bac30dc4f185bf0fe8d8ef8748e4ca831282b5dffb02e2c1baf716b5efc1e30795fb9cdf52efc2d709afd88dd30dde8cb39116baf4fe8d0ff7e9a48557f4ff8114aba385ed058baee0e916c4fff6e107a58bd1dd09c8f3bba512a5dc86a10be2d0ac9914bfb8f79510968a8e817695e8fd12afe6fef5038ff2d9f107bea6ffaf109b8fcaab09d883f0a312b4ecbb9f0e8bbdd28b16e8a69d8710a59ac2ff0185a69dfb05b3dac3b90e90c38eb507cdb7b4ad10aa9fffa914d8d4a4e705b8dfffe309e794a5a14f0298da50bc03020089039200090601092a010303060057aac9950101b6bd17ae030300890303060003031bff17df0082030303210007060103030200250101000100
      (by decide) ⟨168, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block33 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨199,1,false⟩],283,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block32 (.nil))
      18 63 0x12380119f4a0fb12cf87d51194b5e70302fcf41e9c03030089030306001a0006010103000303060500291201151601820100060601030302001f0101000100
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block34 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨199,1,false⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block33 (.nil))
      21 113 0x71aebb8ad2ff01118905e4030300890f00066a01030306030007080106320103030603000708010a44010600049cbf89ab7cdda9c529c9e397037fd020f60303008900000303061d00071001030302000c3801060a010a2801030303030005200118010106080103030200050101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block35 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨199,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block34 (.nil))
      17 69 0x83b010dddc8df01168606a00303008903030303030003030616000712012fc3278000820600061201161c01060e010303060003030607000d080103030200190101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block36 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨193,1,false⟩],1105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      27 113 0x30303001ef6bcbcbd0153ad1b850e0008120101d0c396830152bb1afc0a0008120111d5b2bfc10150ba1af20a000a140105c491dba9014dfc1ace0a000c160113c6e78fd3014bcd1ab403030089000000000303030003030303031b000806010200810000010000810900310101000100
      (by decide) ⟨552, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block37 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨193,1,false⟩],1015,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block36 (.nil))
      27 635 0x1a7ceb5d0d501938ca4f8c96a8883c8b155c5f2f0a502abc69de8e90297848d90dd01edffebe0c501d9bddb88b930f793c3f31cb582ebe702affbdfeccf029bb9cf94c301b4eefbdc8701a0aceb83fb77a8c9d3e362e6b8fbd7018093cddbaf6bd1bd83a342cd9bd38b2e8b8afaff02848bb5f3c301efc9a59bb701c6c583eb9f01b282f3939309bcabcecd02b1c599a7c10288c0f7f7a901f3fee79f9d018db493e6e178f2838ed54fede1debd3babd186b101cfb087f2eb01baedf79adf0191e9d5eac77da7c592bb0291abfbfef501fce9eba6e954a3a3e2a3271bb40ee401e0000a01e90109c9fce4b101b2eac8959501c58481d8dd2dfcefebc101fbd0aea3b564c99cb69976e2d5f9e102a083a1aac534abe9e4f701ddccb595db01efe5eed9a358dedcec8702a6b29ba3fb018fab89b6df01a1c4c2faa70abdb18d8b0189efc3e68302b3908f96e70581ebbcaf01aea2b6ed933bce98878701e4eee3b7eb01f7889cfbb360818b8e9701b4d1b0e6c91dca9ef9ad2fe3d8bcf501d984a3edd966b08587cd028fd0d0b8b102a1ea89fbf9018ae2f88edd01dfb39de78f48ac8bf9f35ac5c5bdbb0283e690ee9f188ed9a8d101c1afa4d9b50295ffcab1e7271ae30ed90302008903030300030302eed8f6ed011ffd109803030089018adee3e9890199b1ab84c774efa996ed035ff71c85028d00061b011cc18bfb9b1fedcd91d520c3a6fcc703029fe530c815000a5601118bee94d9011fa0108c030300894fd1ad958540b59bc68b15bcb3ecd9035de11bf02200061801083c010df1a886ed0159fd1bd20a000812011abda0c7970158951bb40a000a140107e6a2fd950157991bab030300890000000003030303031700320101000100
      (by decide) ⟨507, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block38 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨193,1,false⟩],921,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block37 (.nil))
      28 2752 0x188e9a9ebf701a99bb9e3f301e9ffd9d3eb028ab1e9cbe7018bd982a49301ac8b929c8f01ecefb28c87028da1c28483018d90eec0a101adc2feb89d01eea79ea895028ed9aea091019080c6f8bd01b0b2d6f0b901f196f6e0b10291c986d8ad0195dff7e8f501b69287e0f101f6f6a7d0e90297a8b7c8e50198cfd0a19101b981e0998d01f9e6808985029a98908181019a87bcbd9f01bab9ccb59b01fb9deca593029bcffc9d8f019cf794f5bb01bda9a4edb701fe8dc4ddaf029ebfd4d5ab019eaf8191c901bee19189c501ffc5b0f9bd029ff7c0f1b9019fe6edadd701c098fda5d34088a9e1f12720e10fbe01ee000c03d30101e5d4ddb3d33191f3e1bf0290eccc96975ca9e2c48342ec93eedf01b2d9c0898b6e8482d1a301ddf1aeebcf0295e884f8e561a59ba6d11ccfddeee9018cbd8a899572ffbbb3f101e2ece7ce9d019e97aa96b5028e84d6b0e151debe96c901c1cbeab0f57cf6acf98d01ece3d993b901d3a68abe951ee3a0ec8101febdf9a0d949fb8fcec50181f1e5dbdb01f1df91f68701ad89d4be9f029cf780d8cb0283b9b283a74ef6c8b1930aa18af9ab7a8eb793d701b2858da0ed02a1f2b9bb9901dd9cfc83b128da92b19d60d0e8beb301d0be94d8df0288b4eae5f5271fff0fb101df000a01e80126d8e8cccd01a5ebafe1a17df1f8e7c901fd84bffc9d0685d3fac10185989b8f955d9ee495bd01dcb1abaa91029bfacef4bb74eed0e68f4cf599ecb701cc87e1818b01fba7baa2af549bbc94832ca2859aab01abb4ccaeff01ba8190fe9712f592efeb02919aa199936a8ea38ae70199adfcac8b0298c0c3c0df01f0c78cc78749bb8eb8db018984b28385028896f997d901e09dc29e813991c48fd568b19db0f901e7c3e4c5cd01bfcaadcbf518beafbdc95887d387f301d79a9a9cc701afa0e3a2ef0894e594c347de88deed01c6f0cff3c10286b9f3bdeb271fcc0fab0302008901e2000506010001000501010301cae3d8b7e701b4bda1d4a30187f0b48d9b71c9fda9d70289ebb883029ba9e787ff01eedcf9c0f701d8b6c2ddb335c08e91f11f99d7aead02a2939c9ae5028bece5b7a1019cacd3c5cd0186869ce28959b9af9b814392f8b7bd3abfabf9c52498f5968102a792ba82b90290ec839ef501a1abf1ada1018b85bac9dd5eb8cd82d54892969f9101d4e294878f01bebbdda3cb0191eeefdcc37bc8b8f8ff0c88a787ab02a5a8a2d7a701f8dbb5909f01e2b4feacdb3fbec9e199299892fdd502ac91d7ea8d0295eba186c972f4ecbb875cceb5d7c301e99eb3bfc1271dd80f8c01e0000801e1016db8fab7810187f4fea0a501bced85f2ed01d7a989dc912aa0bb80c544dcbee9e979d4c6bcb1019490caa5d508d49ba5a723909f8ecb5888a6e19372c4aacab701f6f0bdd8eb0291acc1c28f14efe7aad72fabeb93fb70bfbeebf3018afbc2d59701bff3caa7df01daafce91832da6ffb5b747e3839edb7cdb8af1a30197978edac70bdadfda992696e3c3bd5b8eeb968575caeeffa901f9f7828ddd0294b385f78117f6abdfc932b2afc8ed01d8aae2b2bf01f2e6e69be302a7deedeeab10e68fedcf01b6dec2d7a101d19ac6c0c545de97c097271da20f8601d900080ca9010e839be9fd0123a310c90a000503c20188b8e3e1d93cb6efbdf752ece4e9fd0369e91cda14000603c20105a0f6a7bf34c6a5d7e315e0f7c8ab06aea0c0cf36e0fa8a8327aea382a708c8f4f2ef37eea4a3931cb0f4df8b0cfe9dd7af2cf0f5fff71dbe9ef89b0f98f289cf3ebea1b9f31fd8f3aabb10a69ca2df08ccf0def137f2a08f95198cf1ffdd09da9af8813a8cf4c1b52ada9db9d90bf4efaaa13b9a9edac51fdcef96bd10aa988ee1309cf0b7a920ea99afcd12c4ecc181039295b9a52384ede1ed13d296da910fa4e5cdd53eca94fdf91fe4e6eec110b28fe6e5028ce2f89931b292a8bd12cce49985039a8d91a926b4e485a117828cfdc536f4e5a68d27c28e9eb1199ce1afe509ea8aa88929dce2d0d11aaa8bc8f512d0e08587039e88fdab2390e1a5f313de8a9e9705b8ddafcb34de8cdfef15f8ded0b706c687c8db29e0debcd31aae87b4f73aa0dfddbf2aee88d5e31cc8dbe7970d9684dfbb2d88dd88831dd68680a715fcdabcb906ca83b4dd26bcdbdda5178a84d5c908e4d7e6fd388a8797a119a4d987e909f282808d0298d6bc9f31be85ecc312d8d7dd8b03a680d5af3aa4dbc9c12af284c1e52398d8fdf74f02bdbc31dd0391000803bf0118ddd2e3a70122d210c3030300890198c885c2fb14d2fff9f545fc85dba70367f71ccf23000603be0104ef9dbd8d2487edbbb923b0c2ead103c0c89bbd21aac2f89901bac8a985639dd89d1ffbedd6c91b98c3a0f13ab1939f9d39d9e8ceb519e9edffa137d3e8dbfd17e3ee8ce9178cc3bc8136a593baad06e8f0ec832681c0eaaf25aa9699c705ba9bcab323a496a78f03b49bd7fb02dcf1879321f5c185bf1d9296cfe73caae6ce933bd3bbfdab1be3c1ae9739cdbc8af319ddc1bbdf198696eaf7389ee6e9a30adc97c9ef29f4e7c89b299dbcf7b309adc2a89f2797bd84fb07a7c2b5e706d097e4ff25e8e7e3ab2185bdadd30195c2debf3e988dd71fd6e88c833dc0e2e8df1dd0e899cb1cf9bdc8e33c928dc78f0cd5eaf8e52beebaf7912b9790a6a90ba795d795299190b3f109a195e4dd08c9eb93f527e2bb92a122ff90dcc9038f968db502b7ebbccd21d0bbbaf931ebca951fcabbc8c11ef390f7d93e8be0f6850ecfbea7db2de88ea6872d90e3d59f0da0e9868b2b8ae3e2e70b9ae993d30ac3bec2eb29dc8ec19739a8b6c0ad19b8bbf19918e191a0b137f9e19edd08bdbed0b327d68ecedf37a2b6cdf54f02b7e731c9038e000803c001089cb6d19301228c10b6030300893aa6dffef70dba9693b904be87b1930366a51cb90303008900003fe8c58df122c392ca8d27e280bb850abccdf7a137beca8ded1a9997ca891fb885bb810292d2f79d26ead48de509c5a1ca810ee48fbaf931a8afefd51ec0d98de1019ba6c9fd06ba94baf528feb4efd11aabdbcddf3ceffc82bb02a596faf324e9b7afcf1281e0cddb34c68182b739e4eef3af1cbfbcafcb01adeacdd323f28b82af2990f8f3a70bebc6afc338edc2c68f1bc89082ab20e6fdf3a303c1cbafbf0f9bdbc5fb31dffbfad736fee9ebcf19d9b7a7eb06f1e0c5f729b680fad32ed4eeebcb11afbca7e73687bdbeaf18e28afacb1e80f8ebc35bc6a7df2dddc2beab10b88ffac715d6fdebbf389b9ea09b29c8c4fea90ca392bac511c280abbd3486a0e099219ec9fea503f997bac1099885abb92bdca5e09510cad3fe9d338ef4b2f938ade2a3f11b88afe08d08a0d8fe992ae4f9b2f53083e7a3ed12deb4e089048bdbbe9726cffbf2f32beee9e3eb0ec9b7a0873bcbb3b6d31ea680f2ef23c4eee3e7069fbca08337b6b5f6d11a9183b2ed1faff1a3e5028abee08133a1b8b6cf15fc85f2eb07a9acd0f94f02b2f131a4030200890000000001e9a0d8c6db01cfd891c1e7019cc783b7ff0182febcb38b0393d99ac702a4a7e1909301f196d386ab01d7ce8c81b72dbbc181dd13f2f9fce9029bbebaedc10281f5f3e8cd01828b90d08968c2c9cb9535b1bbc1ad1be8f4bcb902abaaafece10291e1e8e7ed01ded0dade8501c58893d991459db0c0cd2bd4e9bbd902b3a0aaacb10299d7e3a7bd6fc598a7e355fcd1a2ef22ebc3998709a2fc949301c494e7f68f01aacca0f19b77bb92e7b35df2cbe2bf01eebccfdda501d4f488d8b101a1e2facec901889ab3c9d50298e4b7c4bb01ff9bf0bfc75589a5bfed271bcf0eea0302008903030305a700340101000100
      (by decide) ⟨460, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block39 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨193,1,false⟩],831,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block38 (.nil))
      26 2496 0x30100050cb601188ebf9599012f8111e6030300891dbadda3c55ecedfffcb018ca1e9f59903018d851eeb24000603c60116d5c2a9f32fe0a987c72bc9cbe3ef0ea887e2c31f85b3f8e701e3eff7bb33f9bdb2e316d7f9b1b72fe59796cf12c3d395a30eacf5f1cb27b7dccf9f01e8de86c31af3c4e49716dce7c0bf2fe7ce9e930680d6edfd1f8bbdcbd11af4e0a7f933ffc785cd0eb0c8bcf127bbaf9ac523a4d1f6ed06838df5c11f90abdad901eee7d9ad3484b594d516e2f193a927c09da9cd0a9ed9a8a10687fc84c91f92e2e29d1b83aad591348e91b2e52ff7b48f8d12d5f08de123b39ca4850691d8a2d901fafaff811b85e1dcd53492ffc1ed16f1bbc0c112dade9ce92be5c4fabd0696c6b1e11fa1ad8fb51b8acfebdd3495b6c9b10aaebf999b23b9a5f6ef1fa2c8d397028184d1eb12deb0e88f2be997c5e327d2baa28b0ab0f6a0df23be9485f7069cd084cb0285f2e0f31b90d9bec72bee85d4eb0eccc1d3bf0ab5e4afe723c0cb8dbb3085febca512e4babaf90ecddd97a127d8c3f4f50289c5ac991b94ac89ed16fdcee6953088b5c3e906a1be93d31faca4f1a71b95c7cdcf34a0aeaba30ab9b6fb8d23c49dd8e13089d187cb4f03a79035b40391000c03c501169f8f948f012d8d11cf0303008916acf1f9c32bcab6d0ad0ec3bcf08f030187a91ec223000603c60134a4fcb8850cbe84edd12bec8497e904858ccdb51afa93d7b12ad193acbd12c19bb79522989b8ca11fe2b9b5c92fb9b98ad517a9c195ad2780c0eab906b7d0d4f5168ed0aa8135bccfd4990dd5d889e531a093c48b09b99bf9d728e79ba3ef0180a3d9bb17f5aae3b727ccaab8c30fbcb2c39b1f93b298a71cddd0c1cf2cb4d096db14a4d8a1b323fbd7f6bf03b2e7e0fb1389e7b68732b7e6e09f0ad0ef95eb2b96c1dc9703afca91e322ddc9bbfb32b4c9918711ebd8fbc321c2d8d0cf09b2e0dba71989e0b0b316d3fed9db26aafeaee70e9b86b9bf1df2868ecb34e78d98c70d8095ce932cae94f8ab04c79dadf72891d8e89d2ae19de91fd8e0c8812fafe09d8d0ee6f087c91ebdefdcd506adf7e7ad1684f7bcb913cf95e5e123a695baed0b969dc5c51aed9d9ad131e2a4a4cd09fbacda9929a9ac84b101c2b4b9fd258ceff4a334e3efc9af1cd3f7d4872caaf7a9930be28793cf1bb986e8db03a98ef3b313808ec8bf36caca82e50ee3d2b8b12e91d1e2c906aada989529f595d2bb028e9e888725d8d9c2ad4f0395fc34ee0390000c08f0011294fad8d1012cbf11c7030300891c819c989d01a19ad7b1f335de9d90d1030185bf1eb524000605a9011bef8ec8db0adbabaa8f20a2a0a1f70f8ebd83ab2988c3d4af17f4e0b5e32dbbd5adcb1ca7f28eff0bccf2b6d732a7cacd8b1080848ff336dadca6a718e6a7c2ab07d2c4a3df1d99b99bc70c85d5fcfb1fb38288950e9f9ee9c923e693e1b112d2b0c2e52cccb793e91bb8d3f59d30ffc8ed851febe5ceb90f90e5f69135ebbe8cc513c3f7cfad02b094b0e11caa9b81e50b96b7e39920ddacdb810fc9c9bcb526bae9878915a785e8bd2aedfae0a519da97c1d933d49e92dd22c0baf49118f4b6f926f3cccdad1698ccf5850584e9d6b91acbdecea109b7fbafd523b28280d9129e9ee28d27e593d9f516d1b0bba929fedcc6c318eaf9a7f72eb1ee9fdf1d9e8b8193379891d2972684aeb3cb03dce7f6b32ab7c08ce719dcc0b4bf08c8dd95f31e8fd28ddb0cfbeeef8f26f5f5c09315e292a1c72ba98799af1a95a3fae32dc2d085fd1caeece7b131f5e1df9920e1fec0cd02edc9dcd129c8a1f38507a0dbb5ed2dfbb3cca109baa4a2bb3094fcb8ef0dedb5fbd734c88e928b1086fee8a536e1d6fed912a0c7d4f34f0390be34d70390000a05aa0101cfb3d9c0a101f4e288eec52beffcc98d519eabf7b1028c8698dee51de5dd8b8968c2bbe7d1018df0eb95f516e0cdac873c8efcdaab0186ebdbb6f301ac9a8ae59753b38ccacb78e1bbf8ef01c3be9ad5b701e8ecca83db01ccd88b87d301f286bab5f72994ae90bf4ec2ddbee30289aacaa6971b8a8ed2bb65e6edaf83018b959cdda71484fef3b939b3aea1dd0184908cfea501a9bebcacc950d7be91fd7685edc0a101c0e2cc9ce901e690fbcb8d6f80dde19f0194af8d8fc301df8bebec8b0284ba9b9aaf018da9fdb0c101b2d8acdee53bc88ef4f72723b80fec0302008903030303030007ac85fd89012a9711a9030300894c93e2c9f539a7e0d79b138da09d89037ec51e810289000603c7011797b68cc312aefcacd708de88ecff03f5cf8d93259bfab8f720b3c0d98b16e2cd99b311fa93b9c707f4b786df038bfda6f332ebd5f29b2e839c92af15f8fbb3931190c1d3a707bfce93cf02d794b3e31cfb9dc9ad1892e3e9c10ec1f0a9e909d9b6c9fd2affe1f5e12697a895f51cc6b4d69d17ddfaf6b10dd89ec3c908efe4e3dd38cfbdaf8533e783cf991bdce2effd16f4a990910da3b5d0b908bafbf0cd28c2ecc38123dab2e3951a89bfa3bd15a185c3d136c7b0efb531def78fc9288e83cff123a5c9f085199fedbd9d14b7b3ddb10ae6c09dd905fe86bded27a4b1e9d122bbf889e518eb84ca8d1482caeaa12ea6d3ffeb29be9a9fff1feda6e0a71b84ed80bb02facca19f37c2deccb32df1eb8cdb2989b1acef1f83d4fa871a9b9b9a9b10caa7dac30be1edfad72d8899a6bb289fdfc6cf1eceec86f719e6b2a78b348abbbcd52fa281dce925d18e9d9120e8d4bda508deb3de8903f5f9fe9d33d5d2c9c52eed98e9d90fe0d5f4a30af89c94b701a7a8d4df35efbafff316e2f88abd11fabeaad12c9ec7c09b4f02fbcf33fd0391000a03c70103030ef1afb8950128e9119b03030089019180befa91018ce9ea88bf698cc4f895037abb1de80303008900000c9bfed1c731b8a8fbcb07cdd4e3d32ce9ff8dd738c2d5bdeb23cdabb1ef33f4abcff71eff81c3fb1cecdaaab307f7b09eb7189eb0bcbf03a986b0c30f81dce0d7349e878adb0ab3b2f2e32fcfdd9ce7088c9dfbe92da8c8a5ed03bdf48df528da9eb7f934b2f4e88d1fbdcadc912fe4cafa991aefa0ee9d18dcf9d4d503e7cfc8d9148ecfe6e139aafa90e50af1fc8af9308ea6b4fd06a3d29d852bbffcc78939feb186ad258986fab135b08798b920badd8cbd2c93b3bcd1179e89b0d527c589cedd12cfdfc2e110bdb8a99935d9e2d39d0bef8ebba5318bb8e5a902d2badfbd27eee589c13895e5a7c923a0bb9bcd35eed0b0cf20f9a6a4d331a0a6c2db1caafcb6df2883d2e6f3138ea8daf723b5a8f8ff0ebffeed830cadd7d3bb31ca81fdbf07dfade5c72cfbd88fcb38d4aebfdf23df84b3e3348684d1eb1f90dac5ef31deefdaf11ce9c5cef52d90c5ecfd189b9be18123f3f291950efec885991fa5c8a3a10ab09e97a51cfeb3aca7088989a0ab18b089beb303badfb2b71688f4c7b90193cabbbd13e1dfd0bf4f02efb333d1030200890000030303c5002d0101000100
      (by decide) ⟨415, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_64Block40 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨193,1,false⟩],753,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block39 (.nil))
      25 2276 0xcb5ab8ff7013ac012fb030300896be39f938b71aaa0ebe555d8c8ebf70301afc020ec23000605b501000012b3aad8bd22e0a2aee913c6edea8123f3e5c0ad15edf48d89269aebe3b51781b79ecd27aeaef4f91ce386f6a12d8ffecccd1df6ca87e52ea3c1de91209dd0aaed57a48fd921b193bcb101eae7a19d21faf5859302b4c8e9ff238eb896d703c88bfbc325b5beb9df05ef929ecb26c981cba30782d5b08f2caad1a2f70ce4a587e32dbe94b4bb0df7e899a72fe59ad7c3109eeebcaf0185b9f7c711b2b1cdf31196e5ecff21c3ddc3ab12aaa8fec322d7a0d4ef14d1afa1cb24fea6f7f715e4f2b38f2691ea89bb1bc6c28ae32bf3b9e18f1cda859ca72d86fcf2d31f818bbfaf2fae8395db2094ced0f34ea2b5df20deb099d5019883fec121f1f3ab9902abc790852498f9cea104d2cdb38d25acbcdfe505e690c4d12b8e8cb7b90bc7e09ca52ca1cfc8fd0cdba3ade92ec8d5ec850f82a9d0f12fdc98fdc91095ece2b532d6d4eb10dfceab9701c699e6af11f391bcdb03eda089b7149a97dfe30580e39afb15addaf1a705cac4e3dd15f7bcba8906de87f5a1178affcbcd07a7e9be8317d4e194af07f1cb86e54f04a0bf38f20390000a05b601568b8d9bcf1f9a8ef3ab019df999aca367889b83ff4194aac48b0aa3ac9be7018982b6d4df5291b8acbb01acf9bcdd897688beb4e508a6c1e49d01bdf6cac5b9019882da85c56191dbdda101dff0e6969901a8ffe7edf56e9594d6bd37a496ae9901b683a0e7917f92a2beed599eb1fef922adb3d6d501a18cbe8fcd6a9bbfe7a901c583c497f7018e92c5efd320b0c99f8b01d680d280a701b08ce1c0b3799be3988f0bb9e6c7c701c189efa8e32fb0eccff101e580f5b18d779ef8e0c540adfab8a1019b95fee8ef64a580c0cb01bf8d84f1992730dd118e01d9000705c6011103d10115c0e6b0f10137c812cc0a000505b8018693f5c3bd35f9bbead343e5dae8f10301a6d8209b15000605b80109b396dfbb1ef69185ef18968cf5d72dd9879c8b03f680c58f19b8faebc312d8f6dbab289bf181df2ae1ccedb70ebeceb6eb07decaa6d31da1c4cd8725a4b6d38b0981b89cbf02a1b48ca717e4aeb2db09d2ef97b51f95e9bde918b5e5add12df8dfd4850495d8fd8919d8d3a3bd12f8cf93a528bbc9b9d92b81a5a5b10edea6eee507fea2decd1dc19d858125c48f8b8509a190d4b902c18cc4a1188486ead50a92a087a91fd59aaddd18f5969dc52eb890c3f904d589ecfd1a988493b113b880839928fafaa9cd2bc0d695a50f9dd7ded908bdd3cec11e80cdf4f52683bffaf909e0c1c4ad0380bdb49518c3b7dac90ab1f8bfa31ff4f2e5d71994eed5bf2ed7e8fbf304f4e2a4f71ab7dccbab13d7d8bb93299ad2e1c72be0aecd9f0fbdb096d308ddac86bb1ea0a6acef26a398b2f30a8099fca703a095ec8f18e39092c30ad1d0f79d2094cb9dd119b4c78db92ef7c1b3ed0594badcf11ad7b583a513f7b0f38d29baab99c11ba8ebfe9b30ebe6a4cf2a8be294b70de8e3ddeb31bd9d9fc5159a9ee8f90788dfcdd34f03f48a37e60391000905b70109060103030600030301bc8ab78f9b3cff8983e73df98e97bf01bdfec1b6cb40e79dd2c701c0ecd0f1d301c1e6d685ab42dba7f9f70395d0f49d01839b8493a901849589a7810589db9bcd01878398e28907f7ead6d508f1efeaad0188f7a389b9018fcdc793a110c29987ed11bc9e9bc50191c1d1bad114aaadd6cd0194afe0f5d90195a9e689b1169eb7fdfd01d5e9c2a2e356de9497af57d899ab8701d7ddccca935ac6a8e68f01dacbdc859b01dbc5e198f35cbab38dbf1cf4dc87e5019cfa8fa6f1019df494bac91ee8e6af9501deb3f0d3fb5fa8c2c8c71fe2ebc2ed272a9910bc030200890303030303001593b1d6b501339a129803030089018fbdc0b3b14595f6d39f1787a7c6b5030199cf1fc0028f000603c5010889a3a2a72d86f9a5ab0ef081efb333edd7f2b71cbdbf89cb0db283aecf23a49dd6d71498e1fbdb119ce4fa930291a99f971883c3c79f08f887eca325d180e1b716c5c586bb2cb7dfaec31daca3d3c72feb8ed58920dfd2fa8d02c8dbc49527c6b1c799109698dead018add83b116fcf7abb907f1bbd0bd04f5becef529f394d1f90bdc9d9c8130d9f39f8519a9dab6990a9e9edb9d2090b983a51184fda8a9179cc1fecd089186a3d11e83a0cbd90ef7e4f0dd2bd0dde5f11cc5a28af532b7bcb2fd23ac80d88120b083d6b911a4c7fbbd2796e2a3c5188ba6c8c95b8ddfdd25d8e3e2e107c1ecace92cbfc2afed0af59bd3af2ff2f1d6b311dbfaa0bb02d0bec5bf1fa9b7bad3109dfbdfd726909687df1784daace31488ddab9b04fda1d09f1aefbbf8a70be4809dab28bcf992bf19b1bdb7c32fa3d7dfcb20989c84cf32d787869123cbcbab9505b4d3f59d2ab2a9f8a11382918fb503f6d5b4b919e8efdcc10addb481c51d9c9f83870e90e3a88b2482fdd09314f7c1f59727b6acf6d918aaf19bdd2ae9dc9d9f4f03ccee36c80390000a03c601030310a8ced69f01328d128f030300895df186f1932df0dda2dd43e1a5de9f030196a91fb10303008900000b81c6aeb501f09ae6c1248799ca991af5ee82a521d8ea8ea118c7bec6ad06a4e7b6c531cd91e2911acddbdab911bcb092c533d3aef69d2ac283aea931a4ffbaa52893d3f2b115f0fce2c90cdfd19ad50896fbb6db33bfa5e2a7219cced2bf188ba38acb1eee9f96c715dcf3ced303ba9cbeeb2ee2c6eab717e390e2df0ed1e59aeb30e8e3fec327d7b8b6cf2ebab4c2cb25a988fad71386b1eaef09f586a2fb02c1e5c7a72dea8ff2f31bc7b8e38b12b68d9b97199989a7931087dddf9f329edcc2f7298db0fb83128dfaf3ab08fccfabb72b93ce8f8f2282a2c79b28e59ed3971fd3f38ba30db19bfbbb049ff0b3c73490f0c38d2affc4fb9918dcedebb10fcbc2a3bd16aebeafb90d9d92e7c52fb491cb9d26a2e683a90fa3affbd1069284b3dd28a98397b51f97d7cfc125fad3dbbd1ce9a893c90ac6d183e101b5a5bbed31a6a5cbb32894fa83bf15f2a2f3d70ce0f7abe313c3f3b7df0ab2c7efeb2cc9c6d3c323b89b8bcf1eefc5a7d515de99dfe103bbc2cff92ee3ecfbc52a9b9797cb2189ebcfd71cc195ebdd4f03c2fd36af030200890000030303c4002b0101000100
      (by decide) ⟨376, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block41 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨193,1,false⟩],693,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block40 (.nil))
      22 2051 0x603cf0110c4a9b0870139d013cc030300892ee6a9f0db349d9ff0956b95fae0870301acf121f823000803d50126ec93ecad138ba2abd918b8c1eff104d7d0af9d28c0a0bcb914dfaefbe51a8ccebffd06abdcffa92be8b9dcd11887c89bfd1db4e7e09509d3f69fc14dc3e79d19dbd4ec891f88f4b0a10ba882efcd01b7ca8fa31ac5db948f1ff2fad8a70c928997d3038bd6dfaf1c99e7e49b21c787a8b30de695e7df06b3efffc71fc28184b324efa0c8cb118eaf87f70887fccfd321968dd4bf26c3ad98d712e2bbd88310acbbe08f29bacce4fb01f8e9e3d31b86fae8bf1280c8b09b2b8ed9b58703ccf6b3df1cdb87b8cb15a8e1d0b301c7f08fdf06f58fd3f72083a0d8e316fceea0bf039bfcdfeb08c99ca48321d7ada8ef17e6f4c8c504868387f109b3a2cc8922c1b3d0f519bb8198d105da8fd7fd0b87af9c952495c0a1811ce39ab8e90982a8f8950eafc8bcad27bdd9c1991eb7a788f50ad6b5c8a11083d58cb92991e691a51fa1adb0fb0bc0bbf0a710eddbb4bf29fbecb9ab20f5ba81870d94c8c0b312c1e884cb2bcff989b721dfc0a98d0dfecee8b913abeeacd12cb9ffb1bd22c9c6d1930ee8d590bf04f89cb0954f04e7a83ae50390000803d5010503d1010706010303030306000dd8b4aabf013ae213a30303008973ecf3b4b35afd9dc3bd1ea9df96bf0301b0a821b029000803c50117deb7e9952bbaca93a124c1dbcbf909ecdadac50fd78ff68123b3a2a08d1cbab3d8e501e5b2e7b12df9d3ab9913a4d2b9e50cabe3f2bd2087f69cc925f2abb8850b9daac6d104a4bbffa91880cea9b521eed7bebb0799d6cd8720e885df13fcfaafeb19e7afcba72dc3c1f5b326cad3ae8b0bf5d2bcd709d8dfe4ff1db4f28f8b16bc83c7e32a9895f1ef01d1b7f1eb15adca9bf70eb4dbd4cf2290edfedb07de83cdc71bba95f7d314c1a7b0ab289db9dab72e87eef5f313b2ee84bf0cb9ffbd97209691e7a31df99f8fcb03a49e9e972adcc2f2af1087c280fb15f1f79cb729ce89c6c322d59aff9b08809a8de711eea3a2ed25cab5ccf91ed1c785d103fcc6949d09e6fbafd91dc38dd9e516ca9f92bd2aa6b1bcc92889bee4f10db4bdf3bd06bbcfac951a97e1d6a1208296f1dd05ad9680a92ce5bad4c11290b9e38d1bfec2f89301a9c286df28e1e6daf70e8ce5e9c313f79b84ff27d3adaf8b20dabee7e30685bdf6af0ff3c78bb523cfd9b5c11cd6eaee990281e9fce50beff391eb1fcc85bbf729ba8ed0fd4f04c38839e90390000a03c20104f19c8381013aa513980303008925be9ac78d13b981b9836484d7f3810301aef1219f23000805a70102979ee2eb2de3d7bfdf27b99a97c724a3fbc3bb14b9e29eff11a4c3caf30afa86a2db07e4e7cecf0a9d91e6a70787f3929b5db5ea832ca9eec6f71cbfd5a2bb19aab6ceaf12fff9a6970feadad28b0ea08ba8850b8aecd3f904e0afabe101cb90d7d520c2cee4991dadb0908d1782f2e7f513edd493e916a5feabc11390dfd7b50ce6a2af9d09d183db9128c8c1e7d525b3a393c91f88e5ebb11bf3c797a526b1e4b2b9239cc5dead1cf288b69519dce9e28909f2d0bdcd06ddb1e9c132f4c1a92bffad9e9d2eb7d7b5f52ba2b8e1e924f7fbb9d121e2dce5c511f8c3c1890ee3a4ecfd08b8e7c4e505a3c8f0d903d8f9c6d343daf2c728faf4fbaf25e5d6a7a315fbbd82e712e69eaedb0cbbe186c309a6c2b2b70bdeecca8f08c9cdf683029f90cdeb2debc9aadf1e81b086a31aec91b29714c1d489ff11acb5b5f30fe1e68bed0cccc7b7e106a28a8fc9038cebbbbd2284a9c8811eef8af3f518c4cdcbdd15afaef7d113e4dfcdcb10cfc0f9bf0aa583d1a7078fe4fd9b05c595d39502aff6ff8965a7d5834f04bba239ca038d000a05a901019fa1ebbc9101dcc1aab5f5708aafc3bd01ada9eebda111dbb7d2954efaf6cbf901c9b9f4bfc11fe3bad3a501b1ee96c3970897dcd6fb0182d6dacac301bff699c4a724a7e2d99b61c7a1d2ff01dc869fc6c732afe5daab01d786ecd1a32db0b2e58701a7efb0d8cf01e58eefd2b349c0b8e7a70186dff7e18b1aa8fceed357c8bbe8b702dd9ef2a93ffcddec8d01babbdbdfd510e5a1f3b95c8ce3eead0199aca2e8912cf5a7f5d96a94e6efbd15a9c9f9af52c988f39301cd8886e6db23b1ccfabf01b5bca8eab10be5eefe95019df0caee8727338d11a80302008903030301e0000503c40110d4d195cd013a9d13850303008949d1f4f8e973dcbba0e726c9beb5cd0301aed720fd030300890000000006e8bbabaf15a2e4ac9302d4d6d1db118effd2bf29efecfab308e7b69f9725dc88a0df04d3d1c5c310f990e0bb1fb3b9e19f0ce5ac86e71b9fd587cb04bde2d3bf12f88bd4a329fdf9eb0ee4a6facf2de2eba9810cdab4cde529cf86cfad08c6cff49121a7bd9c851f86c0e91d93d8c2b12bce81c39508b0e1828d16eb8a82f1049cfca8b912d7a5a99d2bb892d1910aafdbf5f527a4adf7bd069bf79ca11cd28beca52b8cb4ed8918bea792d126f8d093b51096dddfa91ed186e08d0c82f985d51abda286b926e2e1a1b105daaac69522cefcc7dd01c6c5ecc11aa7b394b528e1dc95991693cebae124cdf7bbc51489dc8df722c4858edb0ff5f7b4a31eb0a0b58707ceae80fb1688d781df03bac9a7a711f4f2a88b1e9ab1c3832cd4dac3e71a86cce9af28c0f5ea9311df83b6872099acb6eb0dcb9edcb31c85c7dd970bc1acafc919fbd5b0ad07adc7d5f515e7f0d6d92ec8ddfecd0dc0a7a3b12ab4f9a4f909acc2c9dd28ab86f88f07a2d09cf32497a29ebb038eebc39f228daff1d10184f996b52083bdc4e74f04a7df398f0302008903be0014120103030200130101000100
      (by decide) ⟨346, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block42 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨193,1,false⟩],643,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block41 (.nil))
      22 1826 0x506010701f00176a1a4ffb360d9eb919f35caf7b4f72083bdc6e37f9ccdd4bf69d593e6ab3ec6a08a8328fee69bef0183daa1ff856e92e890f14383f4b4c92dbcbac6b5018cd5cad491778e90e5fd4bff9d89d536b7e39bc1019ecc9bfea9018984e290955df5eeb3ed48aeb4c5d901a7c7c4d3b50192808ae5a166f19788f951a9dd9ae501ac8598fdfb0196bddf8fe76baeebb3bf55e7b1c5ab01b580c1d387019fb987e4f374aa9488cb5ee2da9ab701b9be95fdcd01a3f6dc8fb978e7e8b39163a0aec4fd01bdfbeaa89301a8b4b0b9ff3891bae8d52742a112bc01d6001b098301fedcd0970139af14a50303008977c1d5f2ab38c6c0b8c512eceae8970301ac8f239322000803ca0108b189b4dd1ff5f8f0892594f6cda112ef84ef8d0b878ecba922cbfe86d527eafbe3ed15c58a85d910b398f8c127f888b3ed03aca4f7c51af194b2f113899e8f8d63acb0f90682aa8e911dc799c9bd14b4a0dab3028eaefc9f07adacd9b71ef29c94e3178aa5f0ff04e4b492eb0a83b1f08321c8a1abaf1cb6b09e970a90bec0830fafbc9d9b26f4abd8c71f8cb5b4e30ce6c3d6cf1285c1b3e729cab0ef9302cfee8c9f1a94ddc7cb1fb3dba4e30d8de9c6cf05a5f3a2eb1ceae2de972289e0bbaf0fe3eedd9b0ad1fdd0832296ed8baf27b5eae8c7158ff98ab30da882e6cf24ecf2a1fb218ee5d317e5fea0ff0ed385b1f52697f4eda101cc91b0f9199180eca511a98ac8c128edfa83ed04a296c7c51be78682f116d594f5d904afa397c509cea0f4dd219390b08919ab9a8ca50785a8ae910ca4a68ba923e995c6d51ad69cd7cb08b0aaf9b70dcfa8d6cf25949891fb1daca1ee970b86b0908310a5aded9b27ea9da8c71ed7a4b9bd0cb1b2dba911d0b0b8c129959ff3ed2082a784e30ddcb5a6cf04c9bcb7c54f0594803cf1038f001003c9010f81adff8301398c148e0303008950b594b3a77edae7f58954ebe0ff830301aba522eb23000805b90109b6a2abc112a5bf849d2483f8b5d502a7abc9f10487d1c0fd0cf6ee99d91ed5a7cb9127c4c4a3ed23f699b0b50299ccc4d113f885f6891ce7a2cee51ec7c8c5f127b6e59ecd0ec9b58bc517b8d1e4a11bf0a090cf24dfbce9ab0bf28cd6a314e1a9aeff16c1cfa68b1fb0ebfee706c3bbebdf0fb2d8c4bb0be4add18314d3caa9df26b283db9704d5b6efb306b5dce6bf0fa4f9bf9b2183b2f0d329f2cfc9af1698b296ab1f87ceef87069a9edbff0f89bbb4db10e9e1abe719d8fe84c36bcdf1bb09daeaca97068cbfd6df0efbdcafbb20da95e0f329c9b2b9cf5deeec9b09cd8bc4f71babc4f6af249ae1cf8b28d2affbb906f5e38fd518d49cc18d21c3b999e923a3df90f501c792a59113a5cbd6c91c94e8afa518c6bdbbed21b5da94c908c8aa81c111b7c6da9d1397ecd1a91c8789aa850399d996fd0c88f5efd910c0c49c8719afe0f4e342b0e1db09b1cdbab70b91f3b1c31481908a9f25dfc9bbd70482fccff308bacafca111a9e7d4fd2388a186b501abd49ad105e3a2c6ff0ed2bf9fdb138a8dcc894f0591b03cab038e000605bc010a05ba010189d8eb83cb09c8aae89701ae9788ceaf2e86c8b2fb24dbd4d5b7778383c8c34999f2a09b019bc1a193a701c4d4f8cced44c4b8b1b916dba789916982d5fc9d5fd7e29ed901b1ff9191e5018495ffe9bd0485bfce896895a4d0f101babcd3c3fd018cd3c29bd50cc38280a103988ea2dd55bfbd95e927d6abedc179fddae0cd01a391b29a932380f1fedf01c7cfcfe4f747bf8fc9c33e949bebff0190bbcadf8b62d2b9b6e301b4f9e8a9ef0bd5d0d4f55dfcffc8813093ee9fd90182bb9d92e501abcef4ccab2bbeb4b0f754d28beabd273dd512910302008901da000604010300030304000803cc010303060005f29981910139c113ec0303008948e0f4aedd57b9f0d3b374d1c6d1910301acc422b0030300890000000015b1e8a19b06c4cd87cf14c7ccd9b705dab1bfeb12f395c9ef0485fab0a31288fa828b039bdee8bf0df5f09b972ae68b86cb0d8bd4d3b329fbefbee70bb79dc3eb28a7b8af9f0acd81fc8727bd9ce7bb2086cf9ad51199b481891f9cb3d2f110af98b9a51dc7fcc3a90edae1a9dd1cdde0fbc50df0c5e1f918cad794d109ddbbfb8517e0bbcced08f3a0b3a1168c84bda5079ee9a3d915a1e8f5c106b4cddbf509d2e788c926c381f3fd08e8cbc0e525d8e6ac99079494b19d2484af9cd106a9f8e9b9239a93d4ed0296ef82c51f8789edf901acd3bae11e9ceea6952bb5d2b0991cc8b796cd2acbb6e8b51bde9bcee914a7ce828305bab2e8b713bdb2ba9f04d097a0d311e8fbaad702fbe0918b10fedfe2f30291c4c9a70cebd5fbff29dbf0e7b30c81bab49b28f1d59fcf0aad83a4d3279d9e908709c2e7dcef26b382c8a31efcb4fbbd108f99e1f11e9299b3d90fa4fe9a8d1cbde2a4910dd0c78ac51bd3c6dcad0ce6abc2e105afddf5fb229ff8e1af04c5c2ae9721b5dd99cb19ff8fcce50b91f4b39903dba6e6b34f0587c73bc60302008903c40006040103030200210101000100
      (by decide) ⟨321, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block43 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨193,1,false⟩],601,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block42 (.nil))
      17 1451 0x706010303030600038f8bbca701379215890303008951b6e0cffb51bec0bcf568e4eea4a70301a5b824c028000805ba0118f293a2cd26d9f8edb91bc38495d102c4a9f2fd20e4e5fbd907e68bd98523b5d6eedd0ab6fccc8909e3cbc0b117cbb18b9d0cb4bcb3b51a9ca1fea111d69e99bd1fbe83e4a914a78f8cc1228ef4d7ad15cfc7c68323b7ad90ef18a0b8b98726889e83f31dc29a9f8f04c3bffcbb20938b92930794b0efbf06c0ffe3e714a8e5aed30991f0d6eb16f9d6a1d70eb3d2bcf31c9bb887df1184c3aff71eeca8fae30f8ab08cef1cf295d7db11dba0fff31fc386cadf16fd82e5fb24e4e8b0e719cdf3d8ff4f99b6ab26e2a898930de3cdf5bf02ccd99dd710b4bee8c307eebb83df15d6a0cecb0abfabf6e318a791c1cf0be7e4b0a519cfc9fb910eb8d5a3a91ca0baee9513dab789b121c29cd49d16aba7fcb524938dc7a123bfdcbbc90ac18298f52690cdaecd0d91f38bf904cbefa79512b3d4f281079ce09a991584c5e58508c598d3db16acfe9ec70b9689c6df18fdef91cb10b7ebace71e9fd0f7d31388dc9feb20f0c1ead714b194d9ad2298faa499178285ccb124e9eb979d18aabe85f32692a3d0df19d2f6bfb54f058a983f9d0390001106880188e7e28dff4abe92ce9b018dd388bc934fa9b8fcaf0197a9d598bb598085d8d7019c94fbc6cf5debac86eb019ecaceddd960a0ff9df501a3b5f58bed658ca5cc8901ad8cc1e8956ee2f2a8b101b1f7e896a973ce98d6c50aa8938fcd018be6d8bda90f93b9bde10190d1feebbd18ea869a89019aa8cbc7e51dd5acc89d019f93f1f5f9208affdfa701a1c9c58d8324f6a68dbb01a6b4ebbb972eccf2e9e301b08bb897bf33b89997f701b4f6dec5d335edecaf8101b7acb1dcdd3ad992dd9501bc97d88af13d8ee5f49f01becdaba1fb3fc4b98ba9274ad4138001da000b0687010a4f01ace0c9e90137a014fc0303008942eef19fd545d9919dbb179ddb89e90301a5e124a92200081c010fb0e8b5ff44c982b10d9ec4acbb030583f13ef5030316000e03ca0110f58ba2f50137de14e2030300891ff782b5f163c7f3b8df718ba3d2f50301a79a23fd030325000603970171d6bde71fd49798eb0da8fff2f30493b49ff72697d2dd8b1d82878a8f0ad6efe49701c1a4919b20f3b2bfd317dde6ecd705b2cfc6df249590a1e31ea1a2b0f7158bd6ddfb02e0bfb88321c38093871cf89aa9c913e2ced6cd01b7b7b0d52099f88bd91aa68a9aed1190bec7f126ddb3cff91dc7e7fcfd1581e9fdb50bec9eaab921b993b2c118a3c7dfc512afd9eed9099a8e9bdd1ee783a3e515d1b7d0e9059589a58d23f7ca809111ccb2da9908b6e7879d02c2f996b121a5b9f1b50efaa2cbbd05e4d6f8c12596e5a6f91c8199d3fd09d682ae8540b6db8922c4d5989d19af89c5a10783f29fa925e6b2faad219bcd90ef188681bdf305daea97fb24bdaaf2ff1ec9bd829315b3f1af970388da899f21eb9ae4a319a59ce4db108fd191df25dcc699e71cc6fac6eb16d38cd5ff0dbdc18383238ab68b8b19f4eab88f15aa84ced10c94b8fbd521e1ae83dd18cbe2b0e112d7f4bff509c2a8ecf91f8f9df58115f9d2a28511aeecb8c70899a0e5cb1de695edd314d0ca9ad71085e4b19906f098de9d02a5b2f4df4f0590d63ea8030200890000000396000901ee0101bdccd292d701a4deb3b3d37381f5f5cb5a93d796c701a58e9082f3018c9ff1a3ef5ac3b3e5e741d59586e30198eeeefb81018080d09bfd4ea492ddf535b5f3fef10180b0aceb9d67c28e8c9935e5d0ce911cf7b1ef8d4fb3a8cbd536c589ecd104e8ccaec901b39c80978536f4e6bbf11e86c7dced01b3cbdce6a5019addbe87a12ad5c5b3ff11e7a6d4fb01a7acbbdeb3018ebe9cffaf129783a49b01c0cab78cd7018eedf9cecf75ffdaefcb05f7e29ca901b4ab9684e50182ced8c6dd69e0b9e7d901c0fa93dbf701a88bf4fcf33883fca9d127459712d20302008901de0006040103010005040103030200190101000100
      (by decide) ⟨300, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block44 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨193,1,false⟩],543,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block43 (.nil))
      22 1000 0xeaac8dbc101319016a70303008948819aedcd20cdc0eac32dc194d3c1030193b026d223000805c80115d7a0cfab08bab9fc9f10d1bed78703b4d883fb06c5fae6bf1bf9e694b301c098ee9b16f4849c8f0af48195e720a7ecc3db05ee9f9dc31ba28acbb71eb3adadfb1196c6daef19adcbb5d70c90e4e2cb16eadab9c509cdf3e6b911e4f8c1a104c891ee9507d9b4d0d91d8d9ffecd02d3d2d8b51887be86a90c87bb808121bba6adf50781d987dd1cb5c4b5d11fc6e7989512aa80c5891ac1859ff10da49ecce51991ce8df90bf4e7baed148bec95d506ef85c2c90a80a8a58d1fb493d38104fac6ace91aaeb1dadd0eaeaed4b50191c881a909a8ccdc911edcb88a8521eddaecc914d0f499bd1ce7f8f4a50fcb92a1991aa587f8930d88a1a587159fa5ffef0882bface30b93e28fa720c7cdbd9b068e8097831bc1ebc4f70fc1e8becf02a581ebc30abc86c6ab1feff1f49f30c2d5e315e4ae83d71dfbb2debf10decc8bb31bb8c1e2ad0e9bdb8fa116b2dfea890995f996fd0ca79bf9c121db87a7b507a1ba819d1cd5a5af9104dec9858b1a92b4b2ff22a9b98de7158cd2badb1fe6c891d512c9e1bec91da3d795c34f04e9a242f703020392000a02cd010c01ef0138bbc9c0cd01accce3bea136e1c3b3c901aaf2ddb19d33adb799c101a7bed1979531d3b18cbd01a5e4cb8a910188a9e387bb4db493828f0186cfdcfab74bda8cf58b01839bd0e0af48a680db830181c1cad3ab46cbfacdff78ffac92973e89dc8ceb77a5a685933cafd5ffe773f199eb8b38fbc9e5df729793de8737a1c3d8db19e6dbd685018df7f5d3d9188cd5c981018c9defc6d514d8c9aef90188e9e3accd12fec3a1f501878fdd9fc969d4f59cf32edfa597c767faef8fef2d859f8ac30fcab787ed0183dbd185c166a0e982eb27598113f201d5000b02d1010e5c01085601ee96e5a30134b115dc0303008942bfdde8c76c8bf8e3e948c8daf9a303019d9425d02200091d01f7a593d517b1a0bdbb13fc97e3a90304fda74195030300890000001b000801f5010706010303030306003ce5d9a0810190c7ee8fa57def91a3ed17b49fc99145e4fae1c50199c78fd0e90186eeb2e5b120b3c18ad54aa4cbc2a7019e86e0b1cb018bae83c69324f391ebb753a3ed83eb01a78681f38f0194ada587d72df2b3acfb65a2b086f301b984c4f69701a6abe88adf3ff0f6b0836ea1d1c8b707e6dfeddb01afab89cca348f097f1c772e1a2a9990ca6b0cebd01b3eadaad854dafe8d2a97be0c3eadd15a5d2908102ccf5a4c956af8a93ed0180a094cbbf19e5a2f0e3078cc685ab5aeedaf4cf0184dfe5aca11ea4f3d1c54895fe8997274f9a13a40302008901df0006040103010005040103030200230101000100
      (by decide) ⟨271, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block45 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨193,1,false⟩],489,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block44 (.nil))
      21 1048 0x7cf09bdfc509a6c2b1f953c7f1c0e178d8c98895779d83992687f4cacd70a9a3d9b50195b9fba0e95bd58eca830180e5e691b732ace4ab9f57bdbbf2d378b6c0e2d704ece7b58b4f8e96c3f3749eee8ba7199ef49eff3eafcbe6b30188d0faf59b1587a1c7cf3680a6b7d35b90fdff870cd7fc98ef31e8d3e0a30190de97febd1d94bed0f167b5eddfd9018cc6c5a78d14e599a29139f5f0e9c50184979ff8ad10cdc6cae16fc38ae8fb0194d3e2b0af469ae0ca976babb891cb31c6cbbae556d7a382991cf2b6abb32759e115a601ce001605ae010aae9fe4f3017be128ba0a000605dd010786e1aadb01fcd8a18f17b4f6e2f712aaedd9ab18c4f0feaf13bae7f4e309a6d5e1cb049cccd7ff1bf4dfd0d716ead6c78b0cd6c4b3f307ccbbaaa70de6becfab08dcb5c5df1e94d487c7198acafdfb16c5c6b99511bbbdafc907a7ab9cb1029da292e508b7a5b7e903ad9cae9d18e5baf08513dbb1e6b90be7948a9106dd8b80c51c95a9c2ad178ba0b8e11da5a3dde5189b9ad4990e8788c18108fcffb7b515f6e0818910ecd6f7bd06d8c4e4a501cebbdad907e8beffdd02deb5f6911896d4b7f9138ccbaead0b98add285068ea4c8b91bc6c38aa116bcba80d51cd6bda5d917ccb49c8d0db8a288f508ae98ffa905e994bac35f8bb0f71697a9f2df118da0e99317a7a48e97129d9b84cb088988f1b302feffe7e71ad792e0bf15cd89d6f30bb8f7c3db06aeeeba8f0cc8f1df9307bee8d5c71cf78797af17ecfe8de315a7f9c8fd109df0bfb10689deac997fd5a2cd0799d8c7d1028fcfbe8517c7edffed12bde4f6a10ff8e0b1bb0aeed7a7ef5ac594d71b9cece08b18d7e89ba513cddf91d91188daccf34f04b6e8468a03020390001102e601e18fa7a502d4caf8ab05e2f3d9990350b011f013000801fe0132b0ba93a30ea3f8838f64b0b2fba740a3f0eb932a8ae5b2ef05fea3a2db5c8ade9af337fe9c8adf25f7fb82d501ebb8f2c157f7f3ead933ebb1dac51dd2a6a2a10197eba3aacd4fd29f8aa52bc5dcfa910d86fce1b901879ff9e9e53f86f5c9bd1afab3b9a904e1a881857efaa589b136e1a0e98912d4ded8f54ebdd0eb7ae7bad99732ceb6b8ef0ec1f4a8db0196cea888f772c1e5f8e32aa8e1d8bb069c9fc8a70192bbbdd8dd6eaefbc8c92695f7a8a10289b5988d018ea8d3a8c36a9c9198af5895f090a5275ae614f50302008901d0000604010301000c6801daa289a506b8bca9cb07b1db96b90348f511a10303008903030600030326ff16e7008209adf9d6f546fa98fa9b17d3b2fe89030189e327c23800081d011a89f4e6df17ecc7fdd11e8398f19b0304d2b344b915001252010180b1ceff012faa16b703030089028191f2f3208bb8dcfd4f9c84eeff03018e8026ed2300081d0115c0f295d91cd6b7cfb709c7bd9abd0304e49f43a60303008919000a0601030302001b0101000100
      (by decide) ⟨244, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block46 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨193,1,false⟩],435,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block45 (.nil))
      24 835 0x399f1e48b01799f14be0a00083201030325d516b5008208000e03930106a0eba5f502abeaa5fb08c8e689e90370ad148314000852011ed4cee1015ed42aa30900061b011abfbbbdad0ce5c8b0a304a1edbae10303eace499d150012530108f2f789cd0aca84aca303c3ac8ee103699913c003030089030306000bbaffcd870163ce2a802600061b01148ee6d9db16d7eb979511ab80f9870303f1e348e0030317001005a0010303030306003a9283e9894b83cfbacd6ce6e6ddd57dd8b2af993d92dabeed4e84a690b16fe7bdb3b90180d98984fd3ed385e9df4fc4d1bba371a7e8deab018299b4afef41d3dcbfc352c5a8918774a8bfb48f01859a8b85d347d589eb8b58c6d5bccf7aa9ecdfd7018b9bb8b19b4ad5e0c0ef5bc7ac92b37daac3b5bb018e9c8f86ff4c968bebe15d87d7bda57eeaeee0ad018fdcbab1f14f96e2c1c56088ae93890181ebc5b6910192dd9187d550d78decb761c8d9bdfb0183abf0e18301949dbcb2c75297b997a9638984e8ed218381cdcf2758ba15c80302008901dc000604010301000b03b20102c6e3eaef0175e228fa0303008900001dcb90dcf704bd9591bb0ff7eecec315d59bad8713bcd2dbdb1999ffba9f05e9b0cda70bc6ddabeb1e8aff83a304fd83b7e710b7dcf4ef169589d3b313fcc1828719d9ede0cb06a99ef3d30c86cbd2971eaaf696b9059cfacafd10d7d4888516b580e6c9149cb8959d19f9e4f3e106c99686e90ca6c2e5ad1eeae4bce505dce8f1a91197c2aeb116f4ef8cf514dca6bbc91ab9d39a8d078984ad950ce6b18bd97f98dfbd06dcc5be8112979efb8917f4cbd9cd15dc8388a11bb9afe6e50888e0f9ed0de68dd8b101bf8785e9079cb3e4ad12d78da1b518b4b9fff9169bf1aecd1bf99e8d9108c8cfa0990ea5fbfedd01defe98ff07bcaaf7c312f784b4cb18d4b1938f16bbe8c1e31c9995a0a708e8c6b3af0ec5f391f3029eecbfab07fc999def13b6f2daf719949fb9bb16fbd6e88f1cd983c6d309a8b4d9db0f85e1b89f02bee3d2c1089c90b18513d6e9ee8d19b496ccd1179bcdfba51cf8fad9e909c8abecf10fa5d8cbb502dedae5d708bc87c49b13f6e181a319d48ddfe70d8d8ffa8912eabcd8cd06a3bef2ef4f04a68446f70302008903a4000a060103030200230101000100
      (by decide) ⟨217, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block47 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨193,1,false⟩],385,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block46 (.nil))
      18 179 0x400194701fed098e917f3fe82e707fbffabcd0302b2ae4ec8140016019501198117c700820303030900092f010901980182028693c49d04badafef30a8fd9db910302e2f24db31600144e010996f6d3cd06e89cac8302a2dee48103018c8615bb1500084901030338bd2c85008219f4b5e4f105fda9f9df01ff8dfdf503038cc24ca50303008921000c0601000000000303030306000286d190fb017de114e2030300890303061b001c0101000100
      (by decide) ⟨192, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_64Block48 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,2,false⟩,⟨193,1,false⟩],641,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 43 0xc0c01121a010a2501060801072001050a010826010b0d018201000501010f0f0103030200350101000100
      (by decide) ⟨320, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block49 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,2,false⟩,⟨193,1,false⟩],367,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block48 (.nil))
      32 65 0x60601000000000400060a0161ba56f8008206000619010187d655f00082030303030b00071001050a0106100103030303030500050401030302003f0101000100
      (by decide) ⟨183, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block50 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨193,1,false⟩],333,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block49 (.cons rankEightThird11component_64Block47 (.nil)))
      24 93 0x3000e018601191c010552010750010a25010a230105d7c5b3b501019d8a51db030300890f0007060109290103030600019e8883930101bc9317dd03030089030306160006130182030303040007060103030200270101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block51 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨193,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block50 (.nil))
      20 89 0x55001b7ae02b5db0082030309000a50010a40010baac0ad169dc1a31284c189030388df1ed8120008120109a18bf30102e1921da50303008903030611001c260111140103030303000b12010a060103030200210101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block52 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨193,1,false⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block51 (.nil))
      21 102 0x30302000e3b010c6f010b86d3d499b90111cd05f00303008903030303030003030618000708010534010b30010834010303060001ad86bd8d01f6d5c1e30285b28fc1036fbf21b70303008900000303062100070c01181c010e1001030302000d0101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block53 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨193,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block52 (.nil))
      16 59 0x30302000726010b3c010822010aab06ab008203030303030b00081401061b0182010005120105040103030603000d080103030200170101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block54 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨191,1,false⟩],1119,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 49 0xe2801060a010c1001050002000514010a06010000000300050101030500030305000606010102008104003b0101000100
      (by decide) ⟨559, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block55 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨191,1,false⟩],1011,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block54 (.nil))
      34 499 0x703fd010903f30101dce996e6c7029ae6eddfc357a6ced1bb0195a4a5cab7018bdd8ba7a301c9dae2a09f069ac3929744989a8b93639785c7d101a194dcc0cd029d908ab2c51bd294abc1128afa88ad5088d181a901cc83fef3a1028a81d5ec9d01afaeb089e501edac8782e129ebe7f4d967e9beedd55ea2a4cac1019c9ffbc3bd02989ba9b5b516ddb3aeb135dc9eeaef73d9f5e3eb01efd5a3d5e302add2facedf02a48be0abcb22cdeaa4c7019ec99896bf01dcc6ef8fbb01fbc5dacbf902b9c3b1c4f5768392b6ed01b480e9afe901d2ffd4eca70290fdabe5a302affc97a1e1271ab70edc01e0000c01e90152e396a08b65afb0dc97018ac7e5d4af019d948090bb01fa9184bcf7028cdd9ef98302b1f5d3f19b01aeb7cda70ad4c4ebad1da0dfa7b942b9949fd15585aedbdd01b282b3889901c4cecdc4a501e9e782bcbd01fcb39cf8c901bdcad8e1f101d096f39dfd01f5afa896950287fbc2d2a121e5909edd34b1aadae959c9dfd3816c95fa8f8d75bc87ad93018888a1e99f01ada0d6e1b701bfecf19dc3029ce9f5c9ff02afb690868b11bb8e9ea32487a8daaf2dadb5f8b53ff9d0b4c1659285acd977de9fe8e5018184ad86eb0193d0c7c2f7019cf6d4e0fd2719eb0ed10302008901e100080a01080e010808010610010303020006040105000303030500400101000100
      (by decide) ⟨505, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_64Block56 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨191,1,false⟩],885,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block55 (.nil))
      35 1179 0x603e50101e7ecb9d19b01c4c7a7a5e77dfd82ceff5ad7f0a3cb01c193d6aac7019deec3ff9357a49fa8ab33ff8cfcf722acc3e79d0295fcf39be901cfb2cec58101ac8dbc99cd0292c9a2a0c901efa48ff59501a8d9eb9ead0185b4d8f2f901c597dbd3a101a1f2c9a7ed5ba8a4d185388392a5d1019ebef8accd7b99e6819934cfc1aab111aaaefefd0296cda7c9a301f3a8959def01acddf0c7870189b8de9bd301eff4c4a2cf01cccfb1f79b0186858da0b362dffaf4ff518db1dfa52de89fb3f101fe93bcbd8901daeeaa91d501c99be0fbfb01a5f6ced0c70194a485baed2722ef0fe001e2000e01ed0101e390a4babf01fce4dda99b15c0a3c6d32f94dcb5af01afbaf8defb01c98fb1cdd701fcb8a3ab8f02968cdc99eb08a9cd919921fe85fff555a6f7ddad6efbb0cc8901efa1ccf5d50288f685e4b121d1cc81e93ba684f0c50187f6f5becd01a1cbaeada901d4f4a08ae101eec8d8f9bd54a1c9e3896df682d1e501a19ef4af9d01baf3ad9df901c7ddc9d5a701e1b282c4830294daf4a1bb13e281d0970194889df9e301addcd6e8bf01e185c8c5f701fada81b4d30287c49dec8106cbab9add39f49cf89553c8d5e6f160b2f29e9f7a87ab8cfb0186f1c7c4a92721e00fd301df00080282010303000300050a010a0e01070101030500030305000a98abfff701f3bff59ab364d6bbcfab1da1dee9e70299d2daee9301d29dfe88cf43b4c4bdc702acdc8dd88370d3cca5a1299eefbfdd01cb91dbf4d50183dcff8f914fb1d593bd07fcf8adf901a9efe4e2f162bb87fdad0cede6eff501f695b08ab167abf6bfa91ff799d9e5029ca895de9101d4f3b8f8cd4689ffadc502afb1c8c88173a987959f2bf4aaafdb01cde796e4d30186b2b9ff8f52879083bb0ad2b39df701acc59fd2ef6590c2edab01d9e4a7bac90192afcad58503c69189fd01eceddaa4b930e598f1d7029a8ce28c935e84a0d9b1271d940f8901e1000b01ec01e5c6d8cff50185f9db83e901f9a7fadbd10199dafd8fc502a0eabef38901c19dc1a6fd0283c68ee501d4fee3b2d90bf49794d301deefb4b8c71fd5b9a0af01f2d0d6c4a34797fdb7e7029a939adbdb5af99fc3c302adf4bce7b701bddfc9fe8f5e92ccb28301d1c0ec89eb71f3eebddf01f983b0a1a30199b6b2d597028ce4d2acff01ad97d4e0f30296d5a3b2ed01b788a5e6e102aab6c5bec901cae9c7f2bd1fb0eee68101f2ac8c89f5339290f1dd02868dae95d13d82e1f7cb028ffdff9bbf50e48483a702a3dfa1a79b5ad4d5899502adcff2ad8964c5a68f83271cd20f8301e1000a01e40101c9d1a0d9b9029c8ba490bd018adfa6aec501dd99a9e5c90cfbb1d8dd5fb5b58fe10284a9bbfde920c3bae4ed01e4f0bee8af018abdcfb301a5fec4bdbb01f8b8c7f4bf289acfe7d37ad4d39ed7029fc8da8cdf3be2d8f3e3029baefb869b37c8f9ed9f01dcbd80dba702aef78492ab5ed98c85bf01b1938fbcc31fe791dacb72a19591cf2e94c59152e897fc9501f7dc9eea9d13f69dd1a179f8aa94b501ccb2adcbb93b86afe9c1018dc0b3a0c51bcdb2d4876e87b68b8b0292fbbcf9932f95bbe09701f3c2bfe3d90fdcbecadd01d489c2ce9f271c980ef70302008903030301e100420101000100
      (by decide) ⟨442, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block57 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨191,1,false⟩],769,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block56 (.nil))
      33 1383 0xc01ec0101849ff7d4d330b3cdccff7ae299ddd726f5efd68367e6ddefdf13fab3e88b5ea8fff8e30abcd5f18f01d2cde18da57ee1b785d101c9908396a975a3d98ed501b694c7a8b162a89da0dd01acd6e9b1b558eabfa9e17da293dec929b5e9d6f573e4b5e7cd1ff88bdff960e8f9f9d50cfccff28157ab9c82d903bef1fb8501cbcffd979b77e3d38fc701c2929fa09f6ea5f598cb01af96e3b2a75baab9aad301a5d985bbab51ecdbb3d727f6c6afed01c691bcc8991eb8e8b8f101bcd3ded19d0192ddc9cdb33ef19fc5df14fb8ac1f5272df810f401d4000b01fa011106010601000503ce01050034add1e59f01f5c7bef6fb7dddde9ab341e8edec8f13af99c4db01d4c986d6b75cdfa5f9ef20eab5cbcb0181b7ac94b945c2bbe69501cae7b8c9cd018ef2c89ba960b8f3f3f524c483c5d101a9e980a9896df48ffae51ebc83b2ed01dfd5f0c4c967ec8fe8812bf79fb9dd01facca8d2a901bed7b8a48546edd7c7bd0af8e799996bc5dde2872fd0edb3e301b4f5ea979b7980f9e8f74ac7a5c1c30ed2b5939f0193f7b1f6d75882c1c8b301b8cfb891a17cdac7e2fd04f0e786b501c68ad4989129c8eda0ff01eae2dab2db4ea0f3bbc9272aaa10c401d8000e01e6016fcebf90dd55f3a0a9f122bce2dc9908e1c3f5ad018793fca3916db8ddbca53a829feecd20a78187e113b9b1d4ab01f8d8e59dbf01c5a2a7cfe701abc788e8fb2afeeee6df11a3cffff301dce7e4e29b01c38cc5fbaf5a89e98bc740aecaa4db0cf88cd78301f297c0a09771cfa69dfb57f487b78f24bdc9e9b70ae2ab82cb01fcefadff9501e3948f98a901afddd1cad1019682b2e3e515ba98e1c901fad9ccaadd01c7a38edd8501adc7eff69901a0daa0c2e30186ff81dbf753c8c48e9f39eda5a7b32cffd5f3fd13a4b78d9106b6e7d9db2729b610bd01d8000c01ed0105010103018af9e6d9cb6692a4cbd71cc3a0afef01fff1f981fb47ecaebcb72384ecaec301e1cc82f2db01bce4c0e4e726a5d2aded01be909ff901c085a6e491019b9de4d69d01ebaeb4f0d901c6c6f2e2e57cf7eec6fd5890acb9896593c4b6b140ac82a8bd01fef398ecd501da8bd6dee122868c999d0285b4e4eba901bbe5e0cfc10196fe9ec1cd3fb08ad301e3ee88dcdf019a9f84c0f775b7c2b38301c5c892cdbf01a0e0d0bfcb5791cca3e332aa8a95ef01a481b6bef57f99f4b18135caf0959910e3ae87a50182badab0ab5dd398a2b701cfaac4cbbd2726ef109801dc000f01ec018581b5aead01e5f98de281019a8ec599a901fb869dccfd01c4a8e4efa117c6c3f2f501d9b5f4da9d2cd3d3ddf15d8fbff7db01be8798abaf729ccfe2d701d394a896ab019cb6efb8cf01fdaec7eca301b1c3ffa3cb04e1dea79f0dabd58ab76ea3adbe8b22b8e4f5b30183b0bda9874cd384cbab01adcadcfeff61e094b6a701c2d7ece9fb01f393d983e546b1b887b90288a0e8eee15bbec7f2b524e18f94d90185d8e7c8ad39ee9effd5019ae5f7b3a901cba1e3cd931ebfc2d0e701e0aef3b88f33ccd2bbe36488bed5cd01c5809789a101f5bc83a38b2725a5108201dd000c01ef01030301a8ddfd9bf301b596a5f99f01ce86f7b3f701dabfa091a30992fdc3ff15cba6a1ab2ebbf7dc833af4a0b9af4190b4e8854dc8ddc5b166b9af808972f1d7ddb501b18ba3b09101bdc3cc8dbd01d6b49dc89501e2ecc6a5c10181bb92a0a9018df3bafdd501a6e48cb8ad01b39cb595d901f1b680e8b501fdeea9c5e107998ce0b913d1b5bde519edc9ecbb26a5f2c9e73f96c484bf4bceece1eb0189e8b8b4c70196a0e191f301af91b2cccb01bbc9dba9f701c1e5efd8cd01ce9e98b5f901e78ee9f0d101f3c792cdfd01f9e3a6fcd302869bcfd9ff028cb7e488d52724e50ffb0302008903030300030301ed003d0101000100
      (by decide) ⟨384, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block58 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨191,1,false⟩],679,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block57 (.nil))
      27 1377 0x703e001c5c0a7bdb358978b90df528da4d7b701b9acdacae33feff1abbf01a78fa79eeb01a185c0e5c333dca4b8ef01d1d0a8c2c564a78c95f15e9da5dcc901c5bcdbcff54bfff2b0d101b39fa8a3fd01ad95c1ead53feca5be8115a7d8ace97cc78ea09576bda7e6ed09948bba99649ff4baf501cbbfaaaea101c5b5c3f4f9588ca7c8a521b7d9b1fb0188d78fa5a70182cda8ebff15a48cbfab70aff5c0870386d993b301d1c5c4fa8b649ca8cdb72dc7dab78d0194e790aab9018edda9f19121b48dc4bd01bfa891ce9351fef5a1bf1baaa78b95273bbe128601d7001601ec0106fb82ce9560a9b1c38938f9debcf10192a88db1e5019cf7969aa91c99949f9d01cef5f289854e97f08df90de8ef90b367979e85a73fe7caff8f019995f9f48301a3e582dcc7238780e1bb01d5e3decba35585dcd0971bc4c894ef74f2f789e34dc3a483cb01a6f1d2f8bf01b1c0dbe18330e2d9e5f709b386dfdf62e1b5d4d322b2b4d78d7be0e3cc8154b190c5e901addfbfbadd01b8aec8a3a137d0c6a89510a0f3a1fd69cfa296f129a0a199ab0182ced08e9f5b9efd888701b4cdabfcfb749eaaffb501cdccd9f4a9018d9dd8f6e32738c311e801d6000a01f4010507c7010606010503d101060001a996f5d1bd018acdc7d5d14dbaebddf92ef1bde28d77bedca6f158f5aeab851be2d2b3ad01ded5a8e7c15ed2cfd1cb4089a1d5df02f6c5de8701c5e99c929b2cfab6a6ff0eb188ab9301b2dab0e3bb01949182e7cf01ab868881e7018cbcda85fb4fa9fe8ea330e0d092b779adeed79b5ae4c0dbaf1dd1e4e3d701e0c4bb97eb60c1e281f541f8b4868904e5d88eb101c7d8aec2c52ee9c8d7a910a09adbbd01b4c9c393e50196809597f915fdbc828301d8f092b697019bddb6bebf7d9488c2d301decdb3dcdd01c08485e0f14081accafb27359811c301da000d03cd01ccb7f1c3837b88e390ef01bbd2bfccc76aa3b19ab3019a87dbdfcf48d8cdadbb0189a2a9e99337f39bb6ff0f9bd49df501a194bf8be101e1de9bc7b90190af8d95a501c093b7dac16ee4a9a8ad01afae85e4855dfef7b1f15bb38c93d90a83fde1c54acdda9d9d01dcc6c58b892982f6b0a501bafbe19e91189dc4b9e901aa96afa7d50181bee88ecb308fd9dcb770d9b6988f1faaa7e5fb4f8ed2ab9701e187bd99833ea9a0b4db01d0a28ba2c701a7cac489bd569bb5d7a90196e592938145b683e0ed1cdebcc7e301aed7a7b5cf0185ffe09cc52734bd11ba01da001203ce014abdb782e7018eb0b0d4e32f96c0f8db7389bacad701dfc8b7e4c33cbbceb6bf01c4a1c1dab72194d8acb3438e9595b10187818ee7ad27e79f8ba56bda98dda101d89995f78d358cacc98901bcf29fed8119e5b6befd34afd1bac578a2cb8cc11988dbb0b95cfbd582b501c9bad29ca126ade8ee9d01ae93dc92950b86f2e4912d80afcd8f70f3a99f8b11d9b9c38355ccb394ff01c28bb0aeeb1efec780e701a6e4baa4df03d7d0f6db25d18ddfd969c487b1d50aaa97d5cd4e9d91a7c97096ce90c701b489c7e2c301d68384cbc12732d711a801d4000c01e8010188e8fe91e53dc7e49999018ff188988144cfee9fb5019e819ca4b952e082abed01a589a6aad559e88cb28901a8cdabade35dac91b59701afd5b5b3ff64b49bbbb301bde5c9c0b772c4afc7eb01c4edd3c6d379ccb9ce8701e89685e5df019cf4ebed9306b2b7fbfb01a3fcf5f3af14c2cc88b301b28d89ffe71bcad68ecf01b9959486831f8edb91dd01bcd99989912696e597f901c3e1a38fad34a6f9a4b101d1f1b79be53baf83aacd01d8f9c1a2813ef388addb01dcbdc6a58f45fb92b3f701e3c5d0abab49bf97b78501e789d5aeb94d839cba93273282119f0302008903030301e300052201030302001c1c01030302001b0101000100
      (by decide) ⟨339, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block59 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨191,1,false⟩],619,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block58 (.nil))
      20 926 0x55dcf097bb32acafcd8701aa8586989f0186d4c5cdeb01949bdab9e770eb99efb32a8a98dacb06d9d89097549ea3dafd30ede390c901a8c6b9dbe1018595f991ad0192dd8dfda96faccdb2f528cbcc9e8d059b8bd3d951a18ae2812df0ca97cd01a5c9a0e2e5018298e098b1018fdff584ad6cafb4b9f925ceb3a591029df2dadd4fe2bea5c32cb1fddb8f01a48ad4a6a70180da93dbf3018ea1a8c7ef6af0e7fdbb248fe6e8d35fa69e9f4ea3f1e9852af3b19ed101a2cc87e9e97f9bc79fb50ea6bb8a9b01a9afd29fe738bac68acd2749e2138801d5001401e90101b0a4cbcadf77a389a2bb05a084d1f3018eb083e9cf33b9f9e09b01bcc9f8f7f74ac6f4a7af11c5b1ff8b568db1caf91d8befa2d56d9aac928d3498e9e9e9019bb4a1a0b562b2def89101b2c19be7c979bfd9bfa563f0bf8bad2aeefce3897afdb9d2c141fbf7aa9d01a997aee0e97095ecb8c501c0a4a9a7fd0187a2e6ffd909d9a58bc70192e9a4a3a320e69fd2db01a9f69eeab74f8094e18315fed2b8df668d8fa8972d8bccfff371d3cccbe138d28aa3bd0188e0c792f54fdf84ead10194a784b6bf5ba5c28e9b019fedc1da8927479e12f101d50013029301101601071001030302000c03dc01060001aada849ec5019e869ff0f90184ded795e1788af2e89538e7fd84992c9498d6cd12eccffbb50698ebcde965c5beaf8358f1da81b73fca91a69f32f6acf8d301bf80c184d701b2acdcd78b01998593fbf3018cb1afcea701a6c9bcbfff0199f5d892b30180ce8fb79b73faab89cf34d7b5a5d32883d0f8870edc889cef0288a3efa361b4f6d0bd54e192a2f13bb9c9c7d92ee5e59a8d01baeff9a69101ae9c94f8c50194f4cc9dad0188a0e7efe11ca0b0e0fb0fccccb3af01c1d28dc89701b4fea99acb48fdf28be53caa8dde99019bd6e0bfb32740e212ba01db001401e9013aa2dbeb8901bee9fafccd29eed1ffd501aeb5f191990986bea8ed018dcdddbab101c7d7a88db97d99d3cefd01bfbda397df74ffced9a301af8999acab64cbc4edef018ea185d5c343e3b197877decfbea8f33afa7abd32be8cad18b01b0afe9e2cf1bb4c0e5d7019ffbdff79b01c9d1a0deef7f93cca0b301b99d96f3bb6edfc2b4ff01b18391fde166c5bdbfa501a0cf8892ad5691b3d3f17fe6f4bbc535a99ffd896fb2ead09124f59691d56798e5dab71cdb919bfb56e4dbef830ca787b0c74ecad6f9a9048d82baed46b0d283cf273f9e12a40302008901d9000604010301000504010606010303000003030600230101000100
      (by decide) ⟨309, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block60 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨191,1,false⟩],549,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block59 (.nil))
      25 488 0x816010803f801130284018994dba1e90183d8b6c6ad78dfed8fb573a3c8b3f957f690eacd52b9ec8f9147c1a2d8994284fdfcdd3fa6ebceff39eac6f3c32ef1fdbccb29b5d8e18f0e88a197e308cbfcbca701af99d8d5af01a9ddb3f9f35d91b1f9ab57d58d9def4cdcc3e6f747a09f8bbb2bf2e7c28f26b6c2e6d31bbdf9afdb1681d4d49f13a3c2a6c10de79dcb8502eed4948d01aef8d588d10193cb9dbfa5018e8ef8e3e9018396afacf17dda8ad1b57afbf8a3d775bfd3c89b6ac78a91a3658ae5b5e762acd388895cf0aeaccd5a929bfeef27378713e001cf000502860105029b011316010a01fc010606010501ec01060001abe4dce2f533e8d3d2e93ea4a2d1458ffe82c5238cf9828967ded2e1fd34b4a3b1e57985fd91d93d87f8c9d30181d9d2a9c74eafa2f9af019380fcd9a370fdf7d8e701b5cfd1b8db0182a5a288c30aa998f8b71c9c93878f60edece7832dc3bdb6eb72959796df50929296a30194e3ebf69761b9bcc5ff01a68b96a5f36a8d91dded01aedeebbde17bb4bc8dc903b8b2fdbd019e8390ed81268787dcf501afaabb9cdd37aeb28cd101b7fe90b4cb408287a4bf0cd7d7f4a751a9b1d49b15abad8c9559fd86ec891dff82a483274c9713940302008901d80006040103010005040106060103030000030306002d0101000100
      (by decide) ⟨274, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block61 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨191,1,false⟩],489,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block60 (.nil))
      21 935 0x30302000a01e6010193cfd3fef30186d7fae89f6ce8c8baf75ff0efa4a31f9ab1b2ff12a2d89cab0191fedc8f8301858782f8af31e5bb9d8524ede286b10afeafd9890197d28ce2b556fbcef1914a83f5dabd3094c3ad95239cea96c107dcbff9a90194b09d82d57ac0ead5ad6dc991bed92cf2d3cdb51ffafab6e1068bc889b90192dfa592e53fbdddb7bb32c684a0e718d6d1f3bf0bdef8dceb64d3f18bc757dc97f4f33dece5c7cb30f58cb0f7779efaf5cd6aa7a1def950b7efb1d143c0969afd0189ea84dfd37cf2abc8ff29d0e3edd52758b6159e01d00008029b010e220103eafe8e9501519c11fc0a00082201030303030305000b01f701049cc6de950149d611ac030300890303060001848688849b21919984e7019d9dcec5ff3aa8dfc6cb2ed1d1e9c76cd7ecca9347e998abab0185efb38bf754b4fbcc9d0192bb96ace96dccc28e810ad7d38ecd019ffbcf91c93d86e0929518988bf3ad569ea6d3f901968decbca13398fdbced0eaaa99e854cb0c3fed140d9b6a1cd7edfd1829959f0fce3b10197f797c3fd66bce084a303c7f184ef7fd4a6c6871cdfb7c6d31188a9e9cf4f8ec4ca9b2a9ff0abb368a68b8bff36ebd3cca574f1eeacf150839a8e89018e89b4eed55ccefdaefb019ad5988fc7699ae0cfed2733ea14df01e3001401e4017f99b582fd16e0faed910192edd7a1b92ab59d8bcd13d7b3aeb151dde1c8c527abd5cced65b283e7813195e6dc8b6f9c94f69f44ea88fac70182f0b794db6c92cdb7bf03da93a1d37fe6efd5fb17aeb5c08f3bcdb2bea779d3e0d8bb4fa1d4dce3018da882f6f776ca9999db0e91df83ef018a9ebbb89721e681a2ab019488ccc7b52bd092b1c9019e86b5f13fa4b4d08528c6caf2e966ccf98cfd3c9aed91a57aa19babb94684fea0c301848bacbad759d9a0beff0197dfced99363c3b1ce9d01a1c9dfe8b16dadc2ddbb2735b514b301d0001401e7014b99f6b4c301a3e2d2d8af049ed0e0875ce7ad83f31ed2e2d78f779bbefafb0180829aa2d330a099a6bf08af98e8b560f7f58ca169ded0b3f919fccfb7e5018492e2ab8134b0e1aeed3d97bcd6c50195e098fab12b84baf0990183cd979485018cb3f2bbdd3cd1f1bfc901a6e884b2e5578683b6d15fecdedea9108adde2950190c4bac48b40e2b9c7f749c994efcf01a291f193bb63fda6e6d7149ba5eac31d8281929b75caddb6874dd9dcf7fd01a6a2b99be906deb7a3c15fa793c7ad37b69389a3018ffeefad8f688deeef852735f514a40302008903030301da00090601030302001f0101000100
      (by decide) ⟨244, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block62 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨191,1,false⟩],423,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block61 (.nil))
      26 514 0xb06010e02b001082401dd87b0a50171c31491030300890d000602900125f41697008206000f01f401a2cdc69d016aa613cd03030089030306006fd8ac8f8742d8c5fa83779cf2cffb4a9d8cbaf70186a5ffd1e359a699bcdf018deac692d760eadffdd34aaaecf3911dab86de8d51efb3b48524efcd9f8160f8c0b5ed33f8daa0e968bd86f6e13bbda0e1dd018e93e7bba5619481a6a10794b4fc9968d8c7e795169dc1fe8177e1d4e8fd1de288bef57fa69ba9f168e6a89faf3be6c28aab70aaeee0a343ab88cb9f7fb3fbe28b52b495cd870186f8c2a2ff59f8dc8dfb43b8e983b916b982eeb54afdafc4ad1dfdc9afa907bdd6a4e76981e98fe352c1f685a12755cd168601dd001501f6010506010600030304000a01e40118d09a8cef70daf2a18b018afcd689c34d93e1dddf43eeb582eb0685c0d78720a7a4bfbf78b1fcd3db0ec3dc9de966ceb4b2850180f0989abd4387a3eed939e1f793e50191eccfa881169ae6d0b96ea5bee4d501909eacffdd52b5b8d3f96cd79cbcb12eeea890cd25c8fbb5d97dd3d3c9f50281eaf2ad5a8cc386c9018691ef90d748a8fae4f362cadecdab24e1eaa1c71bbcbdc6d373c795daef018de8f9c3a750808597c37c85b1a1d13e9cbcf5ed58bea0dea51ad5acb2c146dad8bccf08f1e490eb34f7909af92757b215bf0302008901d20006040103010007060103030200290101000100
      (by decide) ⟨211, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block63 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨191,1,false⟩],369,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block62 (.nil))
      23 77 0xa06010601001132011066010626010e0e0105060109120118b317b90400122a0122dcedfd01018dc115c9030300890303060003031cb1178e00820303031d0007060103030200250101000100
      (by decide) ⟨184, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_64Block64 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,2,false⟩,⟨191,1,false⟩],573,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 53 0x400080d01018cf754dd0082030303030b000a0e01121a010c1001080c0105000200060b010801010301004c0101000100
      (by decide) ⟨286, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block65 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨191,1,false⟩],331,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block63 (.cons rankEightThird11component_64Block64 (.nil)))
      21 58 0x1612011262011318010508010838010822010303060300082a0182030303000e2001060e01708f529100820600060601030302001d0101000100
      (by decide) ⟨165, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block66 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨191,1,false⟩],271,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block65 (.nil))
      21 62 0x190c01125601820303030008240106220103030603000518010601000510010614010c12010301000a120105080103030500000003030800250101000100
      (by decide) ⟨135, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block67 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨191,1,false⟩],225,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block66 (.nil))
      20 71 0x52b0182030300000500094401050e010301000b1c01162c01082601050002000c220107160107080108200106040106010005160103030603000f110103030200130101000100
      (by decide) ⟨112, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block68 (hcut02 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩],213,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩],183,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block53 (.cons rankEightThird11component_64Block35 (.cons hcut02 (.cons rankEightThird11component_64Block17 (.cons rankEightThird11component_64Block67 (.nil))))))
      19 80 0xa1a01071e010d6701091e010835010b0101084301030305000303050030f5bde30114e50689030300890303030303000303061e00070e0107120105040103030603000d0801030302001d0101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block69 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨173,1,false⟩],1229,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 70 0x838010c9d0aed04000a0e010bfb0ae50400071201071a010bb00ad404000b1c010818010515010af50ac600820600080c010500030304000c060103030303003c0101000100
      (by decide) ⟨614, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block70 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨173,1,false⟩],1105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block69 (.nil))
      31 99 0x6460110f30bc604000c100110c70bc104000c10010fea0bbc0400081201064c010f800ba804001014010ea30b9a0400061a01030300000303050700052201050003030d9c0b8508000a0e010cfd0afc008206000607010303030304003b0101000100
      (by decide) ⟨552, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block71 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨173,1,false⟩],999,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block70 (.nil))
      31 1410 0x10b7ce94c33dfaf780af019981c8d88701c6c4f1c3f3019180b9c6cf01bec3e2b2bb35aff1d32df8d8ddbf44daad93b5729dd5ffa101cda4a7d6f901fae7d0c2e501c5a398c5c101f2e6c1b1ad34d88ef0c5629bb7dcb101ad9feb919901dae393fd851cd4e1bc9d4a988aa88914d3d2aae54296fb96d1019d9dcceea901cae0f5da9501e1c2ca908b028f85f2fbf750f7c0bb8f7ebae9a6fb48f6b1a9d776b9da95c301d1c0abed9b01ff83d4d9870295e5a98efd2a93cde2a901859a9fba8101b2ddc8a5ed01c9bf9cdbe301f782c5c7cf028de499fdc5271f8f0fd801dd000b01fc010704010501000709a901030378ffcee7fd019dd0e7ca9101e6f3998eb9028bc4b1f0cd01a198abf7b101c5e9c4d9c5028f8bf69ded129b8d9c8101b5a4dabf8b01d9f5f3a19f01d6a381c726a7bbe3db01ddbdb7cebf02828ed0b0d329ef8090fb4ec098f38f0cacf089a730fe88ebbb7aa0baafe3019ef1d391f734c5cd98db5996e5faef01a2b997bf9701c78ab0a1ab48d1fbe0b56da394c2c901b6c5c686f101db96dee98570ead8efe90195bbf1d1fd01dedea396a50283afbbf8b90184f787b7c301a9c8a099d701f2ead1ddff0297bbeac093019983b5ff9d01bdd4cee1b13f9c9aa0bb271d980fbb01e2000f05cb01e2feaea2a9029fb8eff8ed73c0a5d6f501affae7adb901b9b1e28f8d01f5eca3e5d149f3d9c3d90186ae9b9a9d01a4cbbc85bf01e185fddc83358db3ba8b71c7f590cf7afeeff2a301b7b9b1c8e70bc0e7a6ef47fba8fdb327e5d7cbeb64a099a2af01dd959ccfb70299cfdea5fb02a386d987cf3ad3cd8f9301b3c8d0bc9b01f0839292df028ea0b2fe8125eda785c5019ee2aab2cd01db9cec899101e4d3e6eae502a18ea8c1a97595de9fb101b1d09ff5f501cfedc0e197028ca882b7db60afb895e3019ce9f9eca701bb879ad7c901f7c1dcae8d0295defd99af271cc30fb001e1001005c50113a3c491bf01bbd1eaabdb01e2bfb7b0d360fede9baf2d999f8ffb01d5c7c5aa9701fcb592af8f7af4b999eb3a948ccf9901e2c2b2e9b50289afffeead0187efa6d9895489e7cdd501fcb88de7f102a3a5daece901a1e581d7c50187f59dcacd06b4c4b5a92da291baa101d5d0b7d4bd01a1eaf8c98920aa9fb3e54797ecb8dd01efc692d2f901aee5e688a72da58cf3835492d9f7fb01fcc180929701c8dbc186e3479ae7f1bf6e88b4f6b70296b6db90d301d5d6aec6815495d5b0dd7b83a2b5d502a3b1c8cff101e2d19c859f6190c2effb20b096a5a9271bb00f9f01dd000c01ee010288fc9bbeed3884d7c4c101f3f6b1efe922feedf5bd01c9eaded1e102a7e3cbe7b501b4e4f582dd0292dde298b101aaa2809b9b02889aedb0ef01959c96cc9701f39583e1eb6b90c3ae8f01c989b0c3e3568ad9df8b01b483c6f4df029bddfae3f74ae6b6e9cb0286d89194f335e0cd9ac701dcccbdf6eb0bd4f9fcbf01c7c6d4a7e702a5bfc1bdbb01bd83dfc0a5029afcccd5f901a7fdf5f1a10285f6e386f57df2a2d39901dbeb8fe8ed68ecb9849501c6e5a699e95ea9c49cd301bca2b1b2a749a3dacdcf01a79cc7e3a33ee0e5e68d019cd9d2fbe1349df0fecb271ae90f8f01e2000e01ea0101aca888c8b701bdcbdbf8b301e09382d8ab01f1b6d688a717a2dff2d328c6b3a2cf4b8dda82c75cb1adb2c301fda6a2cda1028ec9f5fd9d4b85d7d511eed987d168a0f9f7bd79c4cda7b9019c8bf487b101adafc7b7ad6edcbfd1b50180809381b101a2c7b9e1a901b3eb8d91a5028a9dae8191029bc181b18d0dc2918bc51ee5e4bbc101bfdad9d69f01d0fead869b01f3c5d3e6930284e9a7968f2ad5b180bb3bf984b0b75ec0ab90af6fe3fec0ab0290d8f3db8902a1fcc78b8513fdd6e5bd25a1aa95b901c6969fb09701d7b9f2e09347e8d0f5b1271ac40f8a030200890303030003030000030303030501ed003a0101000100
      (by decide) ⟨499, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_64Block72 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨173,1,false⟩],879,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block71 (.nil))
      36 1163 0x3031fcaddaaa1799feecac536bee9968d019093fab6b164a780ede501bdfc928e897b9b8cd9d101d4f09df9f50bcfbed58765a4cff5ab22c3cac0f37c98dbe19750abe298cb01aa80f3b8ef679fee84b701c0f4ffa4db01d9e4a99fd33dae92caf701f0d8b58bbf54a29eb6e328b5a4ee9701828ab68ebb3fa9b0da830198fec1faa701c5e98acab929b2f3f5dd01dcdd96b6a540a6ffe1c914ba8698fd6e8f97b9a12bae9284e9018583a3a58d01b1edebf59f15b7d5a0c301c8e1f7e18b2cabe18caf5996a9dcc101b2ebbafce501dfd683ccf72728ce10e301da001203d5011cd2b49bd94d8c9ee8dd01adfff482e501deb9decfe901d3f8b485fd07cfdf888168c3b4a2890198fd9eef8d32e8f4b08f63a2defd9301c496b4979b01f4d09ee49f01ea8ef49ab31de69f9cb77ed9f4b6bf01af93df83c35f95f4d8fb018fcfdfa5ff01f0c3b4c087249adfc28b19d9b4f89f4a939fc5a301ab86f4dfab01dbc0dfacaf75acb4edb101a5e69fbab509f7b589bd3ab19fd6c12feff58cd560a9dfd9d901c19db4f3e101f1d79fc0e5018bc2f581e701bbfcdfceeb208df59df350c7dfeaf701e795f4f6f91aed9ff8fd01b1bbb584ff2726c010c601db000e01e80101f283e698a5018dc1d3b9d901c4cbb9b2c16089a6d3f569dadfe6f90598cd88ad3ca2b3819501d7eeabd8c901a5cda2a9a3418b8fcad77894f5c3bf13d2e2e4f31da49bf7f701b8f094cfab01eff9fac893018bb7e7e9c70ce09acb9f01a8ac93a2d301dfb5f99bbb7af3e6bcef0184c59fcff320838cf1a7578cf2ea8f01f2d8ebc1c301c0b7e2929d5bf5cfb3d10192ffb5acb92ebda2cded388edbe0f101d3dad4b8a50ad6aefb8d01a6a2a7d2c174819ea39b0fbf8bc4cf46c8f1bdb701e294ea94eb01aff3e0e5c54bb1ce86f91990c4d7d32725a110b801da000b029001070e010e12010601010606010303030305003af5c2f58d4fd397b3e1798ec0b189018dec94efdd01f5c0bba981028a9e8fe7d51fc5e6acfd34a3baebd101c8dc8ea6fb01ddb9e2e5cf0286f58be2f707bf8de9cb6f93b4a2ef0183f188e1c301adacb1deeb01c28a869dbf01d095d2d2d701e4f3a791ab028eaed08ed30ef8d295a776ccf8cecb018baacd8d9f01b4e5f68ac701c9c3cac99b49e8cbccc55ec6a08b99018881c988c1019cdf9dc7950284b3c480b904fdc6878d2eb8ef84b54396c3c38901d7cf96feb301ecacebbd8701d4c282af16b296c18301aaeae9fcad01bfc8bebb813fedbfbeab2720990feb01e4000c01e90101b2b3adca970181eaf4a79320da81e18b0285fb80ebc71390e2bcb301f8b1e1c6ef0197a0ef80e766d8b5dde301d9a8f5a38101a8e0bbfffd47cfc9b9f517879096f13a86aa959d09bdf0f29901be96b6d9d1018dcdfdb6cd11aacca79501f6cbcbb1d10195bad8ebc964f29fc8c50187f1b9c6f157a980a3ed028c81c68ba501dbb98ce8a138a093ffff07d7dadcfb01bcb0a0c4b3018be7e7a1af01aee7819fdb7e9ec7fcd71d8dd5b6cf0282aed4c18b5f95dbd8e92ecda2b5e501e3a5e89d9d01b2ddaefa990fc4b691f701f4e5b59cb351ccbcb491271fcf0fe40302008903030300030301e700430101000100
      (by decide) ⟨439, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block73 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨173,1,false⟩],759,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block72 (.nil))
      33 1167 0x30302001001ef0129b5f9d8c1089288f1e501a0f8f0c1ad7fd4ffdad101b4d094f6850193aca48fa950e4c2c1f12fc0d1db951eeed9a7e701d8f9b1de8b0196b1d090d3758ddfa9f701aa88f4c5ab0188e583decf469da2919724f9b1aabb09e098c6b301c3eaf0fcd70181a38faf9f5fff9ec8c30194fab3e3f773d6c2fd9b318ee1afe30feaf0c98701dac7c1b2d901b9a3d0cbfd76dbeefec555b7fe97e9018ab393b39d698fa2ccc126c7c0ff8905a3d098ad01d080a181ff01aedcb09ba36c94cecdeb4af0dde78f3a9ee5b3e118faf4cd8508a8fc99d72732db11e201d7000b0281010c06010601f5010501ef01000001dfc5e29ac501aadfeeccf9419487b1e10cae93e49501cf93ab9c99019aadb7cecd30e1d0b3b501e1ad89c3e901c6fa8fdd830192949c8fb728c8b4f49f01d993ee84d301b6c7d8ded70181e1e5918b1895fdf5f301c8e1b786a70195e2eae1ff60fcf794b301dce2bcd79b01a7fcc989cf0185b0b3e3d350cac0968701ccb085d8ef0197ca928ba37d9798a4bd48b1a4d6f101c496ea99d9018fb0f6cc8d6ce4e1a69137feedd8c501b3e4b39bad7efebfcde164cbc5e6fb2fe5d299af01abcb97dc9776e5a48ecb5cb2aaa7e527ccb6da990d99bcf3b3272ede11b001df001001ef01060001c197b7b98f0eaaeab5eb76dff5d6a301aafabba6bf01c8f884e48b168bb7e0e77ec0c3819f01b2db88d1bb01cce8abb9c919fbdeb6a50182b0e9d6dd01b6cbafa6f901d4c8f8e4c521dcabe1a1018a91b781d901beabfcd1f501e48a93babd319dc6b7990199d2d1d7d101cded97a7ed04e3ce91f938fe93e29501a1b39f82cd01d5cde4d2e908d3f4e7b73ceebab7d301a5a3c5d88b01d9be8ba8a710b4c292b344cf87e2cf01ad8493838701e19ed8d3a314a4e8e7f148bfaeb88d01b0f4b9d8c501e58effa8e118958fbdaf4cafd58dcb66bcf7f5d9272dde11a801df000c01ec010501010308b888dbe965d3b893ad30d686e3b5018df1b69af901819282f2cd01deadb2aa9101a9b080fa991797a092dd01bdbefffdff2ba69f96c301e5dcfe85cb53c49d9e8f46e4e9f5e301a48099ada76f82e7fdaf01cc9e97b4f348e4ce84ab01a5fffdbbef7182cc8bf701ce9dfbc3bb01c1bec89b8f2fa5e7b3d301e9dcc6a2db57c3e5bb9f0eb7b587c16bd2e4bf8536d5b38f8d0193f0e2c6d1018791af9ea501e4acded5e901afafada5f11d96ccbeb501c3beaca9d731a5cbc29b01ebdcaab1a359c3c9c9e710b79996896dd2c8cdcd24c69899ef272af4118101db000c01e601030342a2d5b3bf01d2aeed89db09dc98b7930199e8b08daf018d84e0bdfb28dbb694d754bea3c1cf01e4cabb97eb01b2b5e683994e8cbbd9f579efa986ed15c5feddc908e2af8e950198eec6e4b101c4d1b491a960a889e885019ea6c5a38d39fd9af9e965e088a6e101b6ddfdbd01e988d0adc90184dfa684a501b0c293b19d4c98e987f91a8493f3a701aa90abc9c301d5f398f6bb71c9eecd9764e69efde33cf4d4bf2c9fe281b701bcabf9d7d3018a97a4c38125edfa99dd51d0e7c6d501e1dcff9cf101afc8aa889f4b9effdefb198aaacaa927299610ea0302008903030300030301e4003d0101000100
      (by decide) ⟨379, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block74 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨173,1,false⟩],675,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block73 (.nil))
      28 1135 0x30302000d01f1010d01eb0106f7f5a6f74bed9582f31084b895ab54f9d7f1a7229dbdf2936792ddce8f2baa80e0c7709fa0bcc32ff0a297e174e5c1f3dd38fce586957df284e2914b95eae2fd01908b8abef954a2add1b1019997cdadad0181e0fbf9b50182ffaff1018aedbee7e90a8fc29ea5019d86c4c4d11ca8c7fb8d01a69387b38525b58ae9c101aad9a8ea9f29fbaca0db01b3e5ebd8d33387ef8f8f2bd58ffb45a0f4ebf709b897feaf4eadb7daab0dfeb9b5c952f3d991c5178afca3fd5c809bfff91bd19ddb9760c6bdb7932097bf92b1273eb312dc01cf000a01ed010507a6010606010503ca0106005eb9e79aaf01a1df8f8e8b5bffaafa83019fa4d2eddf578ab2b9ab019aafdaad8754cff698ff0197f59e8cdb53b2d888e90196d7fffcc550f89be8bd01949dc3dc994c83a3a7e5018fa8cb9bc149c8e787b9018cee8efb953da4b9e5dd0180c9e1d9b93ae9fdc5b17e8fa5b98d35f58584d9799aacf8b533bac8e4ad76dff0d889329daad49775c2d2c7f32fe2eeb3eb738896a7c72aedf5f3936e939de6ef28b3b9d2e76bd8e1c6c327969bc2d16abbc3b6ad24dbdfa2a5688187968123bec1928f66e3e985eb22a1a381f9273add12b401d3000d03cc01cabbe59ed1639590f8b562c8829cfd01c9a1c7e7e160e0d68ad501c7ba9bd5b901c6ed8cfa815fc6b8d3e52bf38ec0d70192ccd48bbb0191ffc5b0832ad8f189e7019098999ddb28f1c4f7bf28a4b69c87018efdfbe6eb018ae294e6e323bbc0c0c722eeb1e58f0189c7f7aff3218785d2e70187e0cb9dcb018793bcc2931fece89bf701ba99d7f9e952f383d3cd52a5f4f89501b8ffbac2f950bec8e5ed01b7988eb0d101b6caffd5994fa4abaefd1bd1819bef0182aac6e6d30181ddb88b9b1ab6e3e4ff01b4e3d3c2f14dbcff9cd519e9d589c72739f812ab01da000c01e501030302000501df0196d9f6dedd5fb7f0c3f101c29fc9ea99018afdc3cfad47ff8aa59110dd848aa573c4ddb0cd3ca2d795e10189a7c6f6ab5285c0dbbf01b4ed9a81e77dcb93e6fb3accdabcdf03aad4a1f36692adc89b2ef0a7adaf6ec2e7a5c737a0e18adb019a88bab18362e6b496971fe7faebfb01b9f1daad8f4badcdf7b7148bc7dccb6190b7bd9529eeb1a2a9018cd68ac8d155b484ade512b5cb83c901acbfaac4dd3dfb9e8f8506d997f49953de87d4e31cbc81b9f77fa3dae09f4881d4c5b3019586c4a5fd5de4be8b9101aae9adebdb2737fa129801d2000c01db010193adb1d1a7018ebfb4a3a30184e3b9c79b7ff5bc999767cfc9b38362e1cc84ff5985d1a8f75497d3faf351e0d5a3f14cf2d7f5ed4396dd99e53ea8dfebe12682ed85cd2194efd7c917b8f4fbc112caf7cdbd01a1c8e89ac5019cdaeaecc10192fef090b9018e90f2e2b575eafffca170fd82ce9d67a187f29562b38ac4915ffc8bed8f5b8e8ebf8b51b293e3834cc496b4ff349ea3ceeb2fb0a6a0e725d4abc4df20e6ae96db1eafafbfd919c1b291d50fe5b7b5cd0af7ba87c908c0bbb0c703d2be82c3019bbfabc127379c128f0302008903030301d600171601030302001f0101000100
      (by decide) ⟨337, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block75 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨173,1,false⟩],615,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block74 (.nil))
      22 504 0xe380120bb1483040012160121ae13eb008206000d029301121801071201030302000501ef010703d1010303060021d1b6cf8727b6d5e3833381948afb38e6b39ef755e0cf82e35bc5ee96df6790acbed76cf5cbd2d36fe89b9cd175cdbab0cd018197f8d8c50186fd97ecc101a3f7b3d0ad01a9dcd2e4a901b5a7918ca102e7c3a6dd53f0f7bea559d696d2a165a0d4fa996b85f48e950188808ff281018de5af85fd0199afedadf5019f958cc1f101a287dc8bef01a7ecfb9feb01b3b7b9c7e377ebe29f1df287c68b23d7a6da872fa1e581ff35878495fb37f9d3dff93ddef2f3f549a9b19bed4f8ed0afe952819ff9e757e6bf8de35ad98ed7e127478b13b101d7001001e8010601e601569ffad8f30182eff3e69f20bfad9cb74d8fa6a9e370cecb87ff019d9ec495ab3aedfdcbc367bdf6d8ef7de5f39fc501aab5ecacf14885a5e38974d59ef0b5019894c3ced1099483f7bd62b3f69295018f83ef9fc111a1abc8a93df1a4d5d501979196f0ad0890d799992bcffbf7b5589ff584e101b1bfe79fb922bfa7c8a538e7a48efb65b79d9ca70386d6d2bf2fd6cfdfeb5395f4be877fe5edcbb31db5a781cb4a85a08ef760ad9cd5cd018cfd95e2f92acccf9991579cc8a6bd6dc4c4ed93019a94bdfabf01b0bcbac1952745e9139b0302008901d60006040103010005040103030200230101000100
      (by decide) ⟨307, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block76 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨173,1,false⟩],543,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block75 (.nil))
      27 98 0x30318b615a706000634010c12011e52011ca414df04000652010b300192dddbdf0138c2109709000812010281909fe70136e91082030300890e000612010922010906010303060003032081149000820303030f00070601030302002d0101000100
      (by decide) ⟨271, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block77 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨173,1,false⟩],469,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block76 (.nil))
      22 86 0x2324010e36010b48010d2001d98bb9970159d512f1090008200103030200050601082201e291a6b70151ab129d030300890303061000050101101601030317bf15b600820303030b0007060103030200230101000100
      (by decide) ⟨234, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block78 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨173,1,false⟩],403,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block77 (.nil))
      24 107 0xe20011bd0b9ef01019c9e16d5030300890e00060180010b20010f06010620010c2601029bd9f9c7017dab15930a000a26015eb34dab04000e260101f3effa8f0175ae14cd0303008903030600030372c44cea00821a0008060100000000030303030609002a0101000100
      (by decide) ⟨201, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block79 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨173,1,false⟩],349,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block78 (.nil))
      25 61 0x51401050c010620010c1e01050801070e01030100081a010b0601060100060e01151c01070601060e01050801030305000000030308002b0101000100
      (by decide) ⟨174, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_64Block80 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨173,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block79 (.nil))
      23 50 0x1226010c54010600030303030607001b0c010e2e010c140102d0da02aadb00820800080e0106040103030200290101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block81 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨173,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block80 (.nil))
      25 61 0x53801111001121201071601050601062a010303050300070401060003030005000a0a01061101820303060400070c01241a0103030200170101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block82 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨167,2,true⟩],573,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 287 0x3b58f85a504c0dee4ab04dcd590f90301d3bf1f92150008120110fe9dad0101c6fd1ec80a00096801bbd0838101f5c088cf0487f894850301bdb21e9b0303008925a983930101bbc71e8e2200053d0197f98ccf5e928ce11fb0d9cb0301b7b21e880303008940a9bca3049795d7cd04f5aba9ef0301b18d1de30303008955b8aecb0101ade61dc6380008018a0101abf895f70101a6bb1da30b000642010feebc9104db9880df03b59ed8950301a1831d1300055d0102f3e6bcc503da9de8ab04feffa4f903019d9c1ceb0303008901dda38acf01019af51ce02400061b0102e39cc3a704d2dcefc901c69efac3030193f11cba1500061a0105eefb83e102dcd4d78f749c9d8503018cc21c8c0303008918000701010301005b0101000100
      (by decide) ⟨286, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block83 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨167,2,true⟩],409,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block82 (.nil))
      47 311 0x38995b8ad02c782a6c30391c6d1810303a28024fe1500061a0142beaf81019aa8bccf02e0c6808503038ae324ba03030089180005010103018fa1fcb10102e89123c50c0007350180fb86fd02a5daf3f303a8d9b4910302d48122ff1400061a0179d1b2ab01db89d2c501eec88c970302cba522e21400065101019eaca3950102b38a22970b00054001c69088f318b8ecfd02e4acd4ff0302abc921f31300050f01828fdfe10102a4af21e10a00065b018ee7e701c3ebcac903a685c6c303029db221be130006100138d7aa8701028e8f21940a000655010beefdaf038780edc10182aaf9eb0301fd9520db0303008904b290a5c90181dcb0872b9ee5ad0301f2882094030300890187bdf3b92d94d1930201eb8e1ffe03040089030315a9ec890101dfce1fc3030300890303030357005b0101000100
      (by decide) ⟨204, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block84 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨167,2,true⟩],281,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block83 (.nil))
      39 176 0x606010501b9018203033f872bd9008203030b00070c01050e01052801050501030300000000319febb50196c0acfb01aae0ba89030195b028e01a00067501080a0108010103000303030301dff4da8b02c4acd2e56c8ef0f703048ba4278603030089030303030bcb97b50103e0e6269c0303008960cf9faf0103cfec25f60303008947b696b902b7b1d8f767e5f2fd0303c1fb25c50303008948afae9b0103b4e125ad0303008963004b0101000100
      (by decide) ⟨140, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block85 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨167,2,true⟩],173,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block84 (.nil))
      29 52 0x30303030305000f58010b1601162a010e1401140e010506010614010303060300060701820100080a01030302002f0101000100
      (by decide) ⟨86, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block86 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨19,1,true⟩,⟨163,1,true⟩],1615,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      44 1898 0x30303c3c2abf7012ef818b603030089000012000504ea01c198a5971d90c9bcd310afabebcb09fedd838711d1bea0b30ba0efb7ef2685bd8ee71fd4eea6a31cbcc6f281168bf889bd09aadab8b502fa8bcff10acceced9d049c9e84d91f80ebdbd118d09cf38d0eb3a48bd50882d5a39122e7a2fa891cb6d491c52489b5aef11dd8e6c6ad10f7c8f5a50ac6fa8ce107aed2d8bf7e83effb1be2d1c6f315b282deaf1d84e3fbdb16d495939709f2f7c28f03c2a8d9cb2a81a5a921bf9de4e514de8093dd0eadb1ab990b9589f6f704e4bb8eb301cc93da91270186e429ec030200891b8bacdea10cbaf68ac516f29ce38d08a1e68fb10ebffcece527c7da99890aa6ecf1d123aeca9df51c86aef4870db5f8a0ab17ed9ef8f3099ce8a5970fbaff82cb6ac8aeef0ba1ef87b724a9ccb3db1dfcb39fd30fabfccbf719e3a3a4bf0b92ecd0e311b183ae9702e0ccdabb0d97f3b383269fd0dfa71ef7b5b5b910a6fee1dd1adea5baa50c8deee6c912ac85c3fd03dbcef0a10e92f5c8e9279ad2f58d1ff2b7cb9f11a280f7c31bd9a7d08b0d88f0fcaf05e0d5d2c11ee8b2fee517c097d4f7270185fc29e20392000601cf0119f3d8fb9310f4d09dbf26e0fbba971de1f2dcc318d183e09f0fd1fb82cb25bea69fa31cbf9dc1cf17ffd992e50f80d0b59124ecfbd1e91bedf2f49516dd83f7f10dddfb9a9d23caa6b6f51acb9dd9a11497d9c2890b98d0e4b52184fc818d1885f3a3b912f584a79509f5fbc9c11fe2a6e69916e39e88c512a3d9d9db09a4d0fc871f90fc98df1691f3bb8b118184bee70881fbe1931deea6fdeb14ef9ea09710afd9f1ad07b0d193d91d9cfcb0b1149df3d2dd0fdeafa3f306dfa6c69f029fe297b5270183b829d901c9000801cd01238d9bf89522d0a5c58921d6b8def12199c2abe51ee8f2aca91eabfbf99d1db28f93851cf598dff91cd6ddc6b31c99e793a71b9ffaad8f1ae383fa8318b2b3fac717f5bdc7bb16fbd0e1a316bedaae970fe9e0e2ef0faceaafe30eb2fdc9cb0df68796bf0bc5b797830b88c0e3f70a8ed3fddf09d1ddcad309b3a2b18d08f6abfe8107fcbf97e907bfc8e4dd058ef8e5a104d282b29503d895cbfd039b9f98f102fce3ffab02bfedcc9f01c680e68701898ab2fb6acf99b52dd8e6a90f9dcce3277ff429a901c5000803ad0111b6fdd68b017cb1298403030c000504ea01a7d69ddb20dbfbfca71bc4c7b9bf18f8ed988b0bfea9f18709b2cfcfd3049b9b8ceb01cfc0ebb7158ce696dd12c18bf5a90da9d7b2c10addfd918d27a9dee28924de84c0d51fc6cffded1cfaf5dcb9229dab80e11fd1d0dfad1aba9c9cc517eec1fb910af3fed48d08a8a4b2d90390efeff14595cebd1482baf9e311b6e0d8af0c9fac95c709d3d1f493269fb3c58f23d3d9a3db1ebca4e0f31bf0cabfbf05e7caf2e5039bf0d1b127cae186c924ff86e5950ef68798bb0caaacf7871fe7d2a2ad277a8e28e901c6000601ce011a97f999f712bac9fcb302ffebc1ab258db2cbe728a5bce09320c88dc2cf118daf87c709afffea8305c1a89ba127ceefa5dd189490ead510b6e1cd9113ceebe1bd0bf1bcc3f926a1d4b0f11ec4a593ad05fefcc5f5288cc3d0b118d1e595a910f4b5f7e5148cc08c910caf90eecd26dfa8dbc51f81f9be811b93a1ef9f13b5f2d1db03fb9496d32688dba18f29a0e5b5bb21c3b697f71288d7dcef0aaba8bfab06bcd0f0c928ca97fb85198fb9bffd11b28aa2b90dc3b2d3d705e683b69301f7abe7b12778b928d701c8000601cf01030313b6e0c1d909d2bf91dd20d0be91e516ec9ce1e910bdb7d1fd06d996a2811dd795a28913f2f3f28d0f80e39a8f059cc1ea931c9ac0ea9b12b69fba9f0c87baaab302a398fab719a197fabf0fbcf6cac30694e8cafb26f788faff13aec69b8709caa4eb8b039bbfdb9f23fde08ba310b59dabab06d0fbfbaf01deeba3b122c18bd3b50ef8c8f3bd0594a7c3c129ac8493d51fc7e2e3d90bffa083e1029afed3e527efafdbe71e8b8eabeb0ac2cbcbf35eaa9bf726b2dba3f91cceb9f3fd17dca99bff2774c828ab03020089030323ecc1f98b0eb098f1970e90b199af23acf2c9bb0db0fa91f722cdbbc28322add3ea9b0cf1aae2a717bfcbbaad0283a2b2b901e3badad116fffc8add018483d39916a0c583a51680ddabbd44b4a3c929bec8f4f114829fecfd13e2b8959528fef9c5a11383818ddd289fc2bde927ffdae68112c3b1de8d1d91d2b69307d5a9ae9f07b5c1d6b71cd28386c306d68aceff1bf2cbff8b1bd2e4a7a30696bb9faf10e4dbf7b526819da7c125e1b5cfd910a58cc7e51af3ad9feb05b78497f71085a4effd2773a228a20302008920bc93c2a72096b99aa31fcb84ca9b1fa5aaa2971de8e6da831dc38cb1ff1cf7d7e1f71cd1fdb9f30780b2b1f106dad889ed068fa3b9e505e9c991e104ad85c9cd0487aba1c903bbf6d1c103969ca9bd2a83e7e18529de8db9812992d8e8f928ecfec0f527b0baf8e1278ae0d0dd26bfac80d52699d1d8d110c886d0cf10a2aca8cb0fd6f7d8c30fb19db0bf0df4d9e8ab0dceffc0a70d83caf09f0cddf0c89b2289e1a89921e48780952198d2b08d20f2f888890ba1ad80870afbd2d88320a7c3b8812771ef28910302008904e600550101000100
      (by decide) ⟨807, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block87 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨19,1,true⟩,⟨163,1,true⟩],1491,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block86 (.nil))
      37 974 0x50e01e60cdc03000a078c010dac0cce04000606fe016bedb5990134b31991030300891babafb0d109e8c18ded38cebdc6a5278bcfa3c121a980f3cd0fe692d0e93ecc8f89a12d89a0e6bd2da4a3f9c51be1b5d6e14ac7b28f993984c3ecb533a1f5bcc121df8799dd50c583d2953f8295afb10daaf1deff4dd3dcba9b2acdfff4d3198b91d1ef13a8c3a1fb01e5d4ff9730cbd1b7cf1f88e394eb1fa3e6a7f30de0f8858f3cc6f4bdc72b84869ae325a1b7eaef13dec9c88b42c4c680c33181d7dddf4395cfb9db31d2e196f70ecd84d1af4ef5efaccb4993a0fcd737d0b2d9f314cad694ab0387e7f1c703a2eb84cf43cbd5dfeb20c5f99aa30f838af7bf09a0bcc7cb49c9a7a2e726c3cadd9f1580dcbabb359591e88923d2a3c5a54cc6ffdd40f5b1daf93b92e3ab8529cff588a106ca98c2d946f3839df5478e86b0fd35cb988e9912c5bbc8d10182cda5ed4d8bd7f3f93bc8e9d19518c38d8bcd07809ee8e92794d496b715d1e5f3d344b7e2ac8b32f4f489a72d92a5d9b31bcfb7b6cf4ab5b3ef8738f2c5cca3079ba1fbf147c48cd78d24beb091c512fbc1eee1338ff79caf21cd88f9cb41e1bea7994f019d9b2bc4039d000603a4011791b98ca50133e61984030300893285be9cfd09d2aec7e90ba9efa1c135b4bfd0ad10b0b1aec93abb81ddb53c92c2b78d13dfb2e1f91fc3f7d5e149cec884cd4ba688dea522f2f9899150accaebad27f9bb969929d0fbeff1019dec9add16a394b29340ade4e0ff4285a5bad719d295e5c3478be7c7df1ed8d7f2cb20b098cca34abae8fb8f03e1cdeaf72dec9e99e32fc3def3bb0790cf9ea734caa180c30c9791abaf0deed2858737f9a2b3f3319ca0e0bf08e9918bab0ac0d1e58334cba293ef0fc793f28b39d1e4a0f73ba9a4facf12f695a5bb1edada99a348e5aac88f4abceba1e72289dbccd34fc3adaeef27909dd9db28e7deb3b334cede9f15b9f6f5d53fc4c7a4c1419c87fe9918e8f8a98546a2ca8ba11defbab68d1fc6fb8fe549d1cbbed102f8b0aeb92d8380dda52edac1b6fd06a7b1e1e933e183c4850badf3eef10d85b4c8c9379084f7b54c95ad8eeb23e29db9d725b9de93af4fc4aec29b2ac0a0a0b7028d90cba303e4d1a4fb2defa1d3e742f4c9eb9d1ac1ba96891c98faefe146a3cb9ecd08eb93b28332f5e3e0ef47fb8bf8a54f019bb22bae0302008900001ab8a7d6cf0133bb18fe0303008926befcf78348c9f3a0ed4fb2be8fcf03019ab22ba303c700052c01060e01d80cbb008205000836010cbf0cb50082030303001fd6d1e9890131c318df140008120112def2e8bf0130b518ce03030089000f0007060103030303030500460101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_64Block88 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨19,1,true⟩,⟨163,1,true⟩],1363,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block87 (.nil))
      36 3001 0x303030311d20db208000603b0011edad294c701408a1abb0303008948bccdc88f37cfc1acf315f5a8f6bb05889cdb9f44bae1b99333cdd59df711f3bce7bf0186b0cca33cb7899b9b2bc9fcffff09efe4c9c742ecd9a1ab38b59d8c9f27c890f18305edf8bacb3eeaed92af11bfa6cba1529ab08528e282eccd17f4f6d1b10dbdbabca546baaf948924e096ddd113f38ac2b505b9e29ead3eb6d6f6911cdcbebfd90befb2a4bd01b7f68fb13ab4eae79518dad2b0dd07edc695c13798dab7c526abce9ca904d1b5e5f13dceaabdd53396eea8c922a9e28dad4fc9d6f539ccbeaed92b93968ad11aa689efb542b5f2abfd31c8e690e12791a9fbd516a49de0b93eb4869d812dc6fa81e51bb3bad73998a892bb17be8fdc8306d183c0e74683c89edb3596bc83bf13bca3cd8702cf97b1eb3dfff080e32d92e3e5c70bb8cbaf8f44b5c086f339fe83f1e72990f7d6cb07b6dfa09340b3d3f7f713888db0e9029b8195cd2aaae9d29519bdddb6f90f86a1a1ed488395f9d126a8fdc39915bbf1a7fd31faabd3ef218d9fb8d3499d87f59b38affbd9ff0b84b592f14481a9ead516d5e3a3c74f01c09e2deb039c000a03b30110970d9704000603b5011abf82e6cd013cfb1a8903030089448f89ace544bfbbd2b145a0a09dc945d0d2c39547c2cdff9147f380a4dd48d3e4eff549849795c102a0bddbe902d0f081b503b1d4cccd03e286f29905d482ae950684b4d3e106e5999ef90795cbc4c507ade4d7ab07de96fcf708befbc88f08efadeddb0ae1a9a9d70b91dbcfa30bf2c09abb0ca2f2c08711c8b2ceaf11f8e4f3fb12d9c9bf931389fbe4df14fbf7a0db15aca9c6a7168d8e91bf16bdc0b78b25fdcebcb726ae80e283278ee5ad9b27bf97d2e729b1938ee329e1c5b4af2ac2a9ffc72af2dca59330989cb3bb30c8ced98731a9b3a49f31d9e5c9eb33cbe185e733fc93abb334dcf7f6cb358daa9c9735a5c3aefd35d5f5d4c936b6da9fe136e78cc5ad38d98881a93989baa6f539ea9ef28d3a9ad197d93fc091a6813ff0c3cbcd40d1a896e54181dabcb142f3d5f8ad43a4889df94484ece99144b59f8edd44cdb8a1c344fdeac78f45decf92a7468f81b7f34880fcf3ef48b1af99bb499293e4d349c2c68a9f49dadf9d854a8b91c2d14aebf68de94b9ca8b3b54bb4c1c69b4be4f3ebe74bfd8cfecd4f01b6f32d93039f000c0da2010fc60d860400060da201030319d8e28ac5013afb19ed030300893d8196e59d4be4ebef891bfeeeaee12ae2c3b8cd27a7c595e9368b9a9fd506a59cdfad1588f1e99949a1c9cb810ad7f780ed289fa194c53782f69eb133c7f7fbcd42abcd85b912c5cfc59121a9a4cefd0284bba9f310e890b3df2eafbac7b73d938fd1a339d891aebf48bbe6b8ab18d5e8f88327b9be81ef0ea4ee8fd71d88c399c33acfedad9b49b3c2b78745f8c494a307aef1ca8f24f69bdde733d9f0e7d326e5d3db9f35c9a8e58b05e3aba4e314c780aecf118c828beb1fefd795d73db781a9af4c9ad6b39b338686c18341e9dbcaef1283de8ac720e7b394b31dacb4f1cf2c9089fbbb49d7b48f930b8de1c4ff39969ff3f547f9f4fde11893f7bdb926f7ccc7a523bccea4c132a0a3aead02baa5ee85119dfaf7f145b6d2d9d906ed808fc524b4aaa39d3397ffad892fdd818aa53ec0d694910edad8d3e91dbeadddd54bc6ec8ccb0cfd99c2b72ac4c3d68f39a898dffb35ed9abd9744d0efc78314eaf286db23cec790c704a9ddebbd138db2f5a930d4dd89813fb8b292ed2093c8ede32ef79df7cf0fd2b4d2c54f01b0f22ce303a1000809eb011a80818eef013ab319e6030300891591c8adf726c291d6bb49a3a4a7c30cfdc2b987169a85ecdb27cacf959f4aabe1e6a70e85fff7eb18ab80eaa329dbca92e74cbcdce3ef1096faf5b319b3bea9872ae487d1cb4dc59aa2d3119fb8b49719f7dd88b92ba8a6b0fd338deb8511e3d793c91b809ac79d2cb0e3efe101bbcba9e912ec94d2ad1d9195c4e52ec1deeda903ccc6a7b114fd8fcff51e99d383c92fca9cac8d04d583e6951685cd8ed923c486bdbd34f4cfe68109ffb7a0891bb080c8cd24ccc3fca135fd8da4e50b87f4deed1cb8be87b126ddbef9e9388e88a2ad0d98efdcb51ec9b984f927e5fcb8cd3996c5e1910ea1ad9b991fd1f6c3dd28aa9b97ff39dae4c0c30ee5cbfacb209695a38f29b2d8d6e33ae3a1ffa70fee89b9af219ed2e1f32bc3d3d4ab3cf49cfcef11ff84b6f723afcddfbb2ccc91938f3dfcdabbd31387c1f5db24b88b9e9f2d90aff2c13ec0f99b8513cbe0d58d24fca9fdd12e98edb1a53fc9b6d9e914d49e93f12684e7bcb52edd8c90d7408dd5b99b1598bcf3a326c9869be72fa1aaf08940d1f498cd49aa98ecef4f01af992cd7039e000603a30102b3b6fef10139d719df030300890cac9ae4e936b3b8d1a53cc2c5d09d18cab4e2d970bdf3852af7dbdfc13186e8deb90d8ed7f0f537f8b2e9bd1480a1fbf91a8faefaf14496cce7ad2cbcd5f7d908c4c58a950ed3d2898d38daeff5c94ddebeebe729e6adfea32ff5bafd9b0bfdaa8fd742a2e1fa831eaad18cbf24b9de8bb741cd9df32baba896bb07b397a8f70dc2a4a7ef37c9c294ab1fefcba4d749f6e991930286c7b68b2c8de5a2c734c4a9c5e310cc98d89f16dba5d79740e2c3c3d32988ccd3ff0590bbe6bb0b9fc8e5b335a6e6d1ef129192f0b73c98b0dcf342a7bddbeb1eafaceea706d5b5fed330dcd3eb8f36ebe0ea8712f3cffcc327f79ef2e103ff8e859d0a8e9b84953495b8f0d11cbbc280fd46c2dfedb94cd1ececb128d9dbfeed05c4889db52fcba689f135dab388e911e2a29ba54887da85d1248fc9988d2a9ed6978506a6c5a9c11baa949fdf45b1b28c9b4bc0bf8b9327c8ae9dcf0feeb7adfb39f5d59ab74084e299af1c8cd1abeb3190a0a2890d988fb4c513a79cb3bd3daeba9ff904b2dabc972eb9f8a8d343bdc79ef14f01ad862ccc039d000603a20108da95ebbd0138e919d20a000503b201e4dad53fcaf9cce120e6b7f0f911b4978385138aa8bdc103d887cfcd33c4fbd3e52492dae5f138c7b0839929958f95a50ab0cdb9bd49cfe2abc94ba5f3e6853bf3d2f8911d8f919ca90ddcf0aeb50683dff7bb45a2f4e9c726beb38ddf178c929feb18e2a3daa709b082ecb3399cf6f0cb29ead682d73e9fab9fff2eed8ab28b1088c8d6a356a7e8af02acb9a2eb41cbce94f722e78cb98f13b4ebcb9b11b3d6b1870281b5c39331eea9c7ab22bc88d9b724929a93f314dff9a5ff44ccedaa97359accbca349cfa1d9cb3a9d80ebd71bb8bf8fef0c869ea1fb0ddcafdcb74cfbc4cec32e9782f2db1ee4e284e7178bd1cded07d9b0dff937c6a4e491289483f69d29ea95b0d91ab7f4c2e54aa4e8c6fd3af2c7d98955e796b13ff4fc88bd2190baacd511de99bee113b4aaf99d04828a8ba933eefe8fc124bcdda1cd1ce3ccead30db1abfcdf3d9ea080f72debff93832fc290cdbf208fefdfcb01abae83e340cac2f5ef38f1b2bef529bf91d1810adacff59949f9e4e7a542a0d4b0ab32eeb3c2b72b95a38bbd4f01aabd2cb4038d000603b401050101030e960ce3008203030300049eea8d930137d819be030300892b93d88bfb388fc68eaf02bae1ea970fb6cfeccb55b5cfcf0dd1a3d28327c8ffd6eb34c4edd99f4af1f1a8f708a19f82ab2298fb87932f94e989c720b3ceeccb2dafbceeff47a798f3e704d6c6cd9b32fadde2f53ff6cbe5a90aa1e7c191179dd5c3c508bcbba6c915b8a9a8fd2fb085ade53cabf3b099038cb6d6f11088a4d9a52a8080de8d36fbeee0c1289ad4c3c53596c2c5f94f8e9ecae10cbdcca49542c8e990e94fc4d7939d19eff2ef8526ebe0f1b9188ac6d4bd2586b4d6f13efe90dbd94bf9fede8d12dac284e51fd6b0879939ce8c8c8146c9fa8eb537e8dff1b944e4cdf3ed0f8fe9cfd51c8bd7d2894aafeee7e307df9cc19721d6f8c5ff2ed2e6c8b31ff1ccabb72cedbaadeb46e596b2d30494c48c871ac1c7dbdf27bdb5de9341b591e2fb4eb0ffe5af3fcfe5c8b34ccbd3cae716f6efa6cf23f2dda98302cab495dd0fc6a2989129bdfe9cf936b9ec9fad27d8d282b134d4c084e54ecc9c89cd0bfbc9e3813a9fe0f8db479bcefb8f11c6ead6f71ec2d8d9ab4ce6efef850a969dc8b938bab4de934f01a7882c920302008903ad00450101000100
      (by decide) ⟨681, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block89 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨163,1,false⟩],1237,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block88 (.nil))
      30 1796 0x4fef3acf70150901bfb0303008937cd94e6bf2dd79eace319ebb1b9ab0ff5baffcf20b9978a8316c3a0d0a702d7b3dcef3af2e9ce9334a2c7fc8b2aacd1c2af16c0e4cef70ccaee959b1d8eca9fcf1398d3e5f341be939dbb37c89ce3df32cda1c6f128d7ab8d9514ebbe99dd0af5c7e0811bb9a3eab511c3adb0d93fe8ece8a135f2f6aec52fa2d4dcbd25acdea2e111c0f1afa907cafaf5cd188ed780810e98e0c6a53cbe9ffded32c8a9c49128cdbb87d51ed7c4cdf90aebd7dac175e1a0e511b9bdab9907c3c6f1bd35e986a9852bf38fefa925a2ee9da11bacf7e3c507c18af08d3fdcc0e1b10e8ef0c0e50498fa878932beb9bed128c8c384f523cdc7e88719d7d1aeab05ebe4baf33e879aac970cb9ca8bcb02c3d3d1ef30e99389b726f39ccfdb20a2fafdd316ad84c3f702c197d0bf3adccdc1e3098efda19741aab392bb2dbec69f8323c8cfe5a71ecdd4c8b914d7de8edd6bf19ba53987a78cc907b9d6ebfd3fd58cdda12be99fe9e921f3a9b08d1cf8ae939f1382b7d9c341a7f7918b37b280d7af32b785bac128c18f80e523c693e3f74f01f0b130b7039d000a03d9011aeaa8c4e3014edd1be9030300893d85a7b08708f9ca87a9199eff92e30301ec983099030325000703ac010503c80105039301014bb81bbf030300891e80c0bb9532aa8bfba116ccddfbb92af6a9bbc507e598fc811c8ee4bc8d31b6bca514db81fcb11fdf8efdd93488dabde518abacbdfd2cd4f7fe8909c3e7bec51dedb2fed1029084fee916b9d0bef520ceb69efb34f881df87199ad3df9f2dc49f9fab0ab38edfe71edcda9ff302ffaca08b17a8f7e09722ad84e1bf36d6d0a1cb1af9a2a1e32fa2ede1ef0c91dda2ab20bba8e2b704ddfae2cf1987c6a2db25eaa1e6c73a93eda6d31eb6bfa6eb32e08ae6f70fcefaa7b323f8c5e7bf089b97e7d71cc4e3a7e327c8f0a98b3bf2bbe99720958de9af34bed9a9bb11adc8e9f725d794aa8309f9e6aa9b1ea3b1eaa728b897caad3ce1e38ab92184b58ad135ae80cadd129cf08b9926c6bbcba50ae98dcbbd1f92d98bc92a96e68cf13ec0b1ccfd22e383cd95378ccf8da113fbbecddd28a58a8de90cc7dc8e8120f1a7ce8d2b868dae933fafd8ee9f23d2aaeeb737fbf6aec314eae5eeff2994b1af8b0db783afa321e0ceefaf2bf5b4cfb5409f808fc124c1d28fd938eb9dcfe5438083afeb12f989eff71d8defcffd4f01e2aa2fd00399000c07850114b50e8004000a0e0114a50dfa0400081601050101050b0113ca0de904000506e101030300030309909dd4cb0146cf1b87030300893ad3c4f3f343e1d183c70fae8bcdef18bc97ddc34682d4abe708c182e6bb1add9b85e323eba795b7169195c6cf1f9fa1d6a331bbb9f5cb3ac9c6859f21c0a4fec32aceb18e973ceac9adbf45f8d5bd9303effdeffd0cfe89ffd11f9aa29ef928a8aeaecd0f9f8da7f118ad99b7c52ac9b1d6ed33d7bde6c125fdac97d92f8bb8a7ad41a7d0c6d503e5ff81a931acbbcfcd3abac7dfa1068782a9c90f958eb99d23c8ab92912cd6b7a1e53ef2cfc18d01b0fdfbe12ef7baca853885c6d9d903d281a4810ce08db3d545d5d9b9ed089487f4c11ab0a093e923beaca3bd0ab58b9ce113c397acb525dfafcbdd2eedbbdbb133b4c1e39b3cc2cdf2ef088f88bd97119d94cceb3ee3d19b8f01a1ffd5e313be97f58b1ccca484df0ef292b5f718809ec5cb2a9cb6e4f333aac2f4c71aa1a1edeb23afadfdbf35cbc69ce73ed9d2acbb43a0d8b4a505df86eef917fb9f8ea12189ab9df508808a9799118e96a6ed23aaaec6952cb8bad5e930ffc0ddd33a8dcceda705da87b7cf0ee893c7a313af99cf8d1cbda5dee12184abe6cb4f01d3ef2eee03a4000a03a8011bf0d2d8ed0144c61aff0303008938b59dfd8509bd9bc1d139bed8fae90ac6d6bfb53bd1cef6b10cd9ccbafd3cdb89f4950de387b8e1428ab0e9891392aeadd54393ebe6ed149be9abb945a6e1e2b516aedfa78146b09ce09917b89aa4e523b8c9d38b3bb9a8afd724c284d0ef3cc2e3adbb26d4faccb73ed5d9a98327deb5ca9b3fdf94a6e72d8ddcbf8f458ebb9bdb2e9797bcf34697f699bf30aa8db8bb01b28afd8731b3c8b69f02bbc5faeb40b882979711bfffdbe341c1bd94fb12c9bad9c743d4b390c314dcb0d58f44ddee8ea715e5ebd2f30394b3eb9b1b9592c7e7049deee8ff1c9ecdc5cb06b0e4e4c71eb1c3c19307ba9fe2ab1fbafebef72bbbaded9d43bc8cc9e92cc4e8eb8144c5c7c7cd2ed7dee6c946d8bdc3952fe199e4ad6997a8f93590c0d9a10698be9ded3699fbd78507a1f99bd138acf1d2cd09b4ef979939b6acd0b10abeaa94fd16bed9c3a32ebfb89fef17c894c1872fc8f39dd319db8abccf31dbe9999b1ae4c5bab332e5a496ff3ee5d3c5a50fedd189f13fef8ec38910f78c87d51cf7bbb5fb34f89a92c740f8c9c0ed4f01cdd22ee10302008903a200061201030312920dbb008203090005050103030200350101000100
      (by decide) ⟨618, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block90 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨163,1,false⟩],1125,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block89 (.nil))
      28 1414 0xea4f8f18b015fa21da20303008905cbf3e08f2fdcf8aba13893c6878b03029de732d9030325000a03a901149de19783015ca91cfb0303008919efdfb8eb2bd2f4badf11c6a3bdc723a9b8bfbb73abc6ff12d6c0c8f3369ceaccdb0aad84cdcf0ccdbee4a71eb0d3e69b04a482e983168797eaf731a485f3bb05b49ff4af28fac9f8973adddefa8b05fcaeba8517dfc3bbf93ba5edbfe10fb687c0d52ad2f5c9993cb68acb8d22a9b9cdf5348ccecfe936ad88e6c10abda2e7b52e83cceb9d0293e6ec911db0d4f4d52f93e9f6c9158798f9b126eaadfba51be8c7bdb92dcbdcbfad13bf8bc29525a2a0c48902ec93cbcd14cfa8cdc13895d2d1a90ca5ecd29d0ec6a6e8f520a9bbeae9069ceaedd117ffffefc5339cedf88907ad87f8fd2af3b1fce53cd6c6fed907f596bed319d8abc0c73d9ed5c4af11aeefc5a32ccbddcde75bf7cedb24a2a1d2c33685b6d4b738a5f0eb8f0cb68aec832ffcb4efeb048ccef0df1fa9bcf9a3318cd1fb97178080fdff28e395fff331d4e0c0ed05e4fac1e129aba4c5c93b8eb9c7bd18d8accf812abbc1d0f510aef0d3dd229285d5d12b83d096cb3ce6e598bf22da949ba734bda99d9b3daef3de9511bf8ddf891ab0d8a0834f0294fc3295039d000d03b701e50f8603000803b7010e97a39fd10159c21cde030300892bb7fac5c904a5e9ed85339dd3cffd0c8bc2f7b9049b809ae51bd6f58ca10c80d9a59923bcce96d532fd96d99d0beb8680d93ae2efe3d113d0df8b8d0be09caeb9239c919ff513c5f5b8ed2b81eaaaa936dfe4e3870fcdd48ac33ec5bdedbb17b3ad94f70fc2eab8a326fedfa9df17a8c3c2d72ee4b8b4933ea580f6db1792f09e9707bcd4b78f1ef8c9a8cb178886cbf72ec3fbbdb31eeddfd6ab36a9d4c7e70ee1b3d483269da8c5bf16c78cdeb72e8381cff32692bef39f3dceb3e4db2df897fdd306e687a58f16a6cfe7d72de2c4d9931e8ca8f28b35c89de3c72dd7db86f306c5caaeaf35bdb491a70eaba3b8e31a899df1c131c592e2fd21eef6fbf539aaebedb131baa990dd0aa898b89939a0829b91128df1c2cd21ceba8595398aaef6d129b4938fc902a282b78538ffc5a4b111edb4cbed029798e4e519d38dd6a125b1888eff3cecfd80bb2d96e199b30684d0c0ef3ce293ae9b15d082d5d705f9e6eecf1db5dbe08b2993d698e90281c5c0a530f9afa39d09e79ecad915c59983b72d818df4f338df88add14f028cc731e3039f000c03f401188a0ef304000710010503e60117c80ee404000803e801198fd1f3f30154fd1cb00303008934e1ae99d733d8b6bcd926d199f1f30301fef83193030325000803a90114d48491bf0153ee1c9e0303008910e98bdcc71efca1a3cb3ba2ccb1d308c8c3d9d70ebb919deb1ccea6e4ef38f4d1f2f7069ac99afb09df9ca0b317f2b1e7b73498dcf5bf01bed49dc307b1a1e1d715c4b7a8db31eae2b6e33ffdf7fde726d0f3d1e934e48998ed109d9687f51eb0abcef924a2f9938d32b68eda910def9bc9991c82b1909d1fc78495d52dda99dcd90993a6cbe117a6bc92e51d9989d6f92bac9f9dfd06e5ac8d8514f8c1d48911b3a59dad1fc6bae4b13bece5f2b90992dd9abd0f85aaded11d98c0a5d539beebb3dd06e4e2dbe10aa9b5e19918bccba89d34e2f6b6a50288eddea907fbbba2bd168ed0e9c132b4fbf7c940c891becd279b8d92cf35aea2d9d310e7afc8db1efac58fdf24ed92d3f33380a89af70eb9b589ff1ccccad18320919dd6bb2ea4b39dbf09ddc08cc717f0d5d3cb1de3a397df2bf6b8dee307afc5cdeb15c2db94ef3d82f587f10aa8ecaff526cf97bdfd34e2ad85813ad4fac99507faf1f19924a19cffa132b4b2c6a51987ae9aa7279ac3e1ab02d3d0d0b310e6e697b738a7808ab905ccf7b2bd2d8d91a5bf4f01fbcb30f4030200890003a400051601030100050b0116a80eb9008203030303030003030e00350101000100
      (by decide) ⟨562, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block91 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨163,1,false⟩],1041,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block90 (.nil))
      26 2232 0x30315e39eeab90152c51eaa0c000603ae010ed8c2fbf10c9cca868d07a4d89ac504e8dfa4e130d6c1e5ed2e9ac8f08929a2d784c126e6de8edd049fc19de501e3c8a881358595cab932c99cd4d5269dc087e123e1c791fd1ee9d5a6b51caddcb0d11b8fdff5df18d3e6fffb13dbf594b3119ffc9ecf04f49fd1db02b8a6dbf735d9f3feaf339dfb88cb10d6de97d30e9ae5a1ef09a2f3b6a706e6fac0c332d4dd81cf3098e48beb2ba0f2a0a328e4f9aabf33fe99e9bb31c2a0f3d72ccaaf888f2a8eb692ab1de2d9c5b71ba6e0cfd316aeeee48b13f2f5eea729c5988baf27899f95cb2291adaa831fd5b4b49f13a9d7e7ab10eddef1c70bf5ed85ff09b9f4909b089bf7d5a905dffedfc5688cf3fd36c5d38c992a99f6bfa527ddfdc9c122e68bddf920aa92e89535fcb5859d33c0bc8fb92ec8caa3f12c8cd1ae8d1fe0f4e1991da4fbebb518ad89ffed15f1918a8914d394cf9712979bd9b30d9fa9edeb0ae3b0f88736d193b99334959ac3af2f9da8d7e72ce1afe2832bc3b3a7912987bab1ad248fc8c5e521d3cfd08120b5d3958f1df9da9fab1cdbdde4b94f02cd8834c50390000c06d801030306f3b1efef0152e31e8a0c000603aa012ae08eb2f71d8795a1bb01d5a2fec32d90f3c48721e8dfc3db148fe6b29f31f2bde6a72499c4d4eb0ffa81e5a302a188d3e72083e087ef12aae6f6b30782d2f68732bea3bbcb178cb198d309b3b8879702c6fbbeb92e82cc83fd12d0d9e18504f7e0cfc932e496a69d258b9d94e109d9aaf1e93594fbb7ad20f5b8c7e5139cbfb6a930ff96eab123a69dd8f517fe89d8c90aa590c78d2887e7fb951aaeeee9d924bde983bd16e4eff28134c7c7a68926eece94cd1bc6ba94a10dedc182e52bd098b6ed1df79fa5b109d7dcb5e93593acfbad19e1bad8b50c88c1c6f960adc6cd2c9bfe8c9110ea8be999039192d7dd35b99fe5ff27e0a6d4c30caeb4b1cb37ea84f78f2cc1f0f6e31ee8f7e5a703b785c2af2ef2d687f31ad39398ab0cfa9a86ef2adcf1baf71d83f8a9bb11dbe4a98f0482eb97d321e5c2cbdb148cc9ba9f0da08cf1c138dbddb7851da9eb948d0fd0f282d104a8de82a52fe4aec7e914b2bca4f106d9c393b53981d0a1d72ba8d7909b0ff6e4eda3029debdbe734c5f8ea8926ecffd8cd2080c38fef4f02bfcf348c0390000b03aa01f1c7f4bd0153a81d0800070ada0102a7cabbd50cbfdfe9e120f08ac5f92b889ff48523f1b6bac12e89cbe8cd08aaa2a4e512c2b7d2f12cf5ba9899378dcfc6a511aea682bd1bc6bbb0c914afd1f7851ec7e7a59132f89281a90380d38fb5088cdde6bb12a4f394c726d59df0df30edb39eeb29d6c9e5a733eedf93b30e8fb5cfcb18a7cafdd732dacdc2ff02e38ed18b1793b9ada321abcedbaf1a94e5a1eb24acfacff738dda5ac8f08e5e6ba9b13d784bc871def99ea93329fc4c6ab02a885d4b735a0f0baf305a9b1c8ff19d9dca59723f1f1d3a304959ff8cb0eadb5a6d722dde082ef2cf5f5b0fb25df8bf7b72ff7a1a5c30a97f7e1db14b08d8fe719bc97e6ed23d4ad94f93884d7f191088d98ff9d76afc5d90b8ec4f3e51fbeefcffd29d784fe8909fab3a3b11492c8d1bd28c2f3add532db88dbe12bc49fa29d35dcb4d0a90ffd8b8cc11a95a0bacd1fa1ab91d329b9c0bfdf03da96fbf70df2acaa8306dbc2f0bf10f3d89ecb25a482fae32fbc98a8ef34c8a2fff504d0e48e8119818eea992399a498a528a5aeefab32bdc49db737c9cef4bd4f02b99633d503020392000a16010b86f2e9a701539c1ddf0a000807ae010606fd01030304ca80eaf301809ed0949f55f298cef701d1c6e7f8a301f8c2c896ff52c1c1a8ab289589e38301a3e9d98caf01e1d480e1853bd2f9f2b111a6c2ad89018cfb91d6b501b3f6f1f5910df5eb86bd02859f89d9955f9e82eac158bcd49da901d491a3c6d501a9e4ec81ad03e3e592d92adfc5b1b501a6b494dae17c87dd95b901f7dcacbee513f0fdfbbb018fc5cda4e7659995dfbf01e0ede588eb0287e9c5a7c761e8beb8f337bc86f3cb01b390d69cf701f0fafdf1cd4af9f782f920cdbfbdd1019ca28ee6fd01da8cb6bbd3348bafccff71f5d7a1d5271bcd0fbb01dd000a01eb013ac2d3ec890184e19bc5cd02999eaaf8d5409ddba599019097aab7ed01dab5f291b14bd3ea97b90195f2b1f0fd01bb81d5dddf0285a09db7a376be95bdab01c0dcdd96ef0290d6aca9c337d5dcd68701cc92ec898f0296b1b3e2d30198e0c2948b01e2ff89edcf549d81f3d7019ebbc9cd9b01eeb598dfef15b4c98cb301a9f1d8bfbb01f490a098ff02999fc485e1409ef4b2a501d4dc83e5ad029efacbbef14bd583a4c50195f3cafe890791c3849151b08addd576bfaecab701c0ddf6a3fb31fbeeaa837c9ab683c701a1a9d9f0a901ebc8a1c9ed0290d7c5b6cf271ba00fb60302008903030303030015a5c781df0153f31db601f5000603c4010d91a0eee712b9d1cfeb1d8ab391f322b2e3f2f7019ff1e98b06c8a2ca8f1199848c9716c1b4ed9b2599f9ccd32ac2aaadd735938befdf3abbbcd0e319a8cac6f71ed0fba7fb29a1dcea832eca8dcb87319ea5fbc936c6d6dccd05bad2afd50ae38390d925acf6f5ed2ad5a7d6f135a68998f93aceb9f9fd0dca98eab512f2c9cbb91dc3ab8dc122ebdbeec501d8e9e4d907819ac5dd11d1fc87e516faace8e901fee4b78d07a795989111f7f6da9917a0a7bb9d31ea9ba0b13792cc81b50686c7d4bd0baef8b5c11a87bd94f91fafedf5fd2a80cfb8852fa98099890e968e8f9d13bebef0a11e8fa0b2a923b7d193ad268be9c3ef2bb49aa4f33684fbe6fb3badacc7ff1a9ababe931fc2eb9f972a93cce19f2fbbfdc2a302b7dcb2db07e08d93df12b0eed5e717d99fb6eb32a3939bff37cbc3fd8306bfbfd08b0be7f0b18f0ebc88e1d113e4b9c2d51eb59b84dd23ddcbe5e102cad9dbf507f38abcf912c3ebff8117ec9ce0851ac0b590c71fe8e5f1cb2ab9c7b3d32fe1f894d732b690c59937dec1a69d3ab2d9d6df4f02a88a32fb0302039300082d01018ed5c5e10161d21dac0303008933c998e8ed19e180c1a308cb8095e10302a4f732ea03030089000003032b002f0101000100
      (by decide) ⟨520, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block92 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨163,1,false⟩],949,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block91 (.nil))
      30 2243 0x3030303000501e50101f98f92fbcb01d1eddec9d70183aaf5e5ef5c89c1b3fb0199f9faaeb772d8c5fcc32495dd98db01ff8be7dae76aafae87ed438df9d5f901f6e2cfe69101cfc19bb49d0b9a95bad901e6909ffce50197cdb798fd70ac82e7894f87a394b127e5eee2bd01dbbac4f2d501b49990c0e101f289c9bb9d01cae89589a97ca5aca5c15583f7f3cd01c2befd94d3019b9dc8e2df4cdadffef725b9abcd8363a9e4c7bf3c88b095cb01efdd86a5e301c8bbd1f3ef33df98a0f50cbde3ef8101c092b9ff990198f185cda50494cbfaab01df8ad6bcb74aae9ce9bd2722d410b001dc000a08ea010fd3a6fedd0150901f9e0a000603ac010a89c793f5049fd0a9812dcafec39927e187d8a50acfb5c1e104e5bed6ed2e90ecf18528a6f686910bdb929db905f19bb2c52f9cc9ccdd29b2d2e1e90ca180cba506b789e0b12fe2b7fac929f8c18fd50cc3f7e29b06da80f7a73085af91bf2a9bb8a6cb0d89e69087079fefa59330cb9dbfab2ae1a6d4b70e95c2ebdf08abcc80eb31d6fa9b832bed83b08f0edbb199cb08f1baaed7329ce8c8ef2cb2f1ddfb11b8d8fee70bcee293f334fa90ae8b2f9099c39711fec7acd30c94d0c1df40e2ebf72fd687f183138aa488ab0da0ad9db701ccbfc7cf30e1e4ccdb13d092b6970de69bcba30292adf5bb31a7d2fac713f389cd8d0e8992e29902b5a58cb131caca91bd14b8f7faf90ecf81908502fb93ba9d3290b8bfa915c4d4d6d10fdaddebdd0486f095f5339c959b81168ac384bd10a0cc99c904ccdec3e133e283c8ed16adba9bb310c3c3b0bf04efd5dad73484fadfe316f3a8c99f1189b1deab05b5c488c334cae98dcf17969fe09511aca8f5a105d8bb9fb934ede0a4c517b996f78b11cfa08c972999f2cedd4f02e19d368e0390000c03ad0111ee91a5c70150bc1f920a000603ad012de4bae18f0afcedc3f32ffe91efbb0d96c4d29f34b1c08c9311c9f2eef701a2f7e7bf13e3c9fda30ca3abaf9b1ee3fdc4ff0ebd82bdc720fdd4d3ab12f0b0da9f25b182f083158a87e8cb27cad9feaf30eb8389a10e83b5ec853384da97cd109d8cfab1028fe981a514d0bb978904a9c08fd116ea92a5b50fa9f3d7ad21eac5ed9111c3cae5d924849cfbbd15f6f982b128b7cb98951890d090dd2ad1a2a6c101cff4a6c51490c6bca903e9cbb4f116aa9dcad5089cf9d1c91addcbe7ad0ab6d0dff51cf7a2f5d915b784a7d127f7d6bdb517d0dbb5fd2a91adcbe11c8489d2d52ec4dbe8b91e9de0e18130deb2f6e504d6bcced717978ee4bb06f093dd8319b0e5f2e70ba3c1f9db1de4948fbf0dbd9988871ffdeb9deb18bdcccfe32afe9ee5c71ad7a3de8f2d97f5f3f31f8ad1fae731cba490cb21a4a9899333e4fb9ef707dd84f6e91a9dd78ccd09f6dc85951cb7ae9af90eaa8aa1ed20eadcb7d110c3e1b0992384b3c5fd2ca4dcd0ef09bd8fb3d32ebeb3df9b0bd6e6c1ff14f78fccf127b7e1e2d530d88aedc74f02e38f35f903020393000a310109d2b0d0b30150c71efa0a00061b0132aac8e597358fa4c39935d6d0bcb30302e2a235d015000605c5010608da0101fafbcf86e901e6b6d5bead01bdace2adb501a8e7e8e4f9428f88facd2dca8fb29104c09ca19901fa82a7b5dd6adca8a2ff5697aedac32d8dbbc9cb18c8c2818f01bbf6e6f3e301a7b1edaba77ea7fa9aaf69e380d1f354a4dfb8ab3fdfe5efef16d5f2def70290f996bb01a5bf9e898f0190faa4c0d367f0b1afdb53abb7e79f01ce8cbdb1c101b9c7c3e9850190bdd0d88d7bf8d78fd1159ff7a5a55afddce901e1d88fa8f101cd9395e0b53ded96cdd729a89d859b1ea9f4a301f5e0b588e766bab5f68951f5bcadcd01ccd6c1f7ef2720da109101d6000a01e801019de8a2f5e701b589ebbbe301e3ccfcc7db01faeec58dd763c5e9f9c37ae7b2bfbf01a9aac3cbb701c0cc8c91b301cc9cf0b4b101e3beb8faad06b18494a51dd2ccdaa10191fab7b88d01a99bfffe8901d7df918a8101ef80d9cffd1db5c5bfc534d78e85c1639a9f91b97abbe7d7b501eee3d2b5a10286859afb9d28f7e695954099aedb914bea92fe8f638bdbc48b0191ceecd08301a8f0b595ff11c7da81eb28e9a2c7e757acb3d3df6ecdfc99db7a9ee0bcd90191c0a982d501c083ba8ecd01d7a582d4c901e2f5e6f7c701fa97afbdc30285e893e0c12720b9108b01de000c01e501169c8ef8db4c89bbc7a701b7e494e4bf01edd1c1b38b01ec90d8a087139abcd2d37ef595efeb01b4e2c2beb748a7b4d7dd7e94e1a6a901e9efbac3c110f99ef68d0fb8b5e38945a5e2b1d501b180bbceed01e6ede89db901acbe8095e101e2abace4ad3fa2bde5c5758feab49173cf81a18d01a9bcadefd906b3bef0f13ca0ebbfbd01dec9a5f4e305d38aa7af71ade3c4c701a79b90939301a5daa7808f01dbc7d3cedb38bee4cff36eac919ebf01f183b7e537deb086b101a3b989a3c901d9a6b5f2956ceba88bbb01a2d8d4da87369dc6f3ad271fd90fff03020089030303030300030315a3e8cfcd01528f1ec10303008900000eaac185e523da84dfb116f1d48ac92ca197e49527fffa949105e885e5dd30c78d98f50eaf98eac123e3b4a8e901cbbffab52caac7adcd0a92d2ff9905f1b5af951ba0f988e10eb8c8b3f923e88c8dc512dc91f6ab288bd5cff71ba3a4fb8f30d2e8d4db2cb1cb84d70a99d6d6a334f8de89bb12e0e9db8728958599af05fd90eafb30dc989e930ec4a3efdf0aa3869fdb1fd2c9f9a712ea99a4bf2899dcfe8b1bbfb3d7b730eef7b1832486c6dc9b01eed2ade73594ece5e312fcf8b7af0694c7e2c71bc48bbc9330f8a6fabb0ee0b2cc8701f881f79f17a7c5d0eb1386a880e728b5ebdab31bcdbb85cb30fcfedf971ff184c7fd35a0c8a1c928b897cce106a0a39ead01ff85cea917aec9a7f50ac698d38d1ff5dcacd935a9f7eb81139283bccd06a9d2e7e51bd996c1b117b7f8f1ad2ce7bccaf91fff8bf69135aecfcfdd24a2d5b8c3028ae18a8f2ce9e8bda70ad1f48ef306b0d6beef1be09a98bb0ef7e9c3d324a7ad9d9f139bb3868528caf6dfd11be2c68ae9319289e4b520868fcd9b35b5d3a6e724a9d98fcd4f02d4e134ec0302008900000303058e00350101000100
      (by decide) ⟨474, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block93 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨163,1,false⟩],861,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block92 (.nil))
      25 2406 0x303039f8f80af0147c6219a0c000706e801c5b382b710bd8de3fb05a09c9e83178bcff6c712bda0c39b24a8d49bdf198be2d5e72af796aeab0ba0d4bbe31d8c8894a711ef96ceaf23dacaa6f31f8c9af3c70283f5d58b25dadd869308d2b7e7d711c891d3f923b3c5acbd1896d3e6c52a8287bf8925b3d88bdd08abb2eda12c829a9ea90ef9f4ffed1e978c84a5018ee6e5e924e5ce96f107dda8f8b5038ef9c58914faad9dcd09ddbbd7d51bc8efb09908c1a7edfd1aacdbc6c10f8fea80c920fb9dd98d1caceea5e12e98a1fea522fbb0b8ad05f38b99f11590a29ea926fbd5f6ed1bdee4b0f52dca9889b928fbe8d68d0bf3c3b7d156d1f1d912c285ca9d1bb7dfb6bf2da3938f832286a1c98b04fdfcaacf2fccf7a3129b80cfe706fe8f89ef18e9c2e2b32886d9e6eb0afeb4c8af2ed59bf9b711ccf6dafb0cfec7a7cf1ee9fb809313cd89ba9b25b8bd92df2eae96ff8111a5f1e0c50689809acd17f4b3f39113a684bfe52591b898a919f4c6d2b12bdffaaaf505e1fba09717cdaef8db0cb0bdb2e31e9bf18ba72791caf7c90a89a5d98d12feffc5af4f02d8ca39c2038e000f06ea01d4c490b10148cd218c09000603bb012685f2f2a903dbf79ae51dc1b8dfdd2ab499c2990cb8c4bac519aba59d8103f48aa7f910e6eb8ab508bac484fd15ada4e7b92f92e6acb10ce8ead4ed1e89f287992afcd2e9d515c5b7f4cd22b898d78928f1c988a706c7cdb0e320ad8ef5db2d9fefd8970fa49ad0c31c96fbb2ff06dfe0bdf713d2c1a0b30ba69a9afb1898fafdb702e1e088af0fd4c0eaeb20f5c89d972de8a8ffd318b18e8acb25a3eeed872ec8f5b4a30c9ef9dcdf2684bba1d703dabfca9314fbc6fcbf21eea7defb0cb78ce9f319a9edccaf10fdc6c6f71df0a7a9b308b98cb4ab15abed96e726ccf4c99304a2f8f1cf1e88bab6c72afb9b99830297ef90a10f8acff2dd28f091b7d506c695e09117e79d92bd24d9fdf4f90fa2e2fff11c95c3e2ad13e99cdcf520dbfdbfb10ba4e2caa91897c3ace529b8cadf91078ecf87cd20f490ccc52de6f1af810583c5a69f11f6a688db2bdbe7cdd309b1ebf68f1ad2f3a8bb27c5d48af7128eb995ef1f8199f8ab25bacaa9c90390ced2851cf69096fd29e8f0f9b90185c4f0d70df8a5d39314b1d684b14f02dae039a90391000e03bb011d9b119e008206000608c30106c3ba9ee9014aef20d30a000603af012de0d1a1a11286a8adfd0b92c18db51ff982e09126f7f5f1dd0b9dccfeb904a9e5ddf11990a7b0cd19a6bf92d52e8d80e5b1279999c4e90bbef0d1c512bde3e39127a4a5b5ed20b0be95a504d695a28127a9ebaeaf0bcfc2bb8b04dbdb9ac319c29ced9f20c18ffeeb04e6e78bc72eb3eab0ff12d9c1bddb12efd99fe327d69af2bf20e2b3d1f705888aded30c86fdf09f20edbfc2fb19f9d8a2b32ee099f58f1abc9fc8cb2fa2e19ba728aef9fadf0cd4d187bb13d3c4998728ba85ebe321c69ecb9b05ebf5d7f706828db9ff1ae8cf8cdb13f4e7ec9328dba9beef2fda9cd0bb13fff3dd970d8c8cbccf21f2ce8fab1485b9d5d928ebfba8b521f89487ed069deb94c90d9cdea69522839ff8f11b8fb8d8a92ff5faab85308c928d8d14b1e999e90dbe81f9a122a4c3cbfd29a3b6ddc90dc98deaa506d5a6c9dd1bbbe89cb90dced3e2e722b595b5c31bc1ae94fb30a7efe7d706e5f8b3a31bccba85ff14d8d2e5b729bf94b8931bd1fffec130b8c1d19d29c4dab0d50deab1bdb130be87c9df14e3ded6bb06f6ca9ce94f02ddd838c70391000c03af0103030bc9b886f5014be720b8030300890000089bdb96cd2187ac82f921cbdc8fd109a4bbaffd2398ecb5d90af1cbd6850bb5fbe2dd24a1cccf8928809da7f10fd8fcc89d109dacd4f52988fdc1a111eabcfafd2ad68de7a92b9abdf48112f39d94ad1fa985cac30781e4eaef07c694f7c720b1e5e3f30993a59dcf21fef689fb22c3a696d30a9c85b6ff0dfad68fe726e6a6fc9327aad788eb0f83b6a99728f7e7aef310d0c6cf9f1194f6dbf72a80c7c8a31cb0e8e6af0489c886db04cdf893b31db9c8ffdf069b88b9bb1f86d9a5e71fcb89b2bf07a3e8d2eb0b82b9abd323ee8a97ff24b2baa4d70c8b99c58325ffcacadf0dd8a9eb8b0e9cd9f7e32788aae48f02aba1cea51b96f2bad11bdba2c7a903b481e7d51da8b2edb10581928ddd05c5c29ab51eb19386e1228fe3dfc909e8c2fff50aacf38ccd2398c3f8f90bfa83b2d524e5d49f8125aa84abd90d82e3cc8519b8cc829b0191aba2c701d5dbaf9f1ac1ac9bcb03a2ebd5a71c8ebcc1d31cd2ecceab04abcbeed710e1b4a4ed29cd8591992a91b59df111ea94be9d1e9ffcf4b305f8dc94df12aec4caf54f02df8f38980302008900000000030300001ecc9cbddd01bde9c19bf114a0a1ea9901b3bdc6c8ad01f3caa0fa91019ee5d1a1a501e99ea6a6cd0194b9d6cde16a87aee1ab15a2df88bf5fdbb48de70af6e4b4fb4b83bee6df01eaa0e3c4f340d7c4939b01dff4e8f1af0cfbdef1c701ac9983cfdb02cfe49e8301a1ed88fc9701e1f9e3adfb018d9593d58f01d7cde8dab70182e99981cb58b6f1959503d2a1bca94e8af6c1d101eda89b9fe539b3819ac901d8d0a5f8dd2f8786c78501cea4aba59901a3f283b8e34f8db3dff70199c688e59f44e1b98cb31aaf919ffd01b9ccb5fe91018f9a8e91db2726e410ec058c000a01e701030301b39dc68c913ad58cb0f540d98fdbbd01bfa5cce1a152e599db9501d1b1d6e0f901d7b5da8bc15eeda0b0a5019e93bef39725cb8597fb2bcf88c2c301aa9bc5c8a73ddb92c29b01bca7cfc7ff01c2abd2f2c749e39997ab73ffb0c1a301f2cbedc78701bafa90cf018087b796b313c78490a7019293c1968b019897c4c0d31fcf8ae5b75ef5a9a8a901ddc1e6ae8d01e3c5e9d8d56afdaffdb901f5d1f3d8ad7d89b9fd9101838dbda7d90ac583ccbd49eba28faf01c8b7df959301cebbe2bfdb55f3a8e4bf019599c7a7b11cd18dcc955bf7ac8f872725f110df01dd000a01e50101bc86aeaa8f32cbd6fbab18b4e093e30187d8c0daff01c2ceb3d38b3993dca4a71efce5bcdf018ea0c683fb49c39aacc901b8e6faf3e5019ed0848c9d1595acddb9508b9fd5c501bfaf809ce101a59889b5991bddb286b55d9baaa7bd01ccbf8aeed901b2a894879128edbcd8ad63e3afd0b901d3879097d501b8f099b08d2fb5c281a901e3b6ce9ff759fbf6f1933fe58089cb01af88e0d0e701e9fed3c8f360c3fc9a8f46ad85b2c701b5d0e5f9e370f3baa2b101e0979ae9cd01c680a482853cc5ccd3a101f0c6d8f1ef678c81c38b22aed5ebd92725b410d803020089030303030301e4002e0101000100
      (by decide) ⟨430, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block94 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨163,1,false⟩],763,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block93 (.nil))
      29 1343 0xe03af013c82238600820a9c8eeac90ff3cf92851ba2cfe0fd20fa9088b913a3adc3e518faedeba124a9eeba992a81aee1d525b1eaf69d7d8793d90cac87e2d11283c88a8d04ace5c5b90a84a5ecf515b3a6bbed1b8ae6e3a908f0b4f2870ec7f599c319f6f5e8bb1fceb68ff711f7d3cba317cf93f2df22fe94c1d728d5d4e993248690fddb29ddd1a5970b80adea8f10d7ee91cb03818bccf708d8cbf4b31487ccc3ab19df8ceae706998181830bf0c1a8bf179fc1f7b71cf7829ef30fa09fda9f14f7e081db20a6e0d0d325fea0f88f21aedd8cd727869db49308a8f9f98b0e80baa0c729d7dbf306819883af11b098d2a71787d8f9e304eda788c10ac4e7affd15f3e7fef51bcba8a6b10df4c5e1dd13cc8689991efb86d89124d2c6ffcd208383949525dac3bbd106fda080c90cd4e0a885298aa1edb104d5be8aed1084bed9e515dbff81a103c1cd8fff09998db7bb14c88e86b31a9fceadef0cc8ebe99b12a0ac90d71dcfacdfcf23a6ed878b118cbb95e916e3fbbda52292fc8c9d27eabcb3d915d08ac2b71ba7cae9f3098d98f8d14f02c3ba3cdc0395000b03ff010c06010903f3011be211f500820303030900052e014597ed95016ec322a40303008908c7a893910c9182e3bf0485d6a1950302cbca3bb0030324001003af010ff6a7d2bf016ddc22940303008909f5b4a2c778f8b7cb1babbdc0d312af81d5d711ec939deb08efd7b2ef23a29cbbf71aa5e0d0fb21d9d194b318dd95a9b706e49dd3bf2a939ec7c329d0b08fd720d3f4a4db0edafccee305dec0e3e717b6819de90eb9c5b2ed28ec8abbf51fefced0f91face0998d16b0a4ae9104b7acd89927e6adcc9d02eee1b0d5269de2a4d914a4eacee10ba8aee3e50ae5c0abf901e984c0fd1c9bc9ca85139f8ddf89068bdeb5ad29badfa9b117c1e7d3b90ec5abe8bd0e82bdb0d1058681c5d51fb8c6cedd16bc8ae3e11deffba79914f3bfbc9d02fac7e6a526a9c8daa925e6daa2bd1cea9eb7c10af1a6e1c901f4eaf6cd13ccabb0cf0acfefc5d32582b4cedb1c85f8e3df1bc38aabf312c6cec0f74dd6eaff23fcd7df832bb0c8a2bb22b48cb7bf10bb94e1c707bed8f6cb06fbeabedf2aaaebb2e318b1f3dceb0fb5b7f1ef218cf8abf11890bcc0f50697c4eafd29c6c5df812983d7a79520879bbc990e8ea3e6a10591e7fba516e9a8b5a70dececcaab289fb1d3b31fa2f5e8b704cef9c3b927fdfab7bd0da9fe92bf4f02c9963b94039d000b03b6010506010600030303030d839482f901469921c7030300890000119db1ecb123da99eacd1adb9bb9852d9883b7a12dd6eed2ad129b88a2c9099c89f1811bd8f1ef9d0ad8cbc2a51d95b3c0c11496b58ef926d39d8d95279288a8a10bd6a1f8bd02d7a3c6f515948bc59107b698ad9f19f380abbb10f481f9f323b0e9f88f23efd5939b08b3eee3b72dadbedfef11f1d8b08b71b2839313ae9a81af0aaf9bcfe71cec83ce831daaeee98f01ef88b9ab26e8d8b5e30bacf285ff21e0b3dcfb06a4cdad972b9e9da9cf0fe2b6f9eb10a1a294f722de8a939319df8be1cb2c9bf3dfe71b9bcdb2ef2dd8b5b18b24d9b6ffc3099dd0cfdf09dcbbeaeb1c99a3e987139aa5b7bf25d78db5db17f99a9de92ab6829c8521b783eabd05fb9dbad906ba88d5e518f6f0d4810ff7f2a2b922b4daa0d511b4b3f3dd23f19bf1f91af29dc0b12daf85becd2dedf0d9d912b28aa9f509b38bf8ad1beff3f6c90e9280ded720cee8dcf317cfeaabab2a8cd2a9c72acbbdc4d30f8fd794ef0690d8e3a718cdc0e1c30aefcdc9d11dacb5c7ed14adb796a526ea9f94c1198cabfccf2bc993faeb1deba0e2f94f02d2ca3a8f0302008900000000030303b000310101000100
      (by decide) ⟨381, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block95 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨163,1,false⟩],701,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block94 (.nil))
      23 1751 0x835012aa524f600821ee0ccc4fb01a1c4b1f519dabafda703029e8c3ffc03031d000803b5010703af0109060103030600030330d724a8008226b9a995e710f181a7eb0cfbb5faf31ece92bbf7019ad3f48b12edb0b58f0ef7e5889720cac1c99b0593b28ed316e68ecfd712f0c3a2df24c39fe3e3078fe19bf718e2bddcfb14ecf2b08326bfcef187088df8e2c919e0d5a3cd15eb89f6d522e288d90a8aa7efed1bdd84b0f117e7b983f9029f9195fd0e83868ab51fd5e2cbb91be0979ec10697efb0c50fffb597d921d291d8dd1ddcc6abe508949ebde919eda0da8d04a4f8ec912fadbf9912828a809d1be9cfe7b106a1a7f9b502abdcccbd13feb98dc11fe2ae81f90a9a8693fd06a4bae78517f797a88921dedd8f9d0c96b5a1a108a0e9f4a919f3c6b5ad22dcf4d5ef0d94cce7f3099f81bafb1af1ddfbff24d9a3e3930f90fbf5970b9bb0c89f1cee8d89a301b6fdcedb1389da8fdf0f948ee2e720e6eba3eb03b3acdbff1586899d831190bdf08b22e39ab18f04b1c4a2d11684a0e3d5128ed5b6dd23e1b1f7e106adf3aff51880cff0f9148b84c48125dde1858507ac8af6c718fee7b7cb15899c8ad326dbf8cbd708aaa2bd9919fcfefe9d22e6ad9edf4f02aba43ef5039b001003a601328e2495008224bbff81d9119d97a4d512a3cfdccd26c8eff1c915b6f984b5029891a7b1039ec9dfa917c3e9f4a51ef0f4fbed0bd28d9ee90cd8c5d6e120fde5ebdd0febeefec924918f93c52597c7cbbd11f8dfeeb91c8baff8f708ecc89bf309f380d3eb1e98a0e8e70d86a9fbd321abca90cf22b282c8c70f939aebc316c0a5f38b03a1be968704a7f6cdff18cd96e2fb07bb9ff5e71be0c08ae31ce6f8c2db09c890e5d70baa91e7b31fcfb1fcaf20d5eab4a70db782d7a323e993dc8f10caabff8b11d0e4b78325f684cbff05df87e1c71a84a7f6c31b8ae0aebb07ebf8d1b71e9e89d6a30affa1f99f0c85dab19720aafac69302f9c2ded1179ee2f3cd18a59babc50586b3cec11bb8c4d3ad0899dcf6a909a095aea11dc5b5c39d24f2c0cae511d3d8ede112da91a5d926ffb1bad515edbacdc102ced2f0bd03d58ba8b517faabbdb1228cfbc7ef0eee93eaeb0ff4cca2e32499ecb7df1387f5cacb27ad95dfc76fc6a5bf1594e6babb1fa7b6c4f90c88cee7f50d8f879fed21b4a7b4e90482efcda718a88fe2a322badfece14f02afa63ed40396001003b70118f612ea04000506db010903a50134ed23f0008221a5c9fec50bf3ecd59109a6c0faa91c8af2c8f501bebde9f114a2efb8bd11d5c3ddd524b9f5aca1129cc3b0c92580f4ff9522b3c9a4ad0d81ebfaf91acbc693f50599e8eac102ccbd8fd915b0eedea50ad88089cb1dbcb1d8971aef85fdaf05bda8d3fb138782ecf725ebb4bbc3239e88e0db0decabb7a723e588b3cf0eb3ab8a9b0be5ffafb31ecab0fdff03fdfc9efb16e2adedc714958292df26f9b3e1ab05d2fb97d718b7ace6a315ea818bbb38a3e2870e81fdfb8320e6afc9cf1e9983eee708e7a6c5b31ee083c1db09aea698a706e0fabdbf19c5ac8c8b278f86a58711dda8fbd30f8ffda0eb21f4aeefb7179bc09add01e9e2f1a927b2c68ec11280e8e58d1fcac2fe890a98e5d4d507cbb9f9ed1aafebc8b90892b9cce11af6eb9bad18a9bfc0c502f7e2979110c1bcb08d23a5edfed920d8c2a3f10ba6e4fabd4df6a5e313b2a7f4af10e4fc99c723c9ade89308fcf9898f1be1aad7db1993fefcf303e2a1d3bf219fc1f6e50bede4cdb109a0b8f2c91c84eac19511abfbecbb2490adbb8719b7bee6ad4f02b4f23e940395000a03a6010603a001369523de008205c08c89df0582cfe3830487d795cb03ca9aeeef0196edada359b186c7289dcaf48f27e08ecdb32183c2afab20c68688cf1fcb8dbb971f8dd194bb1cdaa3d2ef1c9ce7ac931ba1eededb1ae4b2b7ff1ac5d4a4d11a8897fdf5198d9fb0bd18cfe389e1169cb5c89515def9a1b914e480d48114a6c4ada50dc9f88f9d0d8cbbe8c10c91c39b890bd486f4ad09a0d9b2e108e39d8c8507e8a4becd07aae897f11c91d29fb51bd495f8d91ad99daba11a9be184c517e8b3c2f917aaf79c9d16affecee515f2c2a8890f95f68a810ed8b9e3a50dddc195ed0da084ef910aecd7adc50aaf9b86e909b4a2b9b108f6e692d508d887ffa7089acbd8cb079fd38b9306e296e4b704aee9a2eb03f1acfc8f02f6b4aed702b8f887fb249bbea4f323de81fe9722e389b0df22a5cd8a831ff29fc8b71fb4e3a1db1eb9ead4a31dfcaeadc71dddd09a991da093f3bd1ca59ba6851be7deffa919b4b1bddd18f6f5978117fbfcc9c917bec0a2ed179fe28fbf16e2a5e8e315e7ad9bab15a9f0f4cf158b92e1a114cdd6bac514aef8a7974f02b8a63df403020089039a00082a01030319e312ce00820303030b00091a0112140103030200110101000100
      (by decide) ⟨350, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_64Block96 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨163,1,false⟩],643,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block95 (.nil))
      22 1274 0x506010b1a011d06eb01e4c8c6ff0a91bca0a310eba3d2eb149897ac8f01c9ffdfc304f6f3b8e70bd0daebaf0efdcec4d31ac3c89bcb1df0bbf4ef019bc99cb704c8bcf5db15a8ffb48f18d5f38db31fafdabffb22dcce999f12dbdb80b11688ced9d51ce2b68c9d208fa9e5c10dc19298f510ee85f29917c7eda4e11af4e0fe85038c80c9fd06b8f4a3a10d92dbd5e910bfcfaf8d21a091edc1019eabbbe507f892eead0ba586c7d1079ba5e8950ac899c1b911a280f48114cef4cda50280dd80d905add0d9fd0c87b88cc50fb4abe5e91afaa5bce11ea799968501d2a6bdcd04ff9a96f115dfdcd5a5198cd0aec91fe6b7e1912393abbab51392b8a1c716bfabfaeb1d9993adb320c68786d70df7efba8b11a4e393af17fecac5f71babbe9f9b03c2ddeb9306efd1c4b70dc9b8f6ff10f6acd0a321d6ef8ed701d588dcfb08aef08fc30bdbe3e8e71f89cadaf922b6beb49d05e1cbdbe5098ebfb58919ef81f3bd1d9bf5cce14782f4a903f3f6cdcd17a1ddbfdf1aced1998321a8b8cbcb01a6d299ef14d4b98c811881ace5a50880b9ccb74f01f9ce42a0038f001103a7010703c30117c996b58b21bc8ccaff11a197e5e71b948dfbdb04d19ac79f0ec490dd9322a9fd88fb089c928def02e283fcc70cd4fa92bb20bae6bea306acfbc39713eae99fdb1ddddfb5cf0dc2ead0b717b5e0e6ab0aaeeba8e514a1e1bed90486ecd9c10df9e2efb51bb7d0cbf901a9e5d0ed158fd1fcd51f82c892c919c8ba81a123bbb0979513a0bbb1fd1d93b1c7f106d0be93b510c3b4a9a928bfc4910a9bb5da8513faf6a1991dedecb78d0dd2f7d1f517c5ede7e90182fab3ad0af5f0c9a11edbdcf58904cdf1f9fd2394c4f9d50986d9fec91cecc6aab102dedbafa5109cc98be91a8fbfa1dd09f4cabcc513e7c0d2b906e0cb94f310d3c1aae738ccc5cf0aabc2dbc317e9b0b88721dca6cdfb11c1b1e8e31bb4a7fed715fa99edaf1fed9083a30fd29b9e8b19c591b3ff03829dffc30cf59495b720db80c19f06cd95c6931dc78199cd03b9969ec1179f82caa92191f8e09d0acf85abe114c1fbc1d504a786dcbd0e99fcf2b1019387b4eb0b85fdcadf1eebe9f6c704ddfefbbb1bd7eacef501c9ffd3e918c3eba7a34f02839b41d4038f000703c2010d160114f013dd008203030309000b03ac01030303030605000603a50182068ab78ae919a7a8d5a51ae5a0909d0986a680d91f9f86c1850dc08cb1c10efe83ecb9229af5b6f507d0cdf9bd1aedbfc3f91cabb6fef10accbcefad20e59dafd90f86a3a09510c49adb8d23e18ca5c91af1cf9de70992d58ea30ad0ccc99b1dedbe93d70f8ab2fa8322a7a4c4bf23e59bffb71286a1eff31cb7e68cbb0ad8ebfcf70c96e3b7ef1fb3d582ab10d0c9e8d723edbbb3932fc7948b13ccb8dec71fc493e9e30de599da9f0fa391959722c082dfd313dcf7c5ff01fdfdb6bb03bbf4f1b316d8e6bbef218aaad8b70fabb0c8f310e9a883eb248699cea715a38eb4d303c494a58f05828be087189efdaac30fafc0a2e122ccb1ed9d248aa9a89512abaf98d103c8a3fefd16e595c9b918a38d84b106c492f4ed10f5d791b52492c8dbf154d4bce913f1c687a5058ebaedd118abacb88d19e9a3f385088aa9e3c12496d8b5df12b7dea69b13f5d5e1930296dbd1cf18afbc91fb06d0c282b7088eb9bdaf1babab87eb12bbee80895cf3f0c5029aebabbd15b7dcf5f90cc89fee971fe591b8d316f5d4b0f14f0290b540e6030200890393000a060103030200230101000100
      (by decide) ⟨321, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block97 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨163,1,false⟩],579,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block96 (.nil))
      23 522 0x98ef7bf06c0cf94b107e5a8e6fb033bfd10d51300082b010303030306050015028e0110bcc0b90137f310a4090008120105bdc386a90136a1108f03030089030306002b8a88f30b8783fa9f0399f0acf70df5ea9ea308f7bcf4ff0580f38eab0be6a3998307efd9b2af0d9dd6ab8509a78cc4b101b9f8f7890c95f2e8b50797c5bf9103a0fbd8bd0a86abe395068fe1fcc109dde7bfa905e79dd8d50ccccde3ad08d683fcd903d7d6d3b50eb3d0c4e106c6bcf7b902cff390e507fdf089bb0487a6a2e70aecd6adbf06f68cc6eb01f7df9dc70cd3d98ef304e6c5c1cb6ffbdaf7069df8d3cd02a7aeecf9098cdef7d105969590fd0ac49289d306cdc8a2ff0bfbc59bd52701c5f744e601d900240287010c85bbbadb0101ccfe44bb03030d000e01d80105ce9fc8d906eec894dd09af99ace50acfc1f8e901e7cf94fd0387f7e18105c8c8f98906e8f1c58d07b985eb8f08d9aeb7930b99ffcf9b0cbaa89b9f03d2b5b7b304f2de83b707b3af9bbf08d3d7e7c30b8ed2affb0caefafbff0eefcc94870186b7808b07a881fc9f08c8aac8a30b88fbe0ab0ca9a4acaf0cf9b8d2b10e99e19eb501d0f4d6bd02f19da2c10992e89ed50ab390ead90cf3e282e10e948acee50ee49ef4e77b89e0eb03bbdaf8f304dc83c4f705ac97eaf906ccc0b6fd079cd4dcff2701dbb043e7030200890001cd0010140182030303040007060103030200250101000100
      (by decide) ⟨289, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block98 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨163,1,false⟩],501,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block97 (.nil))
      25 139 0xba8b3b6d75a9fbed908bfb5bbf3035f9513ba1300072c01076401030100092e0109f7dad4d705ae8df29901e4d9fbb30356aa12e4030300890303061b000501011014014bb5499d040010140158aa48e904000c1a010a180177f547e40082060009270107060103030303060006fdfbfdc9010190df46f403030089150008060103030200290101000100
      (by decide) ⟨250, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block99 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨163,1,false⟩],445,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block98 (.nil))
      22 91 0x2b8dab9c709d6fdbce9039cff94a30301858315e51500162a0106e5c5c8ef09c9cfb7c10a90eb80eb037cc7159c030300890303061b000b0601082601060100161e010d100103030303000708010a060103030200250101000100
      (by decide) ⟨222, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block100 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨163,1,false⟩],381,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block99 (.nil))
      25 115 0x30302d98a02a0d500820a00081201131c011074010f2a010896c4ca8f01f1c187a150c0ad8b0301a5e917ad1400072701060601063c01072e01060002ac889f89010194f416cc0d0008130101ea91b9d901018fc716a5030300890303061200050801030100050501030302002b0101000100
      (by decide) ⟨190, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block101 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨163,1,false⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block100 (.nil))
      22 53 0x230c01121201091801091601070801060601000000000303030306007c92f1910101dee419e8030300890303061b00280101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block102 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨163,1,false⟩],223,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block101 (.nil))
      25 85 0x400074001111001121201071e01050601063a0107a306b100820303030303000c00061801060100070a01081e01060c01030325f01fee00820303060b00070c01101c0116180103030200150101000100
      (by decide) ⟨111, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block103 (hcut02 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩],213,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩],165,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons (rankEightThird11component_64Block68 hcut02) (.cons rankEightThird11component_64Block81 (.cons rankEightThird11component_64Block85 (.nil))))
      18 92 0x100080188010a2c0106170182030305000500141a0108300106000303060500050801081c010b01010f3a010303020008220101f5c7dbf501298107ee04c2030300891000060601030303030005040103030503000e0101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_64Block104 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨149,1,false⟩],1229,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 105 0xb5e01a90fa203000d5e01a80f9803000a1401072201c20f8103000f22010b1c01051801d30eef03000918010506010500030303030fde0ee20a000a100103030fe90ede0082080008180129df8fb3ad0113ed0ec70d8e0303008903030300030316003b0101000100
      (by decide) ⟨614, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block105 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨149,1,false⟩],1105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block104 (.nil))
      31 49 0x1340011f4e010e1401141c01060801050101030502000b0e01091401820303030003030000030303030d003b0101000100
      (by decide) ⟨552, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block106 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨149,1,false⟩],999,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block105 (.nil))
      31 52 0xd240107060105080109580103030200203001101e011010010515018203030300030300000900050101030502003a0101000100
      (by decide) ⟨499, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block107 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨149,1,false⟩],883,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block106 (.nil))
      34 46 0x1628011212010f3601070e010e120106010106060103030303050500140e018203030300030307003f0101000100
      (by decide) ⟨441, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block108 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨149,1,false⟩],771,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block107 (.nil))
      30 75 0x512010501010d2801113601050100050e0153d03e8c040010140157943def04000720010f060103030600030368823ce300820c000d120182030303040007060103030200370101000100
      (by decide) ⟨385, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block109 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨149,1,false⟩],679,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block108 (.nil))
      29 57 0x1012010a5e01082801074c010646011e2001090c010b3a0182030300040007080105010005200103030603001b1d01030302001b0101000100
      (by decide) ⟨339, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block110 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨149,1,false⟩],619,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block109 (.nil))
      21 48 0xd0e010e3c01141a010614010d2e010620010601000d0e01070601070c01030303030500000003030a00230101000100
      (by decide) ⟨309, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block111 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨149,1,false⟩],549,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block110 (.nil))
      27 85 0x810010d4c010b460103010009320102efc8fee70141cf11b70a000912019f87aeaf013fd311a10303008903030610000e2801060601051401060100060601060e01050801030305000000030308002f0101000100
      (by decide) ⟨274, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_64Block112 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨149,1,false⟩],465,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block111 (.nil))
      26 88 0x30303030605000d7e010a100102a8c3028ad400820800050a010b1c01018ca1eabf01688e14ac0a000a1c0108200102f9c18bdf015eb913d20303008903030611001a0e01050801030100050501030302002d0101000100
      (by decide) ⟨232, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block113 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨149,1,false⟩],385,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block112 (.nil))
      28 78 0x1708010a350190e78d970101b5b318b60a000f35010d0601030302000c1b0101f7fd9baf010191c316e50b00101b0102edbf96f7010188a116990303008903030600000003031700350101000100
      (by decide) ⟨192, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block114 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨149,1,false⟩],229,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_64Block113 (.nil))
      30 66 0xa12010716010d380105010005040106140106898e04adc1008208000c0a010a120109400107060103030303060500052c011a0101101201030302000f0101000100
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block115 (hcut01 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨157,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩],213,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩],151,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons hcut01 (.cons (rankEightThird11component_64Block103 hcut02) (.cons rankEightThird11component_64Block102 (.nil))))
      23 60 0x303030305000303050900081001082601122e01061901820303030303000700141a010614010303060003030607000b0801030302002d0101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_64Block116 (hcut01 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨157,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩],213,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩],139,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons (rankEightThird11component_64Block115 hcut01 hcut02) (.cons rankEightThird11component_64Block114 (.nil)))
      24 86 0x2d4ab990131a809b205b1030300890f00053d01051b0103010005040106130101a583638300820303060a000738011a1a010f1e010b1601030305030008100105060100000003000504010303060300260101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)
end

theorem rankEightThird11component_64_closed (hcut01 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨157,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩],213,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩],139,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankEightThird11component_64Block116 hcut01 hcut02)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
  change (rawFangClosedBelow [(3, 4, false), (7, 1, true), (11, 2, false), (19, 1, false), (157, 1, false)] 159 3 (10 ^ 21) ∧
    rawFangClosedBelow [(3, 4, false), (7, 1, true), (11, 2, false), (19, 1, false)] 213 4 (10 ^ 21)) → rawFangClosedBelow [(3, 4, false), (7, 1, true), (11, 2, false), (19, 1, false)] 139 4 (10 ^ 21)
  intro hcuts
  rcases hcuts with ⟨hraw01, hraw02⟩
  have hcut01 := box_closedBelow_iff_raw.mpr hraw01
  have hcut02 := box_closedBelow_iff_raw.mpr hraw02
  exact box_closedBelow_iff_raw.mp (rankEightThird11component_64_closed hcut01 hcut02)
