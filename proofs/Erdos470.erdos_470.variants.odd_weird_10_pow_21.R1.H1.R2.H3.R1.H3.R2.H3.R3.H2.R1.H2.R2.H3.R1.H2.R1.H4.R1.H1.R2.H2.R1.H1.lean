import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H4_R1_H1_R2_H2_R1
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

def checkTwoTailBandBlock (B : ℕ) : ℕ → Box → List Box → ℕ → ℕ → Bool :=
  checkBoundedBlockWithPruning fangOddSplit true B (twoTailPruning B)

theorem checkTwoTailBandBlock_closes {B : ℕ} {b : Box} {cuts : List Box}
    (hcuts : ClosedBelowCuts B cuts) (fuel count value : ℕ)
    (hlo : 1 < b.next) (hodd : Odd b.next)
    (hc : checkTwoTailBandBlock B fuel b cuts count value = true) : b.ClosedBelow B :=
  checkBoundedBlockWithPruning_closes hcuts fuel count value hlo hodd hc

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

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1303component_02Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1451,1,true⟩],1639,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 1880 0xe0101010146021304010f090b0a02041501120000001c03010202151b1d0b0304191806060901010101142b000a09e9010cf92bb5098609c9b5a9bcfd0782d1e2d7b10398bcb8beff01f58ad58c990180b0a0b1873aad9aadc92381c381df0bd5ebd5f50aac9589f909a58d829d03b9b1d8d3038caf80df0288eacee578b0bb8b50000501b001ead4b303000901b00192f2db03000501b00192dfd374e7eb26f7f9228cab17aeaf0f000701b001c58b02000601b001dd2281200cf906001a01b001b7010005048a01b102000cff2bbb098609cdeda592db0785f2a3e3870399f9e1dbc901f5fca183df0180ebe0c5813ac8a09faf2391e092e90bdba086a30ab0fae7ff09a9b493bb03bafea2d5038de6dbe90289e5aeb378e8a0dd45b5c1f925fc98f55b000901ad0195a48d03000601ad01a3d5759dfd2789ff228cab17b9990e000701ad01c6dd02000501ad0140fb2281200cff07001a01ad01b00100060af501832bbf098609d0e7f7cbef078887f9eaeb039af7fd99a501f6c7fea8e3018193b5fcfd3adaa495f3239cc8f3c50bdeedd1970ab493fc8309aca3c9cf03bc86d481038ee198c5028ab798e7798db9e94f000501ad0187f1a103000901ad0196efd903000601ad01d18175c289279683228cab17c0b50e000701ad01c7e902000601ad018f2281200d8306001a01ad01ab0100050ca2010d852bc1098609d2a5a0e8b9078992e4eedd039bb78af89301f6edecfba50181a7a0d8fb3ae3a6919523a1fda3f30be0d4b6d10ab5e0c68509addba4d903bccaecd7038f9eb6f3028ae08e8179a086af50000501aa018dddb703000901aa0197d5bf03000501aa0193e7d775d48f279c85228cab17c4830f000701aa01c8af02000501aa0141992281200d8507001a01aa01a9010100000e8d02000d9d2bd90986079694e99db503a1acafeabb01fab49cd9bd018395a1a8e33bcfbdd8ad23e2f1e89b0bf6a5f8890ac8f7be9d09bef7e9d103c2fd94df0394fda39b028ecb8cb97aff9cf753000501ae01d3efbf03000901ae01a19b8703000501ae0195f7df77acd727e49d228cab17efab0f000701ae01cef702000601ae019122811f0d9d06001a01ae018c01020000010700810e8902000da12bdd09860798aabfa59903a2aacba89701fafff9fec10183bcf6e0df3be1c1cef123eddac8f70bf9f3c2fd0acc90d2a109c1e79fe503c485c68b0395f7dff7028f9cf6ed7ba4b68357000501aa01dfc7eb03000901aa01a2e6d303000601aa01a58b77d0e327f0a1228cab17f6c70e000801aa018301000601aa01a522811f0da106001a01aa0188010200000e8702000da32bdf09860799b5aaa98b03a2e9d9878501fba5e8d1830183d0e1bcdd3beac3ca9323f38ef9a50bfbdaa8b70acddd9ca309c39efaef03c4c9dee10396b4fea5028fc5ec877bb782c945b5c1f926e5b4815b000901d701a3ccb903000501d70196bbe177e2e927f6a3228cab17fa950f000701d701d0c902000601d701af22811f0da306001901d7010e8601020000090701191818120401011701110402010f040501140000001a0301183a0602010401120630010e2d000b05b101ad2be90986079eebc1bcc503a5a59de1ab01fce391edcd0184b3f788d33c97cdb2bd248e94eb8b0c84dca3d90ad5dc8ead09cab5c2a103c79eda8f0398e7968b01f5a4a6ed7c9481a745b5c1f92782d0ef12f7a9a109f5adff05a7c9b702da98970197ad8f78bd872894ad228cab188c9b71000701a101d3a702000501a10142e122811f0dad07001a01a101fb010100000def02000db92bf5098603a89ff09abf01fec6a9dcd90185aaf7b0c73ccdd9968924aecf8d9f0c8fc584b50adfa7cab935000701a101b7ee9303000701a101b7b2fb03000901a10180dc8f03000a01a1019fb90198b5930188ef9f5bedc528b8b918a1ef13000701a101d6cb02000601a1019d22811d0db906001a01a101ee010200000ded02000dbb2bf7098603a8defdf9ad01feec98af9b0185bee28cc53cd6db91ab24b483bdcd0c91abe9ef0ae0f494bb350006019801cafc86e9040006019801b0d1d2a104000901980184b89d030009019801c9e3bb0198cbe9018983cd5bedc528bebb18a5bd140007019801d791020006019801a722811d0dbb06001a019801ec01020000000dc52c8109860280a9c1cbe50186a1f7d8bb3d83e4f9d524cf89afb30c9aade5910ae8f386c52c000601c201cdd1829704000601c201b1d4eedf04000901c2019784e303000901c201ccb7c50199bd970189e9b35bedc528dcc518b7c314000701c201d9ef02000501c20143d922811c0dc507001a01c201e1010100006e0516131e061601191e0904010103011000000016090419182309021a120105050707030102122c000a0199010dcd2c8909860186f1a2c8b33da7ece6dd24e4daf0eb0ca1c8faf90aefa5aecd0891a2dd9703cfe1e4ef02db8bc9dd01b2bdebf75ed4cea531cae5fb19a5f59b0dc2f8f306a7e38b03cec7cd019a97ef018abaeb5bedc528f4cd18c5fb0d8fd306e8ef03dc8701ee877cd9448122811b0dcd0bab0a970983038101e701a5694d372321150f0b07050301130dd90101018f002b0101000100
      (by decide) ⟨819, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1451,1,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block0 (.nil))
      29 2244 0x1030101181503185a190301012b02030c0101050501160000000e495b1b010208101a090c020c27000b04c7019f2adb098613f5beb6f8f50986edeab6fb06d1ea92a8a70382a4ce92a901e7e2e28aff79b3de85e13797c282cf218e8e81c90b84da80c309e49f879f08e4c1ffdb03a1b582b502f6ebaac901fab9b4d350000501b3014afbeef525f997bf14b986fd0adaeba305b5f18902f5eedb018ae3b573b2dd24e99f228cab168bf928000701b301acbd02000601b3019b1ec5210c9f06001a01b301b501000601b301a32adf098613fbffb990a10989e8bcf08f06d3ffe8b08b0383a2e9d08501e8aebfb08379dbb3bddd37a9c5f9932198f6e2a50b88a7cbb709e7b89ba308e7b1b5ef03a2bdb3e102f7e5e7a501fb8b9f8750000601b30194aea12685cac314bfde890adeab9705b7d3e513000601b30190e173b2dd24f5a3228cab1693950e000701b301adc902000601b301af1ec5210ca306001a01b301af0100060aa001ab2ae70986148981bdbef9098fdde1e2b706d8ab94bfd303859fa0cbbd01e9c5f9fa8b7aaadeadd537cdcde69b21aec8a3dd0b8fc2e19f09edeac3ab08ed90a29703a4ce96b902f9dae0dd01fcaef3ef50000601e101c5acf9269eb0cb14cd8ca10ae5aaff05bb999d13000501e1018bebb973b2dd258dab228cab16a1cd0f000701e101afe102000601e101d71ec5210cab06001a01e101a30101000011040401180c2e0903012c05050e0204100000000f141909050a031517161a01150127000e0d9301af2aeb0986148fc2bfd6a50992d8b49bcb06dac0eac7b703869dbc899901ea91d79f8f7ad2b3e5d137dfd1dcdf21b9b184b90b9390ac9309f183d7af08efffd8ab03a5d6c7e502fad59db901fd80dea350000501b6014bddeca526aae3cf14d3e3ad0ae8eaf305bcfbf914000501b6018c98e573b2dd2599af228cab16a8e90f000701b601b0ed02000501b6013deb1ec5210caf07001a01b6019d010100000f8902000cbd2af9098614a6a687a7ff099d85d4e3d106e28cd7e2d50389d79ca19b01ec9adde0dd7bdd9ee9c3389edfbbcd21df9fd6fb0b9fdff2a909fc9bddbd08fa85d5f103a9b3f4bf02fe81f1fb01ff9f92d95a000601b601b3c9ff26d6969d14eb94970af58ac905c395bb13000601b601b7bf73b2dd25c3bd228cab16c28b0e000701b601b4d702000601b601b11ec5210cbd06001a01b60188010200000f8302000cc12afd098614ace789bfab09a080a79ce506e4a2adeab9038ad5b7def701ece6bb85e17c84f4a1bf38b0e3b29121ea88b7d70ba3adbd9d09ffb4f1c108fcf58c8503aabca5eb02fefcaed701fff0fd8d5a000601b601cc89ab26e2c9a114f1eba30af8cabd05c4f89713000501b6018de4eb73b2dd25cfc1228cab16c9a70f000701b601b5e302000601b601c51ec5210cc106001901b6010f82020005078901fb02000cc72b83098614b6c8cce2ad09a4b8a2f2c306e7c2eef68f038c92e0fbc101edd886fda77cc0b4b5b938cbe9a3f721faa5c8e10ba8e1edcb0a849acfc709819c9da303ac88efed0380b489e10280ebdcdb54000601b301f0e8ad26f595e714fbedf50afdeaab05c7cca113000601b301a8ed73b2dd25e1c7228cab16d4910e000801b301b501000601b301e31ec5210cc706001a01b301fa01020000000cc92b85098614b9e98dee8309a5f5cc8f8d06e8cdd9fa81038cd1eedaaf01edfdf5cfe97cd49f91b738d4eb9f9921ffd9f98f0baac8d3850a85e799c90982d3f8ad03accd88c30380f1a88f028194d1f557000501b7014cfd888326fbafa914ff99bb0affcaa505c8bdcf14000601b701bfc373b2dd25e7c9228cab16d7df0e000701b701b7fb02000501b7013eed1ec5210cc907001a01b701f70101000001070081000ccd2b89098614c0aa9085af09a8f09ec8a106eae3b081e5038dd08a988b01eec9d2f4ed7cfbf4c9b338e6ef95dd228ac2d9eb0bae969df90a8980adcd0985c3aec103add5b9ef0381ebe4eb0281e6bca95b000601b30195c7af2787e2ad1585f0c70b838a9905caa0ab13000501b3018eecef73b2dd25f3cd228cab16defb0f000701b301b98702000601b301812281210ccd06001a01b301f10100050687010cd32b8f098614ca8bd3a8b109ada89a9dff06ee83f18dbb038f8db3b4d501efbb9eecb37db7b4ddad3981f587c3229adfeaf50bb3cacea70a8de68bd30989eabfdf03afa283f10383a3bff50282e19bf751000601b601baa6b1279aaef3158ff3990b88aa8705ccf4b513000601b601b0f173b2dd2685d3228cab16e9e50e000701b601bad902000601b6019f2281210cd306001a01b601e9010100000ee702000cd52b91098614cdac94b48709aee5c3bac906ef8edc91ad038fccc193c301efe18dbef57dcb9fb9ab398af782e522a0949ba30bb5b1b3e10a8fb2d5d5098ba29ae903afe69cc70383e0dea302838a91915a000601b601c6c68727a0c8b515939edf0b8a8a8105cde5e313000501b6018fc7c773b2dd268bd5228cab16edb30f000701b601bb9f02000601b601a92281210cd506001a01b601e6010200000edf02000cdb2b97098614d78dd7d78909b39dbf90a706f2af9d9d83039189eab08d01f0d2d9b6bb7e86dfcda539a5fcf4cb22b0b1acad0bbae5e48f0a9498b3db098fc9ac8703b1b2e6c9038598b9ad028484f0df5a000501e8014deba58927b394fb159da1b10b8fa9ef05d0b9ed14000601e8018bc973b2dd269ddb228cab16f89d0e000701e801bcf102000601e801c72281210cdb06001a01e801de010200000204020201010101010f0912030190032d03130201010216000000054213061103021a050e0511030202011031000a01ba010ce52ba1098614e7b09d91b709bad08d9f9906f7e5b4b0bd0393c5af8ab301f29082d3857ee9f5999b39d386dcf522cbb79e930bc3e7dfb10a9c97a5e50996dff3b903b487e1f70387cad1930285d1bae10194e0b1f14ea8c3b727d294c515adfb8f0b9889d105d4f0d302da98970190fcf773b3af26bbe5228cab178aa30d8fd306e8ef03bfcf01ee877cd93ff92281210ce50bab0a970983038101e701a5694d372321150f0b07050301130ed1010101b000310101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1451,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block1 (.nil))
      26 2155 0xbcb2a8709861fb5af8f98bf12ece9898ed908c8dea786d706a4a38384f302edca8d829d01dbacbb81ab72f2dbeeb5349cefc9bb1faaf692bd0ab8fcdbbf09a18ee2cb08a89e8eb7038b84f69902e2dfafbd01ed82fa8f6bdeb7c146f9bcd923f4e7eb13ace2810a91ad9f0590d7fd70000601b801ab9968c5e122eccb228cab14f4ad09c0c3068feb0395c117000501b80139f71ec5220bcb07001a01b801cd01000603a001cf2a8b09861fc09bbdbfb312f3aa8ba68508cbd8f9bfeb06a6b8d98cd702eec8a8bff901dbf898a6af739ab1a6b134aef3bfff1fb5def3990abccaa6b309a4a7f6cf08ab8dc4cb038c8da7c502e3d9ec9901edd4e4c36c83d0cd4791fc8524819aef13b3b98d0a94ed930592bad96e000601e801d8c568e9ed22f8cf228cab14fbc909c3e7068feb0396cd17000601e8018b1ec5220bcf06001a01e801c50100050ac501030b0c011701130511040201181803090d120000000c050901030c06032b1c19150f0804011026000a0abd010bd12a8d09861fc5d1d4d2ed12f6caccb1db08cd96a2dcb506a7c3c490c902ef87b69ee701dc9e86f8f173ae9c82af34b7f5bba11fbb93a3c70abeb18bed09a5f4c0d108acc59fd5038cd1c09b02e4978ac701edfdd9dd6c969d93479e9bdb2487b4b113b6e4d30a96cd8d0593ac876f000501b80183ef9b68fbf322fed1228cab14ff9709c5b9068feb03979318000601b801951ec5220bd106001a01b801c101000601b801d52a9109861fd0be82f9e112fd8bcec98708d090f595c906a9d99a98ad02f085d1dcc301dce9e49df573d5f1baab34c9f9b1e51fc5fc84a30ac1fed6e109a98dd4d508afb4d5e9038dd9f1c702e591c7a301eecfc4916cbbb69f47b6db872493e7b513bdbbdf0a9a8d8105958ee36e000601b8019cc7699fff238ad5228cab1586b309c8dd068feb03989f17000601b801a91ec5220bd506001a01b801b901010000000bdb2a9709861fe0e0c8b48f1386ed91ec8908d4c8f0eba706acf9dba48302f1c2faf98d01dddbb095bb7491b1cea534e4ffa3cb1fd69995ad0ac7b3878f09adf3b2db08b3dbe787038fa6bbc902e6c9a2ad01efcaa3df6cf39bf147dbba8924a6b3fb13c7beb10a9facef0597e2ed75000501bc0184e0c969d691239cdb228cab15919d09cdd3068feb0399f118000501bc013ac71ec5220bdb07001a01bc01ad01010000109702000be72aa309862081a5d3a8eb139ab098b28d08ddb8e896e306b3baddbbaf02f4bdcdb2a101dfbec884c77588b1f699359b8b87971ff6d3b7c10ad29be7eb09b7beeee708bcaa89c30392bfcfcd02e9b8d8c101f1bfe2fb60000601bc01a4f88d24cbcd8713dbc3d50aa9eccb059d8b8113000501bc0185e8cd6ac2b523c0e7228cab15a6f109d7bf068feb039d9518000601bc01831ec5220be706001a01bc019601020000108102000bf32aaf098620a1eade9dc713adf39ef89108e6a8dfc29f06b9fbdfd2db02f7b89febb501e1a1dff3d375ffb29e8d35d196eae320978dd9d50add84c8c709c18aaaf308c4f8abff0395d8e3d102eca88ed501f3b5a29760000501bc0148eeb69124f0e69313efc8f90ab4aca705a2b39514000501bc0186f0d16baed923e4f3228cab15bcc509e1ab068feb03a0b918000601bc01bf1ec5220bf306001901bc011080010200000ff302000bfb2ab7098620b7c3baebaf13baf5a3a6e908ec9e84b4c706bea78be2a302f9b4d6e6ed01e2b99abddb76cedd8e8535f59ed7eb20acdf9b8d0ae49fdeaf09c7bcd2fb08cad798a70397e9c6a902ee9d888d01f4d8f6ff61000601b9019fb4e92589cc9b13fcf7910abbac8f05a5f8cd13000501b90187cba96bf6f123fcfb228cab15cafd09e7f3068feb03a2d118000501b9013be71ec5220bfb07001a01b901f201000506c6010c872ac3098620d888c5e08b13ceb8a9eced08f58dfbe08306c4e88df9cf02fcafa9a08101e49cb2ace777c5ddb5f936abaabbb720cd99bda10aef88bf8b09d1888f8708d3a5bae3039b82daad02f18cbea101f6ceb69b57000501e10149e8f2ed25aee5a71490fcb50ac5ebeb05aba0e102da98970188d3ad6ce39524a187228cab15e0d109f1df068feb03a5f531000601e101a31ec5220c8706001a01e101dd010100001b01020420241305101d050a0c010e00000006080702010a020c18052b490c24000a04ec010c8d2ac9098620e8ab8b9ab913d899ed8fef08f9c5f7b5e106c888cf85a502fdecd2bccb01e58dfea4ad78819dc9f336c6b0ad9d20ddb6ceab0af4bcefb909d5eded8d08d7cccc81039ccfa4af02f2c499ab01f7c995e957000601d6018dd1ef25c1b1ed149aff870acb8bd905adf4eb02f1c981018997af73b2dd24b38d228cab15ebbb27000701d601a7c701d5e36ffd3cc11ec5220c8d0e001a01d601d3010100001508041b1814040b0a0101012e010d0a0116000a01d601cd02000c912acd098620f397b9c1ad13dedaefa79b08fcc0c9eef506ca9ea58d8902feeaedfaa701e5d9dbc9b178a8f381ef36d8b4a3e120e89faf870af88abaad09d987819108dabc8295039dd7d5db02f3bed68701f89b809d5a000601d601a6919b25cde4f114a1d6930acecbcd05afd7c702f2c3950189c4db73b2dd24bf91228cab15f2d727000701d601a8d302000601d601d51ec5220c9106001a01d601cc010200001905090f18041f0803010116190c060402021218000701c1010fc302000c972ad309862183b9fefbdb13e8bcb2ca9d0980f8c5c4d306cdbee698df0380a89796f101e6cba7c0f778e4b395e936f3ba95c720f8bcc0910afdbeeadb09ddecdf9708dee393b3039fa49fdd02f4f6b19101f995dfeb0194e0b1f14acaf09d25e0b1b714abd8e50ad3ebbb05b2abd102f3fab3018a88dd73b2dd24d197228cab15fdc10d8fd306e8ef03aaa501ee877cd93cf31ec5220c970bab0a970983038101e701a5694d372321150f0b07050301130fc2010201ba002d0101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1451,2,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 191 0xefb0200050601f90100050601f30100050601eb0100050601e90100050601e10100053a01d302031829070902080101010116180101030a0d1400061a01b902041102010b0d2f140101021f0b140602030112050200000eb11b00050601ad0100050601ab01000506018f010005060189020100000e870700051c01fd020806010f083109082a0a0a0f010210000528010def0200050601ed0100050601e3020100000ddb02140d03111b040c041e01013513010e05021900430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1451,2,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block3 (.nil))
      36 235 0x10cf0200050601c70100051e01c3020b0a13083f091817010503040506011100063c0110bb0200050601af0100050601990201000010830700050601f50100050601df0100057601d50201172809010f04020219180310020301101300055801cf020202010101180f031e0f0206191601010c050202030116050fcd1c00051d01c50202150a0c0c230b010112061e09020302010212050fc3020300000fb702071206300906020501012906080602020107123200052201b10100050601a50100051c019f021502190e022f02062f01031302020e050200000f8b020100000f8502011f00450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1451,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 212 0xefd0200050601f90100050601f30100050601eb0100050601e90100050601e10100053601d3023f07190108110502181809020d010e1100051a01b9020b0204071815020111076729170a0705020212050200000eb31b00050601ad0100050601ab01000506018f020100000e8b0206190e0a1c13012c0301110304010e050e89020300000e892000051e01fd02180711181871030103121e05110101011200052b010df10200050601ed0100050601e3020100000ddb0206011811019004030414130c020c0101021005021c00430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1451,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block5 (.nil))
      36 229 0x10d10200050601c70100051e01c3020a12071701170f091917010702080503100502000010bb1900050601b10100050601990201000010830700050601f50100050601df0100056c01d5021118141c151b040d07090a0203010e1100055001cf0203180b0b0a10080902020201320e080110050fcd1600051901c50236022e020a261503030b050203010e050fc3020300000fb902010110082907070a041b150302070a0201012d00082801b10100050601a501000522019f021a03020117010a0e0e170405012e03090806010114050200000f8b020100000f8502012500450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1447,1,true⟩],1639,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 1883 0xebf02000cf92bb1098609c684f699a1078094d6d6e50397aca7b38b01f4b497d1ed018082fa8cb33a98cee2dd22f595d4eb0bd1dcc6f90aa8c1eacd09a58d829d03b895f8ef038caf80df02888d95a90194abf3a54fa380932881ffad15cfaecb0ba9c99505dbdbab69000601c401abef74e7eb26f7f92280a717aeaf0e000701c401c58b02000601c401dd21f5200cf906001a01c401be0102000013030206110230062a1818010c12000704ae010eb702000cff2bb7098609cabba9ba970783b484e6b30398e98de8dd01f5a5bbbeeb0180bea5a0f53ab3cb8efb2385ad88fd0bd78f82ff0aada5f08b09a9b493bb03b9e1fad9038de6dbe9028987c9cf78bdd08154000501ad01eee5f903000901ad0195a48d03000501ad0192efd9759dfd2789ff2280a717b9990f000701ad01c6dd02000501ad0140fb21f5200cff07001a01ad01b601000606fb01832bbb098609cdb4f6a5bb0785c8f8f0e70399e6fce1e901f5f0fe87bf0180e5ecd9a13ac5c8d78f23909281890bdadbab830ab0bdf3df09aca3c9cf03bae9fbf5038ee198c50289d9979378e2dbfd459d82cd25faba9557000901ad0196efd903000601ad019cf575c2892796832280a717c0b50e000701ad01c7e902000601ad018f21f5200d8306001a01ad01b101010000000d852bbd098609cef1dcdb8d0786d3b2f681039aa5f49eaf01f696dfabe90180f9d0b5b73acec7bb992395c4bd8f0bdcc1bf850ab289f5c909addba4d903bbadfcc3038f9eb6f3028a81fdf578f5a1fb56000501cd0180a4a303000901cd0197d5bf03000501cd0193b3c375d48f279c852280a717c4830f000701cd01c8af02000501cd01419921f5200d8507001a01cd01af010100001916191e0513120627030101041200050af4010d04081b1978301501030a0b000b09a6019d2bd509860793d0ebb4b903a0998df4f701f9dbeedfe10182e6fd87bf3bbab8ec9123d6a28dd70bf28baf9d0ac59a8bc109bef7e9d103c1de83eb0394fda39b028debcf8d7ad3e9e349000501aa01c69dcb03000901aa01a19b8703000601aa01c2eb77acd727e49d2280a717efab0e000701aa01cef702000601aa019121f51f0d9d06001a01aa0193010100000e8f02000da12bd909860795e5dfbeed03a196fcee8301faa7b1a8b501838ec4bfeb3bccb6b4a523e18785e30bf5d7d7a10ac8b28f9509c1e79fe503c2e685870395f7dff7028ebd9cd17af8f5df53000501aa01d1f1e703000901aa01a2e6d303000501aa0195f08777d0e327f0a12280a717f6c70f000801aa018301000601aa01a521f51f0da106001a01aa018e010200000e8d02000da32bdb09860796f099c48703a1d5f4aac901facd92ccdf0183a2a89c813bd5b598af23e6b9c1e90bf7bdeba30ac9fe90ff09c39efaef03c3aa85d50396b4fea5028ee683b37b8bbbdd53000501a701d7dbf503000901a701a3ccb903000601a70186d577e2e927f6a32280a717fa950e000701a701d0c902000601a701af21f51f0da306001a01a7018c01000603e901ad2be50986079ca4bbde8903a490c9d9a701fc89f982b10184859ae8ef3c82af8ce12481b5ee870c80bccfad0ad1fa9a9109cab5c2a103c5fe88db0398e7968b01f5a4a6ed7be899d3459d82cd26f4eebb12f0d29509f1ee8b05a7c9b702d99e830196f7db78bd872894ad2280a7188c9b71000701a101d3a702000501a10142e121f51f0dad07001901a1010e81010100000df502000db92bf1098603a78a96c4cb01fdecc0dcad0184fbf191f33cb8a7e59d24a1e4d6ab0c8ba1c7b90adbc2a58d36000701a101968caf03000701a101b7b2fb03000901a101f7f2db03000901a101c7fe8d0197ffaf0188ef9f5bedc528b8b918a1ef14000701a101d6cb02000601a1019d21f51d0db906001a01a101f4010200000df302000dbb2bf3098603a7c98e819101fe92a280d701858fd4ee893cc1a6c9a724a79792b10c8d87dbbb0add8ea6f7350006019801c9da8cfd040006019801b0d1d2a104000801980118fbcdc1040009019801c8c1f7019895fd018983cd5bedc528bebb18a5bd140007019801d791020006019801a721f51d0dbb06001a019801f201020000000dc52bfd098601ffcf88b6a90185f2c7baf73ceea0bdd924c293becf0c9686bfc50ae58ab0892c000601bc01ccae908304000601bc01b1d4eedf04000901bc018e93bf03000901bc01cb9589019987830189e9b35bedc528dcc518b7c314000701bc01d9ef02000501bc0143d921f51c0dc507001a01bc01e7010100000304260f7219170321020a070c00000003050612160212660c04060228081603100027000a01bf01cd2c8509860186c1d6abcf3d929bce8124d7ddaee70c9d9f8fcd0aebbab7b1088eb3a78303cebe92bb02da918d8101b2bdebf75eb39ae931b9a6b7199cfed70dbe968f06a5c68703cda4b10199e1bb018abaeb5bedc528f4cd18c5fb0d8fd306e6bb03dc8701edb37cad448121f51b0dcd0ba70a970983038101e701a5694d372321150f0b07050301130ddf010100001f04013018180b20020101010c0201040501120000001d0202021324043e1602120501010e01b500090d010dd9020104002f0101000100
      (by decide) ⟨819, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1303component_02Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1447,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block7 (.nil))
      33 2538 0xfd502000c912ac9098620e7c9bee99113d7dfa5d8d708f9aba8b3f906c7f58cc89d02fde3e2e6d301e588d4f0e577feb8d3bb36c58e8ed520dcd5a2b30af49cb69109d5d18bc508dabc8295039cc5d99702f3bed68701f7c3b5c15b000601bc01a6919b25c0c2a514a1d6930acecbcd05ade4f302f2c39501899497738a8124bf912280a715f2d727000701bc01a8d302000601bc01d51ec5220c9106001a01bc01d401000505d801cb02000c972acf098620f7e6a5b79713e1bdb087c108fde1dbd4ef06cb94bad7eb02ffa0c99ca501e5f9f8dde378b9e3e7fd36e08abaf320ececd6c50af9cef29709dab5918308dee393b3039e91db8102f4f6b19101f8bde9e75a000601b301caf09d25d388a314abd8e50ad3ebbb05b0b88502f3fab30189d881738a8124d1972280a715fdc127000701b301aaa502000501b3013cf31ec5220c9707001a01b301ca01000605d2019f2ad7098613eebae8c5f90983d4f5abb706cfbea2ecd303819ca78ebd01e790fdef8b7988f2d8d5378485cb9b2182b6c6dd0b80e7c29f09e0e598ab08e4c1ffdb03a0a1ddb902f6ebaac901f9e184ef50000501b3014afbeef525ebe5cb14b986fd0adaeba305b3fc9d14000601b301b2b9738a8124e99f2280a7168bf90e000701b301acbd02000601b3019b1ec5210c9f06001a01b301bd010006078901a32adb098613f4f9c4e5950986cec296db06d1d396f78703829a9687c901e7dcc0b7df79b0ba918137968393af218d9bbee90b84b3eaa309e3fd9bff08e7b1b5ef03a1a9ded502f7e5e7a501fab2d2b350000601b60194aea125f8949f14bfde890adeab9705b5dea913000501b6018adfd5738a8124f5a32280a71693950f000701b601adc902000601b601af1ec5210ca306001a01b601b7010100000fab02000cab2ae309861481f6fda3cd098cc1dbeda306d5fcff8bef038495f3f9e101e8f3c5c98779ffc981d937b9fea3d721a2e5af810b8bccbaab09eaada3a708ed90a29703a3b9e18d02f9dae0dd01fbd5edbb5a000601b601c5acf92690f1c714cd8ca10ae5aaff05b9a2c113000601b601ba8d738a81258dab2280a716a1cd0e000701b601afe102000601b601d71ec5210cab06001a01b601aa010200000fa502000caf2ae709861488b5d9c2e9098fbba8d8c706d891f396a3038593e2f2ed01e9bf8891db7aa790ba8537cbfbebeb21adcaa78d0b8f98e2af09edc5a6fb08efffd8ab03a4c1e2a902fad59db901fca7baff5a000501b3014bddeca5269da09b14d3e3ad0ae8eaf305bb84cd14000501b3018be7a9738a812599af2280a716a8e90f000701b301b0ed02000501b3013deb1ec5210caf07001a01b301a401020000000cbd2af50986149f919cb08b0999e4f5d08506dfdb89bad90388cca79ad701ebc7b190817bb1cabf9f388af3a8b121d3abcbb70b9be3eebd09f8d9b3e108fa85d5f103a89de6cb02fe81f1fb01fec58aad57000601b701b3c9ff26c8c3c114eb94970af58ac905c19bf713000601b70185cb738a8125c3bd2280a716c28b0e000701b701b4d702000601b701b11ec5210cbd06001a01b7018f010103000604a001000cc12af9098614a5cff8cfa7099cdec2bba906e1effdc58d0389ca9693e301ec92f3d8d57bd991f7cb389cf0f0c521de90c3c30b9fb096c109fbf1b7b508fcf58c8503a9a5e7e702fefcaed701ff96d7f152000601b301cc89ab26d4f29514f1eba30af8cabd05c2fe8313000601b301b2e7738a8125cfc12280a716c9a70e000701b301b5e302000601b301c51ec5210cc106001a01b3018901000607bc01c72aff098614afae82fe9109a194f5dc9f06e58fabd4db038b86fcc9b501ed8497c5d37c94bd8c8d38b7ed9ce321eea7f7d50ba4e2d2c70a80d5bcf309819c9da303aaf1e9d10380b489e10280918c9750000601b601f0e8ad26e7b89314fbedf50afdeaab05c5d19513000501b6018df6d1738a8125e1c72280a716d4910f000801b601b501000601b601e321f5210cc706001901b6010f81010100000eff02000cc92b81098614b2cdb18ddf09a2d1dc91f106e699e5d9f5038bc5f485fb01eda9f8e9fd7ca8a0e8a338c0ec80ed21f3dab3db0ba6c8e6c90a82a1bedd0982d3f8ad03abb5ea9f0380f1a88f0280b9f2f95b000501ba014cfd888326edcfbd14ff99bb0affcaa505c6c29b14000601ba018d9f738a8125e7c92280a716d7df0e000701ba01b7fb02000501ba013eed21f5210cc907001a01ba01fe01020000010700810ef902000ccd2b85098614b98c8dacfb09a5cba8fd9506e8aed9e4a9038cc3e2ff8701edf5bbb2d17ccfe8a0cf38d2e9c98121febfabe70baa958ecd0a85b9c2b10985c3aec103acbdebbb0381ebe4eb02818bc0bd5e000601b60195c7af26f9fe911585f0c70b838a9905c8a4a713000601b601babb738a8125f3cd2280a716defb0e000701b601b98702000601b6018121f5210ccd06001a01b601f8010200000ef102000cd32b8b098614c2ea97dbe509aa81dc9e8b06ebce87f3f7038e80c9b4d901eee6df9fcf7d8b93b59138ede5f59f228ed6dff90bafc7cad30a8a9dc7ef0989eabfdf03ae89eda50383a3bff5028285f4e35a000601e301baa6b1278cc48f158ff3990b88aa8705caf7b913000501e3018efea5738a812685d32280a716e9e50f000701e301bad902000601e3019f21f5210cd306001a01e301f001020000040b04280b022d0312060f0f090a0e000000130202240d260502010230030904020102010102142c000b039401d52b8d098614c689c5ebb309abbec2d3dd06ecd8c1f991038ebfc0f19f01ef8cc0c3f97d9ef791a738f6e4d9a92294899bff0bb1added50a8be9c9d9098ba29ae903aecdedf30383e0dea30282aedbc550000601b301c6c6872792dbb915939edf0b8a8a8105cbe8bf13000601b30194f3738a81268bd52280a716edb30e000701b301bb9f02000601b301a921f5210cd506001a01b301ed0100050394010cdb2b93098614cfe7d09a9d09aff4f5f4d306eff7f088df038ffca7a6f101effde4b0f77ddaa2a5e93991e185c722a4a0d0910bb6e09adb0a90cdcf97098fc9ac8703b099efdd038598b9ad0283a98feb51000501e1014deba58927a5a1b7159da1b10b8fa9ef05cebbd114000501e1018fd8dd738a81269ddb2280a716f89d0f000701e101bcf102000601e101c721f5210cdb06001a01e101e50101000002011811071701090e30010d0404031400051401171e13040118160202040804010302011011000a01ba010ce52b9d098614e084b6e8a309b7a4f680ed06f5ac92a2e10392b6fcd5cf01f1bacae6c97ebd94f2d739bedaf9f922bf9cfcaf0bbfdefee50a98c9d8a90996dff3b903b2edf2e30387cad1930284f591d50194abf3a54ea8c3b727c4968915adfb8f0b9889d105d2f0ef02d99e830190c9e373b3af26bbe52280a7178aa30d8fd306e6bb03bfcf01edb37cad3ff921f5210ce50ba70a970983038101e701a5694d372321150f0b07050301130ed7010101b000390101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1447,1,true⟩],1451,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block8 (.nil))
      30 2670 0x202031615020228040301190e061001040202010102160000000f090e19080117160201181703011204102b000b0c9001ab29e309861ed3dfeebaab12b29ff5bccd08ae8ec184a30690dffcbeef02e4da95d6e101d682f3b487708ddaf6d932facc9ed71ec9c7ac810a98c2b9ab0984acaea70891a2dd970381b9ba8d02db8bc9dd01e7a2bcbb0194e0b1f14d8bbee923859cc7158391910b81d28f06a7e38b0380b9a70180938d73b2dd66a581228cab2280a714bacd09a6a3068feb038ce1018f000601bc01d71ec5230bab06001a01bc019b01000601bc01ad29e509861ed99490d4ad12b5bfa3cc9b08afcba7b9f50691eab6c48902e5998d93a701d6a8d4d8b170a1bed2ef3383cb82e11ecef9e8870a9aa8cdad0985f8b0910892dab8a10381fdbadb02dbc8e88b01e7cba39d0194fad1974d998bdf238bb3f11586ebf70b83cae906a8f1cd0380fd910180a9db73c78b66b7872292ad2280a714be9b09a7f5068feb038da7018f000601bc01e11ec5230bad06001a01bc019701000607aa01b329eb09861ee9b0f7a2b312bf9dadfb8508b481dadaeb069589e4d3d702e6d5f3c8f901d799f8c5af70dce9e7b1339ec7aeff1edf919c990a9fdb89b3098adcb5cf089781c9bf0383c9bcc502dd80c39501e8c5d7c30195c9af894dc1f2c1239df9ef1591fca90b89b4f706ac9d930382c8cf0180edc574849566ed9922a4b32280a714c98509aceb068feb038ef9018f000501c00138ff1ec5230bb307001901c00111890101000001070081000bbf29f709861f89eac4bebf12d2d9c2d8d908bceec19cd7069bc8c0f2f302e9cfc0b49d01d8fcc09fab71d3c090b533d4c087bb1effc084bd0aaac081bf0994a4c0cb089fcfebfb0386e1c09902dfeff9a901eabac08f0196e6eaed4e93c08523c385eb15a89d8d0b95899306b2f49f0385dfcb0181f59974fea967d9bd22c8bf2280a714ded909b6d7068feb03929d019b000601bb01bb1ec5230bbf06001a01bb01ef010005098c01db02000bc92a8109861fa4efefc0c912e2f6a9a6df08c49ec1a8f106a0fce38cf502ec8a95e2fb01dab9a6d4fd72b6b2dda33481b9fbed1f9abcb0db0ab3bee5c9099ca0c9dd08a6e6b3ad0389b5c39f02e2a2918f01ec86c1f96ba5efb746ed9d8323e1fabd13a9b6bb0a8fcda5058dff9b72000601bb01e69f68b3db22e6c92280a714f0df09bef1068feb0394fb17000601bb01ed1ec5220bc906001a01bb01da010005098d01d702000bcb2a8309861faaa491dacb12e695d7b6ad08c5dba7dec306a2879d928f02ecc98d9fc101dadf87f9a772ca96b9b9348ab8dff71f9feeece10ab5a4f9cb099deccbc708a89e8eb70389f9c3ed02e2dfafbd01ecafa8db6bb8b5b546f9bcd923e891e713ace2810a91ad9f058ef0a172000501b80182fced68c5e122eccb2280a714f4ad09c0c3068feb0395c118000501b80139f71ec5220bcb07001a01b801d60100050aca010bcf2a8709861fb58cd68ecf12ecd4b3d5c908c8d4f4c9e706a49c919cc302edc6fc98cd01dbaacac1fb72f1ddf1e5349cb6a88b1faad3e4ed0ab8f1a1cf09a184cf9b08ab8dc4cb038b81c58902e3d9ec9901ed80f69f6bddc1b14791fc8523f4c0bb13b3b98d0a94ed930590d2ad6f000601b801aa8968e9ed22f8cf2280a714fbc909c3e7068feb0396cd17000601b8018b1ec5220bcf06001a01b801cd01000603a601d12a8909861fbac0f8a8d112eff3e1e59708ca91daffb906a5a6cba1dd02ee85f3d59301dbd0abe6a57385c1cdfb34a5b58c951fb086a0f30abad7b5d109a2d0d18508acc59fd5038bc5c5d702e4978ac701eda9dd816bf087af479e9bdb23fad7e513b6e4d30a96cd8d0591c3b36e000601ee01c0d768fbf322fed12280a714ff9709c5b9068feb03979317000601ee01951ec5220bd106001a01ee01c9010100001a06042c032f010111070f090c010a021000000002040201020101011830600f0301020201160c0d0f0703011832000a0ab8010bd52a8d09861fc5a9bcdcd512f6b2be84b308cd8ba7eadd06a7bbbfac9102ef83e2ce9f01dc9beeaef973ad8986a734b7b2d4a91fbaeb98ff0abea3ddd509a5e8d4d908afb4d5e9038ccdc6f302e591c7a301edfbaac56c9593ab47b6db87248786b913bdbbdf0a9a8d810593a5bf6f000501b80183edf3699fff238ad52280a71586b309c8dd068feb03989f18000601b801a91ec5220bd506001a01b801c101010000000bdb2a9309861fd5c6a3aadb138090c8b39d08d1c1db8bd306aadaedbbdf02f0c0c983f101dd8d929bf773e8b49ae934d2af80c71fcb82cd910ac3d699db09aaccda9708b3dbe787038e99c8dd02e6c9a2ad01eef5deeb6ccce5a547dbba892499ccb713c7beb10a9facef0595f8d175000501bc0184b1dd69d691239cdb2280a715919d09cdd3068feb0399f118000501bc013ac71ec5220bdb07001a01bc01b501010000109f02000be72a9f09861ff5fff0c6e71393ccdd90f108daaec1cdbf06b199c9dafb02f3ba95ef9501deefd9f5f374df8ac3ed3588a7d9831febb1b5b50acebb91e709b494e59308bcaa89c30391b1ccb102e9b8d8c101f0eac7b760000601bc01a4f88d24bed8b313dbc3d50aa9eccb059b9ef513000501bc0185b9b16ac2b523c0e72280a715a6f109d7bf068feb039d9518000601bc01831ec5220be706001a01bc019e01020000108902000bf32aab09862096b9bde2f313a788f1eec508e39ba88fab06b7d8a5fa9702f6b3e2dab901e0d2a1cfef75d5e0ecf135bea0b1bf208be09dd90ad9a089f309bddcf08f08c4f8abff0394c9d08502eca88ed501f2dfb08360000501bc0148eeb69124e3e4af13efc8f90ab4aca705a0c59914000501bc0186c1856baed923e4f32280a715bcc509e1ab068feb03a0b918000601bc01bf1ec5220bf306001901bc011088010200000ffb02000bfb2ab3098620ac8ac6cafb13b486aaacfd08e98ec1e5f306bc828e8eff02f8afc0ccd101e1e9a6e19776a4efddc935e29bc1e720a1aa8df10ae0b8d9fb09c48cf7b708cad798a70396d9d2bd02ee9d888d01f482cb8b61000601b9019fb4e924fcc1d713fcf7910abbac8f05a489b102d99e8301879bbd6bf6f123fcfb2280a715cafd09e7f3068feb03a2d130000501b9013be71ec5220bfb07001a01b901fa010005038d010c872abf098620ccc493e78713c7c2bf8ad108f1fba8a7df06c2c0eaae9b02fba98db7f501e3cbeebb93779bc686cd3698949aa320c1d8f6950aeb9dd28709cdd582b308d3a5bae30399f1d69102f18cbea101f5f7b3d757000501d40149e8f2ed25a1cdd31490fcb50ac5ebeb05a9afd502f091e30188a391738a8124a1872280a715e0d128000701d401a5f501d5e36ffd3ca31ec5220c870e001a01d401e5010100001405030a1011072d010218170a0309041016000701c1010fdb02000c8d2ac5098620dce0fab58d13d1a0c9b9bb08f6b1dbc8d506c5e098bde902fce5f3edc701e4bd92a89177d6f19b8f36b390c6c120d1f0aaa70af0d08e8d09d2b987f108d7cccc81039bbdd7fb02f2c499ab01f6f1e7fd0194abf3a54a8dd1ef25b493d1149aff870acb8bd905ac82e702f1c9810188e6fb738a8124b38d2280a715ebbb0d8fd306e6bb03a7c701edb37cad3cc11ec5220c8d0ba70a970983038101e701a5694d372321150f0b07050301130fda010201ba00350101000100
      (by decide) ⟨725, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1447,2,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 250 0xeff0200051d01fb023006150471071f0e02080b070c050ef91200055701f10100051e01ef021f021b082811040109220705070a0102101300051a01e70100051a01d902020201024e0b04320e0802020c0f00054701bf0100051f01b90202270e1f0a07090f1714010102020e050eb7020300000eb31a00050601b1010005220195021c050812030a182a0a000501010118181103030214050200000e910e000506018d020100000e830700050601f50100050601f30100050601e9020100000de1021601010b2529040101121e01030e020202021a00051a010ddb020602020101034813051813030116010101011205021800430101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1447,2,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block10 (.nil))
      37 152 0x10d10200050601cb0100051e01c3021d0601160215020a2402240613010a02100502000010b71900050601a102010000100600065701fd0100050601e70100052101dd02283c14020101220707020a020306010110050fdb020300000fd71c00050601cd0100050601bf0100050601b90100050601ad0100050601a701000506019101000506018b020100000f8302010900470101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1447,1,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 244 0xf810200051f01fb020d0404070c0830183c05030103010e050ef91400055b01f30100051601ef020432132b2c0d0102080b00052001e70100052001d9020d0406072501040f16040202171c09080701121500054301c10100052501b9020d040402010d0b1c101104020101010101182d0414050eb7020300000eb32000050601b10100051801950204070e132840070109100a050200000e9113000506018f020100000e830700050601f70100050601f30100050601e9020100000de1023709082504040101010c0c210206030510050200000ddb02151c140404141101010203240c090b0201021205023500430101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1447,1,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block12 (.nil))
      37 156 0x10d10200050601cd0100052201c50201020301010202010b0e130518763b0805010101140502000010b91d00050601a102010000100600065701fd0100050601e70100052101dd02370d042603020203181805030807010110050fdb020300000fd71c00050601cd0100050601bf0100050601b90100050601ad0100050601a701000506019101000506018b020100000f8302010900470101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block14 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,false⟩],1453,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,false⟩],1449,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons hcut01 (.cons rankEight1155Head1303component_02Block2 (.cons rankEight1155Head1303component_02Block4 (.cons rankEight1155Head1303component_02Block6 (.nil)))))
      16 845 0x134b01d502060c03030a06080f38310e0901010e0510d30207060111071701041301130518210f011005042800113401910201000011830700050601e90201000010d30212241c17031531020d0502050c050217001006b301118f02000bad29e909861ee482b3f4d912bc81b8dfcf08b2c6bcda81069480bdcac502e697bef3ab01d6f4bfabcd70c99b8ad33395d290bd1ed9e4bd8b0a9df6e9d90989928cad0892dab8a1038386848f02dbc8e88b01e89d9c890194fad1974db4b4832397e98d158ea5bb0b87bea506a8f1cd038285ad0180d78f73c78b66b7872292ad228cab14be9b09a7f5068feb038da70194000601bf01e11ec5230bad06001a01bf018e01020000118102000bb329ef09861ef4a4f9af8712c5e2fc82d108b6feb8afdf0697a0fed69b02e7d4e88ff501d7e68ba3937184db9ecd33b0d882a31eea81ce950aa3ab9a87098df7eab3089781c9bf0384d2ce9102dd80c39501e997fbd70195c9af894ddda99d23aab5d31599b9e50b8daabb06ac9d930383d1b301819b9174849566ed9922a4b3228cab14c98509aceb068feb038ef90199000501bf0138ff1ec5230bb307001901bf0111800102000010e702000bbf29fb09861f94ea84a3e312d9a682c8d508bfeeafdb9b069de280edc702eacfbac98901d9c9a3929f71fbdbc6c133e6e3e5ef1f8abbf0a90aae93fae30997c3a6bf089fcfebfb0387ebe29502dfeff9a901eb8dbaf30196e6eaed4eaf93d123cfcedf15afe2b90b9982e706b2f49f0386e9bf0182a39574fea967d9bd22c8bf228cab14ded909b6d7068feb03929d019a000601e801bb1ec5230bbf06001a01e801e60102000012100218230d0f040430010c010a010110000000090907050a0e16181a30031202020e28000701c301010700810000000bc92a8509861faff8f8858512e9c8c8838308c7a0fdea8d06a39898818102ed8affa3af01db86ccaee972def192b73493edce991fa5c1e28f0ab795f685099fc298c908a6e6b3ad038ac0ddc302e2a2918f01ecda84f56bcbeafb46ed9d8323eecea913a9b6bb0a8fcda5058fe6cf02da9897018394c368b3db22e6c9228cab14f0df09bef1068feb0394fb01d5e36ffd39ed1ec5220bc90bab0a970983038101e701a5694d372321150f0b070503011310d1010101bc00170101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1439,1,true⟩],1639,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2027 0x110a04021506063f0341010401020e000000060e1a0303151815021207180c06030201011225000a05e5010cf92ba9098609bfa48fd1e906fb9abed5cd03958c859ba301f3879cdd957fa8adc38b39efb7cd8522dcbafb830bc9bea9810aa19babf509a58d829d03b5deb9a7038caf80df0286d2a2b10193c2f68d4fa3809327e5d6d515cfaecb0ba9c99505d7d5c364000501b00191c4a774e7eb26f7f921e89f17aeaf0f000701b001c58b02000601b001dd21dd200cf906001a01b001cb0101000001070081000cff2baf098609c3d7b2898f06feb7c6ed8b0396c7e6838501f3f7f0b5837fe3aed8dd3a8aa0ee9322ecc6f5a50bceecfcb70aa5fc80a309a9b493bb03b7a9aae1038de6dbe90287cc808777e8aec959000501b001d4808103000901b00195a48d03000601b00187e1759dfd2789ff21e89f17b9990e000701b001c6dd02000501b00140fb21dd200cff07001a01b001c301000505dc01bf02000d832bb3098609c6cef3d8d30780caf6fcdf0397c4fbf2f101f4c2fdc4f701808ada91e93a9c91d9c722f7a49c910bd2b6dedb0aa991e39709aca3c9cf03b8b0cbdd038ee198c502889d93eb788da0a553000501b001dfcbfd03000901b00196efd903000601b001b4dd75c28927968321e89f17c0b50e000701b001c7e902000601b0018f21dd200d8306001a01b001be010200000ebd02000d852bb5098609c88ad4c0b50781d4cf84c9039883c6eae701f4e8c48cf101809eafeeaf3aa58a8fa122fcd2efc70bd49bcfed0aaadcd4d109addba4d903b8f49c9b038f9eb6f30288c5dddd789fd99344ec83f525e5b1fb61000901d50197d5bf03000501d50192cb9b75d48f279c8521e89f17c4830f000701d501c8af02000501d501419921dd200d8507001a01d501bc010200001e090f1402020a5d0f0101010c00000004090f20100c0c2b050402060c010e0025000a0bee019d2bcd098609d9d7de9dcd078ec8efe2c1039df2ca89ef01f8ab92eca901828ab4c4f73b90af93d923bd82d8cf0be9d69dc50abddfa68909bef7e9d103bf9fe2830394fda39b028cacd4b579fd83bb4f000501a701aaf9e303000901a701a19b8703000501a70194d98377acd727e49d21e89f17efab0f000701a701cef702000601a7019121dd200d9d06001a01a7019f01000607e401a12bd109860790dc9ff295039eefdff9db01f8f69ffc9d0182b1dffe833ba29fff8d23c7dfffbb0bed9fffe90ac0f588fd09c1e79fe503c0a782ff0395f7dff7028cfde8997aa1f59749000501aa01b6c5df03000901aa01a2e6d303000601aa0185ff77d0e327f0a121e89f17f6c70e000801aa018301000601aa01a521dd1f0da106001a01aa019b01000502d1019902000da32bd309860791e5f7f9ff039faeaaf1d101f99be6c4970182c5b5dac93bab98b4e723cd8ed2f10bef84f0fb0ac2bffab709c39efaef03c0ead3bd0396b4fea5028da6b28b7ab4ae854d000501a701bcabdd03000901a701a3ccb903000501a701959cbd77e2e927f6a321e89f17fa950f000701a701d0c902000601a701af21dd1f0da306001a01a7019801000603f501ad2bdd0986079796b0a19103a1e7a1c99f01fad7c7abf90183a7e2a9a73bd7f2c1a923e7f7f3ff0bf7fda6d50acab6b1d909cab5c2a103c3bce5f30398e7968b01f5a4a6ed7b90caab44ec83f526d9a9d312e3a3fd09eaeea305a7c9b702d7a9db01968cf378bd872894ad21e89f188c9b71000701a701d3a702000501a70142e121dd1f0dad07001a01a7018d010100000e8102000db92be90986079dd0c0d08d03a4dee398e301fcb8eedbd501849de4d4cb3c8dc583c524888fe8c30c82dacdc10ad3f7dab53b000601a701c6d2c8e704000701a701b7b2fb03000901a701e69ff303000a01a701bbb5019793e70188ef9f5bedc528b8b918a1ef13000701a701d6cb02000601a7019d21dd1e0db906001901a7010e80010200000dff02000dbb2beb0986079eda98d7f703a59dae90d901fcdeb5a3cf0184b1bab1913c96bdb99f248dbebbf90c84bfbed30ad5c2cbef3c0006019e01c79699a5040006019e01b0d1d2a1040009019e01e9f889030009019e01c5feef0197aaa5018983cd5bedc528bebb18a5bd140007019e01d791020006019e01a721dd1e0dbb06001a019e01fe01020000000dc52bf5098603a7d6a4e8a701fe9a968bb1018593e6ffef3cc397c5e124a8a7dd870c8db7f4ad0addb98391320006019801c9e8abdb040006019801b1d4eedf04000801980118fcb0f7040009019801c8d09101989adb0189e9b35bedc528dcc518b7c3140007019801d9ef02000501980143d921dd1d0dc507001a019801f3010006019801cd2bfd098601ffb0b0ab990185e2bdf2873ce6f99cc924bde2aadf0c94cbb8f50ae3e4c8f9250006019201cbf6edd3040006019201b2bdebf70400090192018b91cf030009019201caddf90198f4d3018abaeb5bedc528f4cd18c5fb140007019201dc870200060192018121dd1c0dcd06001a019201eb01010000000dd32c83098601869dbf87d93d81e2bdd724cdeea5810c99fa8cab0ae8c59da70888d4badb03cdc1df8d02d89c93c901b38cc9e95df0b3f13196a7af19969a910db4d0c706a18bff03cca8a70199b88d018af7f55bedc52986d318d0e50d8fd306e1d303ddd901ec8b7bd5449f21dd1b0dd30b9f0a970983038101e701a5694d372321150f0b07050301130de501010000060106020101010a0f48183c060401011503471a140000002301051101012404081201010101014702011201c200090d010ddf02010400330101000100
      (by decide) ⟨819, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1303component_02Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1439,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block15 (.nil))
      29 2394 0x604c101972ac7098620e0bef2ae8f13d3bfab828908f7b487f5a706c6bfe3d68302fd91ada78d01e4d79b97bb77e4c58ca536b9ab85cb20d5cd83ad0af1ef818f09d3c5f4db08dee393b3039becd1c902f4f6b19101f78dfddf56000601ce01caf09d25b8b5fb14abd8e50ad3ebbb05acd0ed13000501ce0188f6c972b8c924d19721e89f15fdc10f000701ce01aaa502000501ce013cf31ec5220c9707001a01ce01d901010000080a051924123d0504150a1000070688010fcd02000c9f2acf098620f680d3cad713e0b3cbe08108fda38b94af06cae6c3f5ab02ff8bd986e501e5edb5b7a378b39bfebd36dd8cdcb320eb87d1850af982c5d709d9f1bac308e4c1ffdb039dfb93c102f6ebaac901f8b0a5a75b000501b6014afbeef525d181e314b986fd0adaeba305b092c514000601b601d0c172b8c924e99f21e89f168bf90e000701b601acbd02000601b6019b1ec5220c9f06001a01b601cc0100050aa801c702000ca32ad3098613e6eddc8efd09809acce3f306ccf9f484ff038088eef6d101e6b8c2c79778dac7b7c936eefdc7e720f5e4f7f10afccca7fb09dd879db708e7b1b5ef039f82b4bd02f7e5e7a501f981b98b54000601b70194aea125dda7d714bfde890adeab9705b1f3b113000501b70189fdbd72b8c924f5a321e89f1693950f000701b701adc902000601b701af1ec5210ca306001a01b701c601020300070396010cab2adb098613f3e1fcecf5098689d082fb06d1a0d4a4a70382839ad6a901e7cedce6ff79a99ea9e13792df9ecf218b9fc5c90b83dfecc309e3b2e39f08ed90a29703a190f6b502f9dae0dd01faa3e0d351000601b301c5acf925f5f3bf14cd8ca10ae5aaff05b5b58913000501b3018ad7b572b8c9258dab21e89f16a1cd0f000701b301afe102000601b301d71ec5210cab06001a01b301b90100060db301af2adf098613fa9c8d9bf109898191d2bf06d3b484b3fb038380b0c69501e899e9f6f379d0c9e2ed37a4d08a832195fcecb50b87a9cee709e6c8c69308efffd8ab03a29897b102fad59db901faf4f4b750000501e5014bddeca5268299b314d3e3ad0ae8eaf305b795f514000501e5018b84b172b8c92599af21e89f16a8e90f000701e501b0ed02000501e5013deb1ec5210caf07001a01e501b301010000641301080e02182f011814040c010109010112000000240a0e162a03040d0c1a010312010e2a000501010604a2010000000cbd2aed09861490e7c6c0a30993a3b7a8ed06daf7eceae10386b6bd8dcf01eaa0d7eec97adaa1ead737e39b81f921bbc3b4af0b93ebe6e509f1d4e0a908fa85d5f103a5f1cae302fe81f1fb01fd90f9d554000601b601b3c9ff26ad9e8914eb94970af58ac905bda8ef13000601b601a1e372b8c925c3bd21e89f16c28b0e000701b601b4d702000601b601b121dd210cbd06001a01b6019d010100000f9902000cc12af109861497a1d6ef9f09969af8f8b106dd8b9cfab50387b3d2fdbb01eaebe4febd7b81cda3e337f58bedad21c6a0db9b0b97b5c98909f4eac39d08fcf58c8503a6f8ebdf02fefcaed701fde28db95a000601b301cc89ab26b9c3fd14f1eba30af8cabd05bf89db13000501b3018ccedf72b8c925cfc121e89f16c9a70f000701b301b5e302000601b301c521dd210cc106001a01b3019801000605d901c72af7098614a0f8efb5d9099ace9bafd706e0a8a591f30388efb3e59d01ebdcb8d6ab7bbcceb9b5388ff58ebb21d6acd5bd0b9ce49cbf09f9cb97cb09819c9da303a8c3dd990380b489e101fedbeb8f50000601ba01f0e8ad26cbfceb14fbedf50afdeaab05c1dafd13000601ba01929972b8c925e1c721e89f16d4910e000801ba01b501000601ba01e321dd210cc706001a01ba018f01010000010700810f8d02000cc92af9098614a495f7cd97099c89fc97b906e1b1fd99dd0389adfedd9301ec81ff9ea57bd0a495fb3898edc49521dbdba8f30b9ec98dd109fb9689850982d3f8ad03a987add70380f1a88f01ff84b5815e000501b6014cfd888326d28fe514ff99bb0affcaa505c2cbb314000601b601a8d772b8c925e7c921e89f16d7df0e000701b601b7fb02000501b6013eed21dd210cc907001a01b6018c010200000f8702000ccd2afd098614aad087fc93099f81bde6fd06e3c5ada9b1038aab94ccff01eccd8cae997bf7cfcf8738aadeafc921e6b8cfdf0ba292eff509feabebf90985c3aec103aa8eced30381ebe4eb01ffd5c8e55a000601b60195c7af26deb5d91585f0c70b838a9905c4ac9f13000501b6018dd5d372b8c925f3cd21e89f16defb0f000701b601b98702000601b6018121dd210ccd06001901b6010f86010200000eff02000cd32b83098614b4a7a0c2cd09a3b4e09ea306e6e2b5c0ef038be6f5b4e101edbde086877cb2d0e4d938c5c7d0d721f6c4ca810ba7c1c3ab0a838cc0a70989eabfdf03abd9c08d0383a3bff50280cfa6bb5b000601b301baa6b126f0eec7158ff3990b88aa8705c6fdc113000601b301998d72b8c92685d321e89f16e9e50e000701b301bad902000601b3019f21dd210cd306001a01b301fe01020000000cd52b85098614b7c4a8da8b09a4f0c1868506e7ec8dc8d9038ca5c0acd701ede3a6ce817cc6a6c19f38cec086b121fbf39db70ba9a6b4bd0a84d7b1e1098ba29ae903ac9d90cb0383e0dea30280f7f0ad57000601d901c6c68726f781c115939edf0b8a8a8105c7edf713000601d901afcb72b8c9268bd521e89f16edb30e000701d901bb9f02000601d901a921dd210cd506001a01d901fb010100000203180908051a0f04020219180c09041000000024180b25080b35190822000a02ed010cdb2b8b098614c19bc1a0c509a9a3e3bdab06eb8995e097038de1a194b901eed3faa5ef7d81a7d6f138e9a9a7bf228bff97d90baed587f30a89b8868f098fc9ac8703ade88285038598b9ad0281f1ce8351000501b3014deba5892789baaf159da1b10b8fa9ef05cabf9914000501b3018ef38572d991269ddb21e89f16f89d0f000701b301bcf102000601b301c721dd210cdb06001a01b301f301000501b3010ce52b95098614d1acea95fb09b0cec7c49506f0b9ce87a903909a97ec8701f08fdb8dd17de3d4a5cf399683b48122a6e8b8e70bb7cdbdcd0a91aebdb10996dff3b903b0ba94bb0387cad1930283bcbfbd0193c2f68d4ea8c3b727a8999115adfb8f0b9889d105cef1a702d7a9db018fe3bb73b3af26bbe521e89f178aa30d8fd306e1d303bfcf01ec8b7bd53ff921dd210ce50b9f0a970983038101e701a5694d372321150f0b07050301130ee5010101b000350101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1439,1,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block16 (.nil))
      28 2474 0x119d02000bb329e309861ed3c8f3898b12b29291ebed08ae889fb1830690dbb0cecf02e4d88abb8101d681d389e7708d86f8f932faa688b71ec9b0b8a10a98bae88b0984a5cc87089781c9bf0381b799ad02dd80c39501e7a18f9b0195c9af894d8b8589238582a7158381b10b81c9ef06ac9d930380b787018092ad74849566ed9922a4b321e89f14c98509aceb068feb038ef90194000501bc0138ff1ec5230bb307001a01bc019c010203000802f401bf29ef09861ef3ebc4f3f712c5c0c2f8e108b6eee49fcf069795c0fdcb02e7cfcc8ac501d7e2fab9c3718389a49d33aff8cad31ee9c8ace50aa3988ef7098de6f4e3089fcfebfb0384ccfca102dfeff9a901e994cac769fddc8946affed523a9f4831398dcdd0a86edc30585fea56e000501b8018199a167d9bd22c8bf21e89f14ded909b6d7068feb03929d18000601b801bb1ec5220bbf06001901b801118102000512ae010bc929f909861f8edddeb7d112d5d1ebee9708be99c8a6b9069cc5f9a4dd02ea88c2e29301d99edba1a571e5b5f2fb33dcd2d7951f84b1cdf30aac90c4d10995ddac8508a6e6b3ad03879f8ed702e2a2918f01eadfbc816ad9f8af46ed9d8323c8d2e513a9b6bb0a8fcda5058ab0b36f000601bc0189d768b3db22e6c921e89f14f0df09bef1068feb0394fb17000601bc01ed1ec5220bc906001a01bc01eb01000a03a001cb29fb09861f948e96dee312d8eef485d508bfd5a98e9b069dcfd1acc702eac78dda8901d9c4a1e99f71f98bcfc133e5cb8cef1f89e0a1a90aadf5b5e30997a89dbf08a89e8eb70387e2df9502e2dfafbd01eb8885f36aecb19d46f9bcd923cee5df13ace2810a91ad9f058ba0e96e000601e401a09568c5e122eccb21e89f14f4ad09c0c3068feb0395c117000501e40139f71ec5220bcb07001a01e401e7010100000302011818210c0318150a08030103010101120000000110411c0a230311010302020c28000b03a001cf29ff09861f9eef87ad8712dfa984b4d108c2cceadddf069fe381bc9b02ebc4a3c9f501da8faef99372a0b788cd33f7bbf8a31f94bdc8950ab1bf9887099abe80b308ab8dc4cb0388ea809102e3d9ec9901ebd999d76b91a2f94791fc8523db8bd313b3b98d0a94ed93058d81d56e000601bc01cd9168e9ed22f8cf21e89f14fbc909c3e7068feb0396cd17000601bc018b1ec5220bcf06001a01bc01df0101000001070081000bd12a8109861fa49fbfd49912e2c68ccc8f08c488cbc5c106a0ecd9c48502ec82eec1eb01dab4f5c18d72b48ce5933480b4adfd1f99ec9bcb0ab3a48999099c88f1ed08acc59fd50389add0cf02e4978ac701ec81e3c96ba3dbe7479e9bdb23e19ecd13b6e4d30a96cd8d058df28b79000501e40182e3cf68fbf322fed121e89f14ff9709c5b9068feb03979318000601e401951ec5220bd106001a01e401db010100000d0b390502542001010230020a0705011000000030021706110218160114010201020e28000a0bf5010bd52a8509861faf80b0a2bd12e9809cfb8b08c7808d958506a38089d3d902ed8084b1d701db8082d18172dbb89e9f3492a599b11fa4c9c2b70ab6edebbd099f9ed4e108afb4d5e9038ab4f1cb02e591c7a301ecd2f7ad6bc8cdc347b6db8723edc4c113bdbbdf0a9a8d81058fd2f76f000601bc0190cb699fff238ad521e89f1586b309c8dd068feb03989f17000601bc01a91ec5220bd506001a01bc01d301000502f501c702000bdb2a8b09861fbf91d997f312f2d7b5c1c508cbb3afccab06a69d91eb9702eebbe599b901dbf0d6a8ef7396b9b3f134ad8ebabf1fb4d5bcd90abc9cbef309a3ffa98f08b3dbe787038bffe38502e6c9a2ad01edccd5835a000501b90147dbba8923fffdaf13c7beb10a9facef0592a49914000501b90183d48569d691239cdb21e89f15919d09cdd3068feb0399f118000501b9013ac71ec5220bdb07001a01b901c601000507c1010be72a9709861fdfb4ab82df138685e6ceb908d499f4baf706acd7a29a9302f1b3a6e8fd01ddd1fdd8cb748cbbdf9534e2e0fcdb1fd4edb19d0ac6f9e5df09adc0d1eb08bcaa89c3038f95c5f902e9b8d8c101efc090af57000601bc01a4f88d24a4ef8b13dbc3d50aa9eccb0597c6dd13000501bc0184daf96ac2b523c0e721e89f15a6f109d7bf068feb039d9518000601bc01831ec5220be706001a01bc01af01010000109902000bf32aa309861fffd6fcedcb1399b497dbad08dd80b9a9c306b391b2c98f02f4aae8b8c101dfb3a588a77582be8ab93598b3bef71ff585a5e10ad1d78ccb09b781fac708c4f8abff0392aba8ed02eca88ed501f1b3cbdb60000501bc0148eeb69124c9e0e713efc8f90ab4aca7059ce9a114000504cc0185e1ed6baed923e4f321e89f15bcc509e1ab068feb03a0b918000601bc01bf1ec5220bf306001a01bc019801020000108b02000bfb2aab0986209598de8a9313a6a8b8b9a508e2efbcc8cb06b7b892e8b702f6a594989901e0c9bfa88f75d194fcd135bc9595df208abff3b90ad8ead19309bdadc0af08cad798a70394b9eae502ee9d888d01f2d5f3a360000601bc019fb4e924e2accf13fcf7910abbac8f05a0aaf902eda3a70186bbe572b8c923fcfb21e89f15cafd27000701bc01a2d101d5e36ffd3be71ec5220bfb0e001901bc01108a010200000ff502000c872ab7098620b5bbaff4ff13b9d6e9c69908ebd681b79706bdf2a397b302f99cd5e7dd01e2aae6d7eb76c797a7f535f1e7d7fb20aad7e7fd0ae3c7f7ff09c6eee98b08d3a5bae30397cfcdd902f18cbea101f4c9aecf61000501d40149e8f2ed25879eab1490fcb50ac5ebeb05a5cdbd02f091e30187c2d972b8c924a18721e89f15e0d128000701d401a5f502000601d401a31ec5220c8706001a01d401f401020000051003140417170e05040101011c0f1e1016000702fa010feb02000c8d2abd098620c5ccd8eab513c3ae828cd308f089a3eebd06c18fabaef102fad8b6cfbf01e39bbaafd9778298bdc7368cd0f98920bae3e29f0ae8f6cbb509cbcfbdb908d7cccc8103999abf9302f2c499ab01f5c38ca55b000601b9018dd1ef2599d799149aff870acb8bd905a89edf13000601b901869372b8c924b38d21e89f15ebbb0e000701b901a7c702000601b901c11ec5220c8d06001a01b901ea01020000000c912ac1098620d0adc9b8d913c9e892bbcf08f380e5be8106c3a2dbbec502fbd5ccbfab01e3e6c7bfcd77a9c3f6d3369ec1e4bd20c5c1898b0aecc0add909cee5a0ad08dabc8295039aa1e08f02f3bed68701f694a0890193c2f68d4aa6919b25a5fd8d14a1d6930acecbcd05a9ffcb02d7a9db0188b38f72b8c924bf9121e89f15f2d70d8fd306e1d303a8d301ec8b7bd53cd51ec5220c910b9f0a970983038101e701a5694d372321150f0b07050301130fe3010101bc00350101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1439,2,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 198 0xf890200050601ff0100050601fd0100052001f50221011a07030a041818320702060201010202121500051e01e70100051e01cd020d091b1107080e0215032d020a040408101300052801c50100050601c10100050601bf0100051c01a1020402012c1c1105012702080c010c0e050200000e9d17000506019b01000506018f020100000e830700050601ff0100050601f50100050601ed0100050601e7020100000de10239080501150f2c0d01010119210303020301010101011605022100430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1439,2,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block18 (.nil))
      36 213 0x10dd0200051e01d502220e0601181602020118041402100403100502000010c91900050601b101000506019b02010000108d0700050601f70100052301ed021333170e0602040101012d030e030501010112050feb1800052701e50100050601db0100052101cf021d37170c03010202021b10100702070110050fcd020300000fc91c00050601bb0100050601b50100051c019f020b060b221021031c140d060203010e050200000f99170005060191020100000f8f02030201011f26035f140103010c24091010050f8d02031e00470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1439,1,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 203 0xf89020100000f810800050601fd0100051a01f5020701233a0316021509030c040c0f00051c01e70100053101cd020503010403237d4b0509080204020e1100053901c7021e0a20201f29100502020a050ec5020300000ec11600050601bf0100051e01a10201020406012f1702600a080a2b0a0f0110050200000e9d19000506019b01000506018f010005060183020100000e810700050601f50100050601ed0100050601e7020100000de1020d0101010130740c080502190d0b031203011205021d00430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1439,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block20 (.nil))
      36 243 0x10dd0200051e01d5021f0d050618190d0404023a0103030108100502000010c91900050601b3010005060105019f01108d0200050601f70100052301ed021a02230a03290601270b040704030201010112050feb1800051d01e70100053801dd02401068040d1f0e09010d010b0c050fdb1200051b01cf0212080a2612061107181005020102160110050fcd020300000fc91c00050601bb0100050601b50100052c01a1020d080a170101a008180b0e0a050f9f020c050318181701781c1105070e020e050400000f9b270005060191020100000f8f02071a351301010a0f0227010503010e050f8d02031c00470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1439,1,false⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block17 (.cons rankEight1155Head1303component_02Block19 (.nil)))
      17 611 0x11bb0200050601b10100050601ad01000506019f0201000011830700050601ef0100050601e90201000010e10214030329060d0c0a0d01291408040e050219001001010e04c60111b902000ba729d709861eb3a6a19e9f129ee3e0def908a5a1dac2b7068aa1a09fd302e1e0c8ebbd01d4a0abda8b6f9784cdd532c4d3c69b1ea998c3dd0a8dddc19f08fae4a3ab088eb3a78302fea1b6b902da918d8101e5add3ef0194abf3a54cb9f1a522e090cb14ecf0ad0af5fdf306a5c68702fda2ab7f8bb9738a816680f52280a721e89f14b3b109a2ff068feb038bd50193000601be01c31ec5230ba706001a01be01b801000501be01af02000bab29db09861ebe8791ecc312a59df18df508a8999c91fb068cb4d0afa702e2dddedba901d4ebb8e9ff6fbeb086e132d6c4b1cf1eb3f5eac90a91a7a3c308fdfa869f0891a2dd9702ffa8d7b502db8bc9dd01e5fee7d30194e0b1f14cd4f7f122ecb6bf14f4a0d90af9ecc706a7e38b02fea99f7fb8b573b2dd66a581228cab21e89f14bacd09a6a3068feb038ce10192000601be01d71ec5230bab06001a01be01ae0102000011ab02000bad29dd09861ec3b7ca93d512a8baf9a5b308a9d4fcf9dd068dbea8b79102e39ca9d39f01d590ffb1f96fd285e3a732dfbce7a91eb9a4bdff0a938c94d508ffc4f7d90892dab8a102ffeca7f302dbc8e88b01e6a7b1c50194fad1974ce2bb9722f2c9b914f7f8ef0afbe3f106a8f1cd02feecd97fcef373c78b66b7872292ad21e89f14be9b09a7f5068feb038da701d5e36ffd38e11ec5230bad0b9f0a970983038101e701a5694d372321150f0b070503011311aa010201c1000d0101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block23 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,false⟩],1453,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,false⟩],1441,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons (rankEight1155Head1303component_02Block14 hcut01) (.cons rankEight1155Head1303component_02Block9 (.cons rankEight1155Head1303component_02Block11 (.cons rankEight1155Head1303component_02Block13 (.nil)))))
      16 124 0x119f02101a17012b020310081106010207010304010601141800055f019b01000b5f01f3020c020a261206581e2c04020a0c030e0510f102031600224c01119f02060b0401022d03240c1617030d04010102041205020000119902010000118d2200050601f10100050601dd0201000010d9020109001f0101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1303component_02Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1433,1,true⟩],1629,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2307 0xef102000ce52b8f098614c6ab90d89d09abcde4d6d306ece3daf2df038ec4cc9cf101ef8fc7aaf77da0c3ebe938f7c1dfc72294c186910bb1c0acdb0a8bfa89970996dff3b903aed3addd0387cad1930282b281eb55000501e1014ea8c3b727939bb715adfb8f0b9889d105cbf1d114000501e1018f96dd73b3af26bbe521d699178aa30f000701e101bfcf02000501e1013ff921cb210ce507001a01e101f0010200000201342403010102012b04040909031400050bba011303102528030518100503090508010210000b0ba6010cf92ba3098614e6bcc5fe9109ba9bc2dc9f06f7beecd4db0393b3ebc9b501f285c0c5d37ee4b48c8d39d0c69ce322c9f6f7d50bc3a7d2c70a9bdebcf309a58d829d03b3f4e9d1038caf80df0285c68c9751000601b401a3809327d0b89315cfaecb0ba9c99505d4d19513000501b40190f6d174e7eb26f7f921d69917aeaf0f000701b401c58b02000601b401dd21cb210cf906001a01b401d50100080cbb010ecf02000cff2ba9098609beccb8c4a906fada98b28d0394eee896e301f2f5d88dd57f9f95e2cb39eba195c522d9faa6c30bc8d3b7c10aa0bcccb509a9b493bb03b5beeee7038de6dbe90286bfa8f10192f4989b4fc7df9527e2e79515d9b19d0baee98305d7a18368000601ac01b9e7759dfd2789ff21d69917b9990e000701ac01c6dd02000501ac0140fb21cb200cff07001a01ac01ce01000602db01832bad098609c1c2b1df8506fcecb5c5d90395ebbb9fd701f3c0bd93817fc6ac9c9f39fd88bbb122e4d1f0b70bcc9ba5bd0aa3d0d6e109aca3c9cf03b6c5c7cb038ee198c502879091ad77cd93c34e000501af01cbb9ab03000901af0196efd903000601af01e6cb75c28927968321d69917c0b50e000701af01c7e902000601af018f21cb200d8306001a01af01c901000502dc01c702000d852baf098609c2fdaeacb306fdf5c48fbf0396a9e4e49101f3e5efd5d77fd9f7b9893a85fc8ea722e9fdd5b10bcdff9cbb0aa59adbf709addba4d903b788f3fd038f9eb6f30287b8c5cb77dfc2c544c7a4f325d19c9d5a000901ad0197d5bf03000501ad0191fcfd75d48f279c8521d69917c4830f000701ad01c8af02000501ad01419921cb200d8507001a01ad01c6010006048d019d2bc7098609d4c185ccdb078ae2f38587039c95d799c901f7a6cdf5df0181c4fe93813af0e7f1af23aa8b90e90be3aeb0a30ab89399ff09bef7e9d103bdb188d50394fda39b028b9db8b379bbf6dd4f000501b00196bef503000901b001a19b8703000601b00189d577acd727e49d21d69917efab0e000701b001cef702000601b0019121cb200d9d06001a01b001a9010100000ea502000da12bcb098609d7b6fee7b7078cf59098d3039d92aaa2bd01f7f1b2fb8b0181ec94ccd53b82cf979b23b4e2dadd0be6f69e9f0abba7a4ab09c1e79fe503beb7e1b90395f7dff7028beea0ef79e0d4e159000501b001a284d903000901b001a2e6d303000601b001b6b977d0e327f0a121d69917f6c70e000801b0018301000601b001a521cb200da106001a01b001a4010200000ea302000da32bcd098609d8f1fbb4e5078dfe9ee2b9039dd0d3e6f701f896e5bde10181ffdfe9bf3b8bc2ea9123ba8ebfd70be8da959d0abcf1a9c109c39efaef03befb8deb0396b4fea5028c96d58d79f383e359000501a701a7e7cb03000901a701a3ccb903000501a70194cceb77e2e927f6a321d69917fa950f000701a701d0c902000601a701af21cb200da306001a01a701a20100050995010dad2bd709860793abe7d3b703a088a3bd9901f9d1e28b8f0182e1d7f9d13bb88588df23d4e9b8b90bf1cde8930ac4e3c3af09cab5c2a103c1cbebe50398e7968b01f5a4a6ed7aceeeed44c7a4f326c4d68512d9a1ab09e5ceb505a7c9b702d5f2bd0195bce578bd872894ad21d699188c9b72000701d401d3a702000501d40142e121cb1f0dad07001a01d4019701010000022b0618050a040101010112220902010406120000001c1a1812060c04011f1c080301030501102c000a07c5010db92be309860799e2bf8e9b03a2fe9cd7f501fbb2919b930183d79ba6cd3bedbafaa323f4f096950bfca5b2870ace9fe2b332000601a401c4dff69104000701a401b7b2fb03000901a401d981e503000901a401c3c9b30196c3910188ef9f5bedc528b8b918a1ef14000701a401d6cb02000601a4019d21cb1e0db906001a01a4018901010000000dbb2be50986079aebcdd88103a3bcc69caf01fbd7c3dde90183eae6c3b73bf6aecd9923fa9bfb8f0bfe89a9850acfe9e7c938000601a501c5a3a2c304000601a501b0d1d2a104000901a501dcd7ff03000901a501c48cc90196d9c3018983cd5bedc528bebb18a5bd14000701a501d79102000601a501a721cb1e0dbb06001901a5010e8701010000010700810dfd02000dc52bef098603a5f495f2d101fd92c0ab970184ccded3c93ca2f0ebe72494f6f3f10c86fcfbfb0ad7dc81b73a000601a101c7f480bd04000601a101b1d4eedf04000901a101ef878103000901a101c6dcb70197c9bd0189e9b35bedc528dcc518b7c314000701a101d9ef02000501a10143d921cb1d0dc507001a01a101fc01000501a101f502000dcd2bf7098603a7edbc84b901fea88ab5ef01859b8bc6f13cc6bfb7bf24aaa687d90c8e8cd7f30ade84968f2f0006019b01ca81b285040006019b01b2bdebf7040008019b0118fddfe9040009019b01c8e98f0198a385018abaeb5bedc528f4cd18c5fb140007019b01dc87020006019b018121cb1d0dcd06001a019b01f4010005019b01ef02000dd32bfd098601ff98a1fdf10185d5ed9daf3ce19ab0a124baa9b6c70c93b8bced0ae2e2a5d1290006019501cbcbb79b0400070195018cc9e903000901950188e2b7030009019501cab2d10198e69b018af7f55bedc52986d318d0e5140007019501ddd90200060195019f21cb1c0dd306001a019501ee010200000de902000dd92c830986018690cef3ed3cfbf5a98324caace5b50c98e4a1e70ae7c0b5930884ada9bd03cd95bcb102d6e4b8bf01b3dba7db5dbea6d730fc88891993e5850dadbcb1069de0b903cbfc930199a9b1018bb4ff5bedc52998d918dbcf0d8fd306de8503dfab01eb8d7b9344bd21cb1b0dd90b990a970983038101e701a5694d372321150f0b07050301130de80102019800370101000100
      (by decide) ⟨814, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1433,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block24 (.nil))
      34 2823 0x109702000bfb2aa50986208483afd9c5139c828382c308de9898d2cd06b480d6abc102f4ddb2f0ef01dfd1d1dda97592b0f3f7359fd0b4d91ff9b09fcf0ad3908ac509b8a5f78908cad798a70392e1fd8302ee9d888d01f1d4b1b55b000601b9019fb4e924cedce913fcf7910abbac8f059dc48f02eda3a70185f48371fbbf23fcfb21d69915cafd27000701b901a2d102000501b9013be71ec5220bfb07001a01b90196010006038701872ab1098620a494e4ffb913afa689b2ef08e6fa84a2e106bab7ade6a502f7d3ac8bcb01e1b280edad7687f4a0f335d586a69d2099b6fdab0adde7d4b909c1e2968d08d3a5bae30395f687af02f18cbea101f3c6eae956000501ce0149e8f2ed24f3baed1490fcb50ac5ebeb05a2e3eb14000501ce0186faaf71fbbf24a18721d69915e0d10f000701ce01a5f502000601ce01a31ec5220c8706001901ce011081010100000804631c070804070c070a11000715b9010ff702000c8d2ab7098620b49dbfd2b313b8f88ccb8508ebaafa8aeb06bdd2d9c3d702f98ea8d8f901e2a298b5af76c2d5f7b135efe19eff20a9baac990ae393b9b309c6c0a5cf08d7cccc810397c08cc502f2c499ab01f4c087c35b000601b9018dd1ef2585e9ef149aff870acb8bd905a5b3d913000601b901bdc571fbbf24b38d21d69915ebbb0e000701b901a7c702000601b901c11ec5220c8d06001a01b901f601000608d701912abb098620bef8d1b4af13bfaee485e908eea0f3a5c706bfe4f6d7a302fa8afbe1ed01e2ecfdbadb76e9ecb1853681c8c4eb20b491f68d0ae6dba7af09c9d4affb08dabc82950398c6e5a902f3bed68701f590efff56000601b901a6919b2592899b14a1d6930acecbcd05a793cd13000501b90187eaa971fbbf24bf9121d69915f2d70f000701b901a8d302000601b901d51ec5220c9106001a01b901ef01000608d101972ac1098620cf81ac87a913c980e79dff08f2d1e98dd106c380a2b4d502fbc5f8af9b01e3dd9582dd77a4ce87c3369ca3bdcd20c495a4fb0aec878ca909ceb2bfbd08dee393b3039a90eabf02f4f6b19101f68a8cd956000601bc01caf09d25a4b89d14abd8e50ad3ebbb05a9e3bb13000501bc0188adbf71fbbf24d19721d69915fdc10f000701bc01aaa502000501bc013cf31ec5220c9707001a01bc01e501000502f901d902000c9f2ac9098620e4b7cfcba113d5ee9693c708f8bddbc38906c7a4dcdbed02fdbf9ec18301e4f2df8db577f2fafaeb36bff289a520d9c4b8e30af396e8a109d4dad49508e4c1ffdb039c9e9c8702f6ebaac901f7abddd15a000501bd014afbeef525bcf6f514b986fd0adaeba305ada3a314000601bd01878771fbbf24e99f21d699168bf90e000701bd01acbd02000601bd019b1ec5220c9f06001a01bd01d80102000001070081000ca32acd098620ef92e1ad9d13dca4edceab08fbb3d4dde506c9b6f9efb902febbf1c9f701e5bdc492e1789a91b4bf36d1d9af9120e49c82d70af6ded69d09d7eedec108e7b1b5ef039da4f4eb02f7e5e7a501f7fcc68d61000601b60194aea125c996a114bfde890adeab9705af839713000501b60189b3eb71fbbf24f5a321d6991693950f000701b601adc902000601b601af1ec5220ca306001a01b601d101000505d201c502000cab2ad5098613e9929cc3f309819fc7939d06cddbb496d10380b597dbdf01e6d38e9db978e8bea7e736f5a7fae920f9cb96bf0afdeeb29509de96f39908ed90a297039fb2a6b302f9dae0dd01f99e978554000601b601c5acf925e1d4f914cd8ca10ae5aaff05b2c2ff13000601b6018db371fbbf258dab21d69916a1cd0e000701b601afe102000601b601d721cb210cab06001a01b601c401000509ee01bf02000caf2ad9098613efc8f3fed7098495c0adf906cfedd1aa9d0381b1eae4d301e79df3a2e5798fd4e1bb37878fa0d52184a2e0b30b81b6a09109e1aafdc508efffd8ab03a0b8ff9702fad59db901f9eeffc154000501b3014bddeca525edf4a514d3e3ad0ae8eaf305b4a2f314000501b3018aba9771fbbf2599af21d69916a8e90f000701b301b0ed02000501b3013deb21cb210caf07001a01b301be010006049c01bd2ae70986148688a68cb5098eb2a8cbbb06d7adb7aee70384e68dc3e901e9a3d4f5bf7a98e3aba137c5b8e58f21a9d5a3890b8df1e18309ecb1a1df08fa85d5f103a490b5f502fe81f1fb01fc89ed9350000601b301b3c9ff2698e1ff14eb94970af58ac905bab2c913000501b3018bd6f571fbbf25c3bd21d69916c28b0f000701b301b4d702000601b301b121cb210cbd06001a01b301a9010006049c01c12aeb0986148cbefdc7990991a8a1e69706d9bfd4c2b30385e2e0ccdd01e9eeb9faeb7abff9e4f537d7a08afb21b4acecfd0b91b9ceff09efc5ac8b08fcf58c8503a5978ed902fefcaed701fcdad5cf50000601b601cc89ab26a581ab14f1eba30af8cabd05bc92bd13000601b60183d971fbbf25cfc121d69916c9a70e000701b601b5e302000601b601c521cb210cc106001a01b601a3010005049c019b02000cc72af1098614969180dfaf0995d997cea106dcdb809fe503879ddd9a8b01eaded1c2ed7afadbbbb337f1fb83dd21c4b09beb0b96e5b3f909f4a3bbcd09819c9da303a6e193ef0380b489e101fdd3f2a954000601b301f0e8ad26b7b0ad14fbedf50afdeaab05bee2ab13000601b301c6ef71fbbf25e1c721d69916d4910e000801b301b501000601b301e321cb210cc706001a01b3019a01000605d201c92af309861499acacbce1099794949bcf06dde48ee9cb0387dc86dec501eb848485c37b8ea6d89d37faeed6d321c9dc80e50b98c9aaf709f5edc0e30982d3f8ad03a7a4c0a10380f1a88f01fdfca6c750000501b3014cfd888326bdc08314ff99bb0affcaa505bfd2a514000501b3018cdda171fbbf25e7c921d69916d7df0f000701b301b7fb02000501b3013eed21cb210cc907001a01b3019701000505d2010ccd2af70986149fe383f7c5099a8a8db6ab06dff6abfd970388d8d9e7b901ebcee98aef7bb5bd91f1388cd5fcbf21d4b3cad90b9c9198f309f981cb8f0985c3aec103a8ab99850381ebe4eb01fecd8f8351000601b60195c7af26c9dfaf1585f0c70b838a9905c1b29913000601b6018a8571fbbf25f3cd21d69916defb0e000701b601b98702000601b6018121cb210ccd06001a01b60191010100000f8902000cd32afd098614a9b5878fdb099ebb839eb506e391d7dac9038a93d6b4e701ecbf80d2f17bf09ee8af38a7b0f5a121e4b6f9c70ba1bcfded09fddfdad10989eabfdf03a9f59e9b0383a3bff501ffc6abdd5a000601b601baa6b126dc8eb1158ff3990b88aa8705c4828713000601b601cd9b7290f92685d321d69916e9e50e000701b601bad902000601b6019f21cb210cd306001a01b60188010200000f8702000cd52aff098614acd0b2ed8d099ff5ffebe306e49ae6a4af038ad1fff9a101ece4b395c77c83ea859938b0a4c89721e9e2dec10ba3a0f4eb09ffa9dfe7098ba29ae903aab8cacd0383e0dea301ffeedffb5a000601b301c6c68726e29e8715939edf0b8a8a8105c4f28113000501b3018de3cd72a2ff268bd521d69916edb30f000701b301bb9f02000601b301a921cb210cd506001901b3010f8601020000000cdb2b85098614b6a2b685a309a4a6f5d3ed06e7b69281e1038c8cfcc6cf01edd4caddc97cbecbdbd738caffc0f921f9e68daf0ba8ccd9e50a8487efa9098fc9ac8703ac82cfe3038598b9ad0280e7fcd50192f4989b4deba58926f4cd89159da1b10b8fa9ef05c7c1ef02d5f2bd018ea6e372d991269ddb21d69916f89d0d8fd306de8503bcf101eb8d7b933fc721cb210cdb0b990a970983038101e701a5694d372321150f0b07050301130efd010101b700410101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1433,2,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 171 0xf9302000506018b020100000f870700050601ff0100050601f10100051801d70213090549024104030d0c0a0d00054001cf0100050601cb0100050601c90100050601ab0100050601a70100050601a5010005060199020100000e8b02130501070f03301103300407060c0e050200000e891d00052301ff020d06190c241201020205250416010101010212050dfd020300000df71e00050601ef020100000de902010900430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1433,2,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block26 (.nil))
      36 154 0x10eb021b02062a1f1715040909030318010e0510e90203000010e31b00050601d70100050601bf0100050601a70100050601055f0110830200052301f9020b040101232613020101171306010c03020812050ff7020300000ff11e00050601e70100050601db0100050601d30100050601c70100050601c10100050601ab0100050601a501000506019d020100000f9902010900470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1433,1,true⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block25 (.nil))
      27 2489 0x1405052b020201131c010c0c0b0c01191011000703a80111db02000b9f29c909861e8dd3978ca1128898a7bac7089affb4ec890682ddb7e8ed02deaabca48301d299bde2b56e8dacc5eb328688cea51e83d1fbe30a819ba9a108efd889950888d4badb02fac8838702d89c93c901e391ced10193c2f68d4bdb9a9b22b58bf514d387930ae8bacd06a18bff02f9ca957dee8772b8c965b8dd21e89f21d69914a4f9099cb7068feb0389bd0193000601be019b1ec5230b9f06001a01be01da01000504e901c702000ba729d109861ea389bad099129585d6b08f08a0eba7a1c1068781f2908502e0a3e2b5eb01d3af87ed8d6edbd9b99332a9d799fd1e99818fcb0a88ab859908f6809ded088eb3a78302fcd5b4cf02da918d8101e4b39fc90194abf3a54c918ac322cdcacd14e1dffb0af093e506a5c68702fbd6ed7ec7cf738a816680f52280a721d69914b3b109a2ff068feb038bd50192000601ed01c31ec5230ba706001a01ed01c60102000048030b080203200e0903080401020e0000000f110102010c0c090a040445180311030101122a000501010710ac0100000bab29d509861eade4ccb295129bbcadeaf308a3e1a0bc9d0689948fa3d102e1a0b5bedf01d3f9ecf2b96f82eff2e732bbbebfe91ea3d8d9bf0a8bf2f39508f994a8990891a2dd9702fddc8db302db8bc9dd01e58488850194e0b1f14cac82d722d9e9f914e98caf0af480b106a7e38b02fcdd997ef4b373b2dd66a581228cab21d69914bacd09a6a3068feb038ce10191000601be01d71ec5230bab06001a01be01bd0101000011b902000bad29d709861eb39295a393129ed7d9c8a508a59c9d89cb068a9d9dedb702e1dedf839901d49f9fb58f6f96bb8fd132c4b292df1ea984beb90a8dd6ea9308fadeadaf0892dab8a102fe9fb9e502dbc8e88b01e5acbca30194fad1974cb9bee122dff9cf14ece2c90af5f6d706a8f1cd02fda0af7f8ae573c78b66b7872292ad21d69914be9b09a7f5068feb038da70198000601be01e11ec5230bad06001a01be01b80102000011ab02000bb329dd09861ec39aeff68d12a8a9dce0bb08a9cd92f1d5068db8c9cae902e399dbd0c701d58fb6fd916fd19ce68f32df8d8bc11eb987eda70a9382cf8d08ffbcbcf1089781c9bf02ffe9befb02dd80c39501e6a5d8fd0195c9af894ce1f2ff22f2a8d114f7e5970afbd9c906ac9d9302fee9f17fcdfb74849566ed9922a4b321d69914c98509aceb068feb038ef90198000501b80138ff1ec5230bb307001a01b801aa01020000000bbf29e909861ee3aca59c8112bbcde390e708b2aefec1e90693efa185cd02e68fd4eba301d6efe68d9570c6e0938b3394c2fd851ed98ecb830a9dda99810988f8dbf5089fcfebfb0382fdc9a702dfeff9a901e89892b169c593ff46affed5239786d51398dcdd0a86edc30583a5c375000501b80180d4a767d9bd22c8bf21d69914ded909b6d7068feb03929d18000601b801bb1ec5220bbf06001901b801118f02000601b801c929f309861efe9091d0f712cbd6bde3e108b9d5edc4cf06999ce9f6cb02e8c7a4c1c501d8aae2dac371a8d8a39d33c1859bd31ef3e9c3e50aa6cdebf70990eaf5e308a6e6b3ad0385cea7a102e2a2918f01e9e297c76aa0ff8946ed9d8323b5d58313a9b6bb0a8fcda50587d5a56e000601b801c4a168b3db22e6c921d69914f0df09bef1068feb0394fb17000601b801ed1ec5220bc906001a01b801f90100050abc010bcb29f509861f83bddac1f512cef1e9c19308bb90ea91fd069aa5f8c0b102e985ce85ff01d8d0959d9971bca3c08733c9f8eec91ef995a8df0aa8b1e2f50992b4faf908a89e8eb7038691d3d302e2dfafbd01ea8acbe56ab3ae8b46f9bcd923bbe4d913ace2810a91ad9f0588c59f6f000501bb0181dad368c5e122eccb21d69914f4ad09c0c3068feb0395c118000501bb0139f71ec5220bcb07001a01bb01f50101000010ed02000bcf29f909861f8e98eca3f112d5a8c0fbf708be86e3acd9069cb895d3fd02ea82a18ef301d99afaa2c571e3b9f9db33dbe094b51f83ecf2d30aabf9d0f10995c985a508ab8dc4cb038798acb702e3d9ec9901eadbb4a16ad88c8f4791fc8523c8848513b3b98d0a94ed93058aa59378000601d80187b768e9ed22f8cf21d69914fbc909c3e7068feb0396cd17000601d8018b1ec5220bcf06001a01d801ec010200006e05050e0a140201011404110402011719130501141a000707b20110e902000bd129fb09861f93c6b594ef12d8c3ecd9a908bfc1dffa87069dc1a49de302eac0cad3ad01d9c0ace59b71f78596c533e4d3e7ab1f8998d7cd0aadddc7ef0997938abb08acc59fd50387dbd8e902e4978ac701eb83e8bf5b000601bc019e9bdb23ce93db13b6e4d30a96cd8d058b958d13000601bc019de968fbf322fed121d69914ff9709c5b9068feb03979317000601bc01951ec5220bd106001a01bc01e801000501bc01e102000bd529ff09861f9ea1c6f6eb12defac4948d08c2b7d994e3069fd3c1b1af02ebbd9ddca101da8b91eac7729e9bd09933f6bb8d971f93f0a1c10ab1a5b5eb099aa794e708afb4d5e90388e2b1cd02e591c7a301ebd4d0fb5a000601bc01b6db8723dab38713bdbbdf0a9a8d81058cf58113000501bc0182cacd699fff238ad521d6991586b309c8dd068feb03989f18000601bc01a91ec5220bd506001a01bc01e001000501bc01d502000bdb2a8509861faeaaa1c9e512e8ccc7aca308c6e8cefced06a2eeed8ee102ecf89aa9cf01dafba9b2c972d8fda6d734919685f91fa3f3d0af0ab6d19ae5099f85a4a908b3dbe787038aacb6e302e6c9a2ad01eccdedd55a000501bc0147dbba8923ece28913c7beb10a9facef058fc4ef14000501bc01838de369d691239cdb21d69915919d09cdd3068feb0399f118000501bc013ac71ec5220bdb07001a01bc01d40102000010bd02000be72a9109861fcebbd6efd912fbf0cddccf08cfcabacd8106a9a5c4c9c502efee93c4ab01dcdbd8c2cd73cec0d3d334c6cbf7bd1fc3faae8b0ac1a8e4d909a8c1c3ad08bcaa89c3038dc0c18f02e9b8d8c101eec0a78960000601bd01a4f88d2491c08d13dbc3d50aa9eccb0594e4cb02d5f2bd0184948f6ac2b523c0e721d69915a6f109d7bf068feb039d9501d5e36ffd3b831ec5220be73c001a01bd01bc0102000001070081000bf32a9d09861feecd8c95cd138f94d48cfb08d8aca69d9506afdc9c84a902f2e48cdf8701debc87d2d174c48480cf34fc81e9811fe4818be70acc80aecd09b1fde2b108c4f8abff0390d4cbbb02eca88ed501f0b2e0bd0192f4989b48eeb69124b69e9113efc8f90ab4aca7059a84a702ebaeff01859abb71fbbf23e4f321d69915bcc50d8fd306de8503a0b901eb8d7b933bbf1ec5220bf30b990a970983038101e701a5694d372321150f0b070503011310a5010101c000330101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1433,1,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 195 0xf9302000506018b020100000f890700050601ff0100050601f30100053901d702070a0608292c010101160316010a0b0201021400065701d1023101180b1a0406011503151308010e050ecf020300000ecb1a00050601c90100050601ab0100050601a70100050601a5010005060199020100000e8b02150404010101150714181103042e0b08070112050200000e892100051d01ff023a0c0c020131020a040503010c050dfd020300000df71800050601f1020100000de902010900430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1433,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block29 (.nil))
      36 177 0x10eb020302011815031761180a2006030e0503100510e90203000010e31d00050601d70100050601bf0100050601a7010005060105740110830200052101f9023d01185f13060a0e120404050108070210050ff71600052f01f30100050601e70100050601db0100052301d5022009201811010301010118180a060101030412050fd3020300000fc71e00050601c10100050601ab0100050601a501000506019d020100000f9902010900470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,false⟩,⟨1433,1,false⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block28 (.cons rankEight1155Head1303component_02Block27 (.cons rankEight1155Head1303component_02Block30 (.nil))))
      20 183 0x11dd026a0b3216030d330503020f01060111000f019001c1021c2f19070a1f1e070103020203010e0511bf020c090502061216022f0116021206090807011205042a000f7901930100050601fd0100050601f901002a790111dd0212030103030a022429041b240b020e0511db0203000011c91b00051c01bf02230a02011818111b040a0e250b010e0502000011bb1700050601ad0201000011910700050601fb0100050601f70201000010ef02010900250101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1303component_02Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1429,1,true⟩],1623,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2446 0xf8502000cdb2b81098614aefcaec8b709a0feacb89906e4fee4edbd038affb9bdb301ecffd5d8857c928eb49b38b6e3d1f521edd5b1930ba4c790b10a80bd8ae5098fc9ac8703aae9d8f7038598b9ad02808c9be155000501b3014deba58926e6d9c5159da1b10b8fa9ef05c5c31300060a9b018df3f772d991269ddb21ca9516f89d0f000701b301bcf102000601b301c721bf210cdb06001901b3010f8402000508ee010ce52b8b098614beffaaaf8909a8a2cdb8a706eaaab8e583038db699e88d01eeba8fbebb7cf3e3c5a538e395fccb2288a6e4ad0badb7cc8f0a88acbbdb0996dff3b903adb9bec90387cad1930281d5d8df51000501b6014ea8c3b727859cfb15adfb8f0b9889d105c9f1ed14000501b6018ee3c973b3af26bbe521ca95178aa30f000701b601bfcf02000501b6013ff921bf210ce507001a01b601f7010005068b01dd02000cf92b9f098614df85a1fcad09b6eb8fb8c306f581e0d48f0392a3dabdc101f1af838ba77eb78de7b939bbfad1f722bdc9cae10bbf98c3cb0a988b9dc709a58d829d03b2d989ed038caf80df0284e8d2db54000a01ca01c2a3e703000901ca01d2cea103000501ca0190c2ed74e7eb26f7f921ca9517aeaf0f000701ca01c58b02000601ca01dd21bf210cf906001a01ca01dc0102000005020e011b181812050114130603160101011218000701dc010ed502000cff2ba5098609bb9abcebe506f89bf9b5b90393de94a3f701f29ef2c8e17ef1dabebf39d6cc859122cdc79cd70bc4c2b49d0a9ce7d4c109a9b493bb03b4a2c6eb038de6dbe90285e1c48d4f000a01df01d4cca103000901df01d59d9703000601df0185eb759dfd2789ff21ca9517b9990e000701df01c6dd02000501df0140fb21bf200cff07001a01df01d4010200002301480b04030201030e0a1206070509030112000000050214011b06720a0e18180215020e2a00050101060bfc010000000d832ba9098609be8fb0b8d106faadb4cbd50394dabae89b01f2e9bcf1dd7f98e2f8c339e8acfccd22d89afdfb0bc888ffa90a9ffacebd09aca3c9cf03b5a8efbf038ee198c50286b28fd90192bfd9cf44aee5c727e0e79d5b000901ac01d6fcbb03000601ac01b2bf75c28927968321ca9517c0b50e000701ac01c7e902000601ac018f21bf200d8306001a01ac01cf010006048901852bab098609bfc9ea9f8706fbb69296e3039598ce8aad01f38ee2869b7faca795c539f19db8ab22ddc4eecd0bc9eca4ef0aa1c48bbb09addba4d903b5ec83e9038f9eb6f30286dab5bf77b4de9144aee5c725c3e38956000901b00197d5bf03000501b00191c8e975d48f279c8521ca9517c4830f000701b001c8af02000501b001419921bf200d8507001a01b001cd01000505b101b102000d9d2bc3098609d1879fec8f07889ef59c8b039b82b5a48501f6ce9ffc83018196d9f1dd3adbe38593239dbbb6a50bdf93e7b70ab4b5e7a309bef7e9d103bc91f7e10394fda39b028abdfb877990c3c953000501ad0188ed8103000901ad01a19b8703000501ad0193d4e177acd727e49d21ca9517efab0f000701ad01cef702000601ad019121bf200d9d06001a01ad01b001000606cf01a12bc7098609d3fc93b8fb078ab0b0b2a7039bfedbe8a901f798eaa4ff0181bde2abe13aedc3fccf23a88f97c90be2dab2c30ab7c8e19f09c1e79fe503bd98a0b50395f7dff7028b8ec6d379b594bd4f000501ad0194aed503000901ad01a2e6d303000601ad0181b577d0e327f0a121ca9517f6c70e000801ad018301000601ad01a521bf200da106001a01ad01ab01000601ad01a32bc9098609d5b6cd9fb1078bb98dfdb5039cbcef8abb01f7be8fb9bd0181d1a6c8e33af6b4b8ad23adb9889b0be4bdd8890ab9929e9d09c39efaef03bddbb4df0396b4fea5028bb6ecb979c7bcf74f000501a7019a8fbf03000901a701a3ccb903000501a7019497df77e2e927f6a321ca9517fa950f000701a701d0c902000601a701af21bf200da306001a01a701a901010000000dad2bd309860790e4e1f4fb039ef3cfb59501f8f8c99ff30182b2fbd9ed3ba2e6e38323c88abbb50bedae93e70ac181cf9309cab5c2a103c0ab9ab10398e7968b01f5a4a6ed7aa3879944aee5c726b6f3d112d2ca9f09e28ec105a7c9b702d4f8a9019587b178bd872894ad21ca95188c9b78000701a701d3a702000501a70142e121bf1f0dad07001a01a7019d010100000e9102000db92bdf098607979993b7cf03a1e8c3828101fad8a89ae70183a89587f93bd889c9b723e885dfa10bf881f58b0acababd873b000601a701c3be94ad04000701a701b7b2fb03000901a701d098b103000a01a701a88701968dad0188ef9f5bedc528b8b918a1ef13000701a701d6cb02000601a7019d21bf1e0db906001a01a70190010200000e8f02000dbb2be109860798a1f182dd03a2a6d6a49301fafdcdafa50183bbd9a4fb3be0fa859523edafcff30bf9e59ad10acc83fa853b0006019e01c481a8d7040006019e01b0d1d2a1040009019e01d3eda3030009019e01c2eb850196a3d7018983cd5bedc528bebb18a5bd140007019e01d791020006019e01a721bf1e0dbb06001a019e018e01000504f9010dc52beb098603a4ddb6ceed01fcb88795db01849daeb6853c8dacafeb248881838d0c82d5d6af0ad3f3aafb2c000601a501c6d18ea904000601a501b1d4eedf04000901a501e695dd03000901a501c5b9fb019793a90189e9b35bedc528dcc518b7c314000701a501d9ef02000501a50143d921bf1d0dc507001901a5010e8301010000010700810dfb02000dcd2bf3098603a6d683d7b501fdcd9be7d30184ebbfaa8d3cb0ee9ee3249da8c5d50c89e2ecc70ada999ef33a0006019b01c8dddfd1040006019b01b2bdebf7040009019b01f4e9a5030009019b01c7c5f30197ecd1018abaeb5bedc528f4cd18c5fb140007019b01dc87020006019b018121bf1d0dcd06001a019b01fa010005019b01f502000dd32bf9098601febd8ba58d0185a68c81933ccbbfd1fd24ada697cb0c8f8cdd990adef5d5ed290006019b01caa79ccf040007019b018cc9e9030008019b0118ffe7fb040009019b01c98eed0198afcf018af7f55bedc52986d318d0e5140007019b01ddd9020005019b01449f21bf1c0dd307001a019b01f4010200000def02000dd92bff098601ffacfae2c70185e0d8d8993ce691859724bda3e9c10c94b6cdeb0ae3d28ce70881bdf3a903cbf0d9cd02d5e9fbe301b3dba7db5d9cf39b30eac8c5198ae6d10da8d9cd069bc3b503cad7e70198f2cd018bb4ff5bedc52998d918dbcf0d8fd306dbd103dfab01eab97ae737e921bf1c0dd90b950a970983038101e701a5694d372321150f0b07050301130dee0102019e003b0101000100
      (by decide) ⟨811, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1429,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block32 (.nil))
      27 2116 0x161a180b18310b010707010405010e0000000f1005050d1e2f010b0d2004070620000c10c701972abd098620c3add2c2e513c281e4dba308efbaff9ded06c0d5f6f3e102fabeaab4cf01e38be69fc976f9fed9d73688f3e2f920b8c5bbaf0ae89793e509cafaf1a908dee393b30398fea5e302f4f6b19101f5b296d556000601c001caf09d25978f8914abd8e50ad3ebbb05a7efef13000501c00187fce371d2e324d19721ca9515fdc10f000701c001aaa502000501c0013cf31ec5220c9707001a01c001ed010103000601c0010fe102000c9f2ac5098620d8dca2a0fd13ceeac7e0cb08f5a4e6b7c506c4f8eda09902fcb6f7bd9701e4a0faf1c177c88fcddf36acb5d1f120cdecfdf70aefa4a9fd09d1a0e5a108e4c1ffdb039b8af78b02f6ebaac901f6d3aded5b000501bd014afbeef525afc58114b986fd0adaeba305abaeb714000501bd0188d68b71d2e324e99f21ca95168bf90f000701bd01acbd02000601bd019b21bf220c9f06001a01bd01e00102000001070081000ca32ac9098620e3b3ca908913d59ef9a39f08f899da84b106c78aa8b6b502fdb39e81bb01e4ebc59abd77ef9887e336be96c9ad20d8c0df9b0af2eaf58909d4b3df9d08e7b1b5ef039c919fdf02f7e5e7a501f7a3f9b961000601d00194aea125bbdffd14bfde890adeab9705ad8ddb13000601d00182df71d2e324f5a321ca951693950e000701d001adc902000601d001af21bf220ca306001a01d001d9010100001110030c0c0a37040219180b040202020316000a07a501cd02000cab2ad1098613e287dca8c708fe83c19e8906cbad9ee2ed02ffabeb8a8301e680d9ecb578bda8fbeb36e1d8b8a520ede8a1e30af9f88ba109dad9d39508ed90a297039e9df18702f9dae0dd01f8c590d154000601b601c5acf925d495f514cd8ca10ae5aaff05b0cca313000501b60189dc8771d2e3258dab21ca9516a1cd0f000701b601afe102000601b601d721bf210cab06001a01b601cc01000501b601c702000caf2ad5098613e8bc8deb9b0980f8b4eaf506cdbed9f9890380a891cea701e6cba495b178e4b1b5ef36f3b9afe120f8bc83870afdbed6ad09ddeccd9108efffd8ab039fa499db02fad59db901f995dc9d54000501b6014bddeca525e0b0f114d3e3ad0ae8eaf305b2abc714000501b6018a88db71d2e32599af21ca9516a8e90f000701b601b0ed02000501b6013deb21bf210caf07001a01b601c601000501b601b102000cbd2ae3098613fef3bb94c1098b91c9b7ef06d4fbe986eb0383db98bda501e8d0a8a4e379ed8f80fd37b1ccd1f3219de197c50b89f5dd9709e8eef88308fa85d5f103a2faa88102fe81f1fb01fbafe4e754000601b601b3c9ff268b8fa314eb94970af58ac905b8b98513000601b601a58171d2e325c3bd21ca9516c28b0e000701b601b4d702000601b601b121bf210cbd06001a01b601b001000504b901ab02000cc12ae709861485a7ecd795098e86bd84db06d78da49d870384d7bf81c901e99af2cddf7a9497bb8137c3adc9af21a8b4f8e90b8dbca8a309ec81f1ff08fcf58c8503a480d0d502fefcaed701fc80b0b354000601b301cc89ab2697aa9f14f1eba30af8cabd05ba98a913000501b3018bd1d571d2e325cfc121ca9516c9a70f000701b301b5e302000601b301c521bf210cc106001a01b301aa01020000000cc72aed0986148ef6b6fb930992b5eab7fd06daa7bcfeb1038691f8e7ff01ea8ae28b997acee4928737ddfefcc921b8b2cadf0b92e698f509f0dea8f909819c9da303a5ca8dd30380b489e101fcf9a1e557000601d001f0e8ad26a9d2d914fbedf50afdeaab05bce79f13000601d00194d371d2e325e1c721ca9516d4910e000801d001b501000601d001e321bf210cc706001a01d001a101010000440201312106040301010f090c07020219011218000704d0010f9f02000cc92aef0986149290cfdcbd0993f0a49eb306dbb09ac9bf0386d08c8a9101eab0879fd77ae2a8af8937e6efb8a721bddcbbb10b94c9bebb09f2a7e5f70982d3f8ad03a68da1fd0380f1a88f01fda1c7cb55000501b6014cfd888326afe09714ff99bb0affcaa505bdd6f114000601b601aafd71d2e325e7c921ca9516d7df0e000701b601b7fb02000501b6013eed21bf210cc907001a01b6019e01000501b6019902000ccd2af309861498c5819f910996e597eb9f06ddc1d5dfdb0387ccb2ceb501eafad1c8d37b89b0e98d37f8d0afe321c8b09cd50b989089c709f5badff30985c3aec103a793cad10381ebe4eb01fdf2939754000601b60195c7af26bbfb931585f0c70b838a9905bfb69513000501b6018cd7d171dae725f3cd21ca9516defb0f000701b601b98702000601b6018121bf210ccd06001a01b60198010200000f9102000cd32af9098614a293cbc38f099b94c59ec106e0dbeec185038986ecb4eb01ebeac1868d7bc3fdc0933893a1e2fd21d8adeecb0b9db9fa9909fa9796ed0989eabfdf03a8dd87cf0383a3bff501feeb84c95a000601e301baa6b126cea3cd158ff3990b88aa8705c2858b13000601e3019acf7290f92685d321ca9516e9e50e000701e301bad902000601e3019f21bf210cd306001a01e30190010200001b04110c0612180906040202011813050c05060214000000180703320e100a061a170d0902020e2c000a01ba010cd52afb098614a5ade4a4b9099cceff84f706e1e4cc8c930389c4ffd6fd01ec8fe69acb7bd7c1dd95389c929edb21ddd7df9d0b9f9d9fdf09fbe0d3eb098ba29ae903a9a09bf90383e0dea301ff93aaaf0192bfd9cf4dc6c68726d4b18b15939edf0b8a8a8105c2f4dd02d4f8a9018db0f972a2ff268bd521ca9516edb30d8fd306dbd103bb9f01eab97ae73fa921bf210cd50b950a970983038101e701a5694d372321150f0b07050301130f8d010101b0002d0101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1429,1,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block33 (.nil))
      27 2196 0xf04032e04040808170202012b05180110000806ba01118302000bc929ef09861ef387898cbb12c5849f87bd08b6d3b183b3069781b582bf02e7c6bb819101d7ddbd80d7718099ee8933aed1c9a71ee8e492b10aa2f6dbbb098dc9a6f708a6e6b3ad0384c38cfd02e2a2918f01e98ed4cb69fb83c546ed9d8323a9819713a9b6bb0a8fcda50585edf173000601bb0195fd68b3db22e6c921ca9514f0df09bef1068feb0394fb17000601bb01ed1ec5220bc906001901bb0111820102000010ff02000bcb29f109861ef8b2dd848112c89eb7e8e708b88deae9e906988a92cdcd02e884cea3a301d882e295957193de8b8b33b7c285851eee8e83830aa4da8181098f92e3f508a89e8eb7038586a1a702e2dfafbd01e9b6fab16a8dabff46f9bcd923af8ed513ace2810a91ad9f0586ddc379000601b901aca768c5e122eccb21ca9514f4ad09c0c3068feb0395c117000501b90139f71ec5220bcb07001a01b901fe01000606d501cf29f509861f838a84f38d12ced2e9abbb08bb82deb6d5069a9bcde3e902e980f4e7c701d8cdacbe9171bae6c58f33c9a2fcc11ef8e1e4a70aa8a0cc8d0992a5ddf108ab8dc4cb03868cc9fb02e3d9ec9901ea87c5fd56000601e10191fc8523bba9d113b3b98d0a94ed930588bce713000601e101d8fb68e9ed22f8cf21ca9514fbc909c3e7068feb0396cd17000601e1018b1ec5220bcf06001a01e101f50101000014022617131c010a020d250c0c00000001040202240c011817230e0c0c010e24000b01e501d129f709861f88b5d8ead312d1ed828ce508bcbd989d8b069ba4abaef702e9bf8889d901d8f2d1d2cf71ceaae29133d293b89f1efe8bd4f90aaa83f1d30993ef9aef08acc59fd50386cfdea502e4978ac701eaafebe356000601e5019e9bdb23c1b78f13b6e4d30a96cd8d0589acb913000501e50181efa568fbf322fed121ca9514ff9709c5b9068feb03979318000601e501951ec5220bd106001a01e501f10101000001022e19120403181305070507060e0000000a1813040106081f0101011818080426000c0ae4010bd529fb09861f938d80d9df12d8a1b3cfb908bfb28be9f7069db5e6c59302eabbaecdfd01d9bd9bfbcb71f5b39c9533e3f4afdb1f88dfb69d0aadcabcdf09978294eb08afb4d5e90387d686f902e591c7a301eb80b7af57000601d601b6db8723cdd28b13bdbbdf0a9a8d81058b8bdd13000601d6019bf9699fff238ad521ca951586b309c8dd068feb03989f17000601d601a91ec5220bd506001a01d601e901010000450b2601150f0802020d0c1a16010e14000509930101070081000010dd02000bdb2a8109861fa38ffcc0b112e1effdf3b708c3e1b99d9906a0cfffa6bd02ebf5e8b4b301daad8bb98572affff39b33fec5e2f51f98dd88930ab2f4adb1099bdecbe508b3dbe78703899fc3f702e6c9a2ad01ebf9a8e161000501b90147dbba8923dffac513c7beb10a9facef058ddad314000504ae0182def769d691239cdb21ca9515919d09cdd3068feb0399f101d5e36ffd3ac71ec5220bdb24001a01b901dc01000504ae010be72a8d09861fc395f48dd512f58d92bbb308ccc09483dd06a784b0e99102eeeadc819f01dc8ceab3f973a599a1a734b3e8c9a91fb8d8abff0abdc88ed509a597b9d908bcaa89c3038cb2bdf302e9b8d8c101edeb8bc557000601b901a4f88d2484cbb913dbc3d50aa9eccb0592f8bf02e8c0c30183e4f371d2e323c0e721ca9515a6f127000701b9019d9501eab96ffd3b831ec5220be70e001a01b901c501000507d5010bf32a9909861fe39bebdaf91388aaa783af08d59eeeeaa106adb8e2abe502f1dfcfce8b01ddecc9aeed749ab2cfb334e98bafdd1fd8d3cfeb0ac89beff909aed0a7cd08c4f8abff038fc5b7ef02eca88ed501efdceea957000501bc0148eeb69124a99cad13efc8f90ab4aca7059896ab02ebaeff0184eaef71d2e323e4f321ca9515bcc528000701bc01a0b902000601bc01bf1ec5220bf306001a01bc01ad01010000109f02000bfb2aa109861ff8cabbb9911395938a88d708db88d683f906b1dbd8d89d02f3d89cd6d301df81de80e574e8c3c3bb358ccd9ed51fedfb92b30acfa9869109b4f69bc508cad798a70391d2899702ee9d888d01f0fe85c160000601b9019fb4e924c1d2a513fcf7910abbac8f059bd4f313000501b90185c49771d2e323fcfb21ca9515cafd0f000701b901a2d102000501b9013be71ec5220bfb07001a01b9019e01020000000c872aad09862098d0b386b513a8b09ed0d308e3e7b0eabd06b8908a9af102f6cd90a3bf01e0e1bcfbd975dddcf1c735c1f08589208df6b69f0ad9fce7b509beaf89b908d3a5bae30394e5839302f18cbea101f2efe8a55d000501bc0149e8f2ed24e6a3991490fcb50ac5ebeb05a0f2df14000501bc0186ca9371d2e324a18721ca9515e0d10f000701bc01a5f502000601bc01a31ec5220c8706001901bc011089010100000fff02000c8d2ab3098620a8d3aeed8713b1fee8f4d108e896de9ddf06bbaaa2fc9b02f887ca89f501e1d1acb9937698a9c8cd35dcc1b8a3209df488950adfa6d88709c38bc0b308d7cccc810396aec09102f2c499ab01f3e8d9d761000601eb018dd1ef24f8cbd3149aff870acb8bd905a3c1d513000601eb018d9171d2e324b38d21ca9515ebbb0e000701eb01a7c702000601eb01c11ec5220c8d06001a01eb01fe01020000160d012e0101081f0403010118180d0801010101140000001303040412171c1302010124010c0c0d102e000a01c0010c912ab7098620b3aad6dc9313b8b39ab7a508eb8bd1eacb06bdbbde92b702f983f0ce9901e29bf6e28f76bfb282d135eea2afdf20a8c7e9b90ae2eda39309c69ebaaf08dabc82950397b4e8e502f3bed68701f4b9a5a30192bfd9cf4aa6919b2584e6cf14a1d6930acecbcd05a5a0f902d4f8a90187b9e571d2e324bf9121ca9515f2d70d8fd306dbd103a8d301eab97ae73cd51ec5220c910b950a970983038101e701a5694d372321150f0b07050301130ff7010101b6002d0101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1429,2,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 208 0xf9b020005060193020100000f8f0201010b054a04020d29140a050200000f871900050601f90100050601df0100054901d70202010203020102020101010101592b0c1e010202030102030301290760011e050ed5020300000ed1021d030319060e08100f060202030b22100b0112050200000ecf4400050601b10100050601ad0100050601ab01000506019f01000506019101000506018f020100000e850700052101fd02060101015a0102160511030d0305070110050dfb020300000df5020100000def02012400430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1429,2,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block35 (.nil))
      36 270 0x10f302110403160215164303070d0405010101101400051a01eb02220101141506191701180e07070801080301140005690110df026e280e01180313021b1a090c01010e0510dd0203000010c71b00050601b10100050601a101000506018b0201000010810700055301f9020716261d020202191104030d01050501101300051a01ef0217011808040c1f08020601300d040401010212050200000fe3021801062702280205010d23050d02020410050fe13000051f01db0100051f01cf021a030718182d010119090a0513060e050fcd020300000fc91a00050601b30100050601ad0100050601a3020100000fa1020336181501010101181305060308040410050f9f02031e00470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1429,2,false⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block36 (.nil))
      20 119 0x11f702291c01730402010611012e030c0511f51300052901e70100050601d30100050601c90100051d01c5020b0106300e200c0c0211150b0c0511c31200052501b701000506019b0201000011850245041407110402012a05030f07010e0511830203000011810201000010f902012800250101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1429,1,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 194 0xf9b0200050601057f010f8f020c010704061218182d1803090f010e050200000f871800050601f90100050601df0100053901d702202b040129060118110a010c0302030110050ed5020300000ed1021504071e2a1102010319210c0101010110050200000ecf3400050601b30100050601ad0100050601ab01000506019f01000506019301000506018f020100000e850700052101fd020b062710300a0e11050111030102010210050dfb020300000df7020100000df102012400430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1429,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block38 (.nil))
      36 272 0x10f5020d041108061617160202012808090108061400071a01ed021105011702150315020810011818090d0201120502000010df0209022b196316050118210f010c0510dd0203000010c73200050601b10100050601a101000506018b0201000010810700055701fb020d04060d4d0601180a0c0b0403060102101300051c01ef027106190d020108180d0407181807020b0201010114050200000fe302190105012e1a0d0406011811070d0301040412050fe13400051f01db0100051f01cf020810140a1f04041b1a06080503010e050fcd020300000fc91a00050601b30100050601ad0100050601a3020100000fa1021e01193a0705011918020b030601010110050f9f02031e00470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1303component_02Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,false⟩,⟨1429,1,false⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block39 (.nil))
      20 117 0x11f702110509080801411d1a0d04080c0511f51300052b01e70100050601d30100050601cb0100051f01c50208142a05130402130202310216010e0511c31400052101b701000506019b02010000118502181204061c2137050b090a0511830203000011810201000010f902012400250101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,false⟩,⟨1429,1,false⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block40 (.cons rankEight1155Head1303component_02Block37 (.cons rankEight1155Head1303component_02Block34 (.nil))))
      17 1268 0x15110819010e070e08020231150101021011000a0acc010b9929bf09861df2efaad7ab11f88fcce7cd0893d8c5e9a305fdafeef7ef02dbf2eccde101d0dec195876dabb4b5d931d9c6afd71de8f7838109f8a7d6ab08e7e5efa70884ada9bd02f7f7a58d02d6e4b8bf01e1c7c9bb0192f4989b4b97ede92296bdc714c0d8910adeeb8f069de0b902f6faa77cfe8d71fbbf6582cb21d69921ca95149a8f0997c1068feb0387eb018f000501be0137fd1ec5230b9907001a01be01f30101000011e502000b9f29c509861e82f2a6bdfd1281de978bcb089887f39cc50680ca87d99902ddada6b49701d1ceb0d2c16de6818cdf31f497e2f11df8f4d4f709fdd1c6fd08ecc2a6a10888d4badb02f9c0e28b02d89c93c901e2c0baed0193c2f68d4bc093cf22a8e68114cbd6e70ae4cbf906a18bff02f8c3a17dc18b72b8c965b8dd21e89f21ca9514a4f9099cb7068feb0389bd0198000601be019b1ec5230b9f06001a01be01e401000504d301d102000ba729cd09861e98a0f69c95128ec6fa90f3089df1dab69d0684ecfe85d102dfa5f3bcdf01d2e3c5a4b96eb49280e73297d9d1e91e8e9c97bf0a84dedd9508f2e89a99088eb3a78302fbcdb3b302da918d8101e3e1d2850194abf3a54bf5f0d722c19bf914daaaaf0aeca2b106a5c68702facf997e9ab3738a816680f52280a721ca9514b3b109a2ff068feb038bd50192000601bb01c31ec5230ba706001a01bb01d0010005068e010bab29d109861ea2f89e8ba11294fbabd3c708a0e6ce83890686feb99bed02e0a29a818301d3ae8fcdb56edb9abaeb32a9bac9a51e98eff8e30a88a5a8a108f5fb94950891a2dd9702fcd3dc8702db8bc9dd01e4b29dd10194e0b1f14c90df9b22cdb6f514e1d4930af08dcd06a7e38b02fbd5957ec78773b2dd66a581228cab21ca9514bacd09a6a3068feb038ce1018f000601da01d71ec5230bab06001a01da01c70101000043040118160213050f0404010a0e13050f070102141a000704bc0111c302000bad29d309861ea8a3f282e7129895c4b4f108a2a187e9bf06888796e6fb02e0e0ada39501d3d3b4e1f36eeeded7ed32b2ab85831e9e99e9b50a8a88cde708f7c4d1930892dab8a102fd96f0b102dbc8e88b01e4dac3b70194fad1974c9e96bd22d3c4b314e5a9850af2839b06a8f1cd02fc98937eddb173c78b66b7872292ad21ca9514be9b09a7f5068feb038da70193000601be01e11ec5230bad06001a01be01c201000501be01b502000bb329d909861eb8a6ede9b912a1e48ed8ef08a6d0b59ce1068ba1afc8a502e29ae789cb01d4c3a49fad6fa9abaef332ccfcb89d1eae97bbab0a8fb2beb908fca1888d089781c9bf02fee0adaf02dd80c39501e5d3b4e90195c9af894cc6bca322e5eced14f0a7db0af7e48506ac9d9302fde18d7fa0af74849566ed9922a4b321ca9514c98509aceb068feb038ef90192000501bb0138ff1ec5230bb307001a01bb01b401020000119902000bbf29e509861ed8ace5b6dd12b581a3a0eb08afaf9083a50691d5e18af902e58fdad6b701d6a3839aa1709ec4dcff33829f9ed11ece92df970a9a869fdd0985d9f681089fcfebfb0381f3a7ab02dfeff9a901e7c597cd699fb9a346affed5238abde11398dcdd0a86edc30581bfd702d4f8a90180a6ab67d9bd22c8bf21ca9514ded909b6d7068feb03929d01d5e36ffd39bb1ec5220bbf0b950a970983038101e701a5694d372321150f0b07050301131198010201be001f0101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1427,1,true⟩],1669,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      24 1780 0x2426041e15020115032709010c0d0007078e010ed102000d852ba9098609bdf08898b106fa96b99ab50394d082ddbb01f2e39b9ebd7f95bf83e339e6ee8dad22d7a8bb9b0bc7e2e9890a9fd8e39d09addba4d903b59dcbdf038f9eb6f30286abadb9779fabf744a2c5f125bd86bf5b000901ad01d6e9db03000501ad0191aedf75d48f279c8521c49317c4830f000701ad01c8af02000501ad01419921b9200d8507001a01ad01d001020000000d9d2bc1098609cfaaacfbe90786fcf6a7cd039ab8e4a9a301f6a288ff950180ffc7e18b3ad1a0cf85239793c9830bdd86c3810ab2c78df509bef7e9d103bbc2afa70394fda39b028a8e9cb178fae9ff56000501b00182848703000901b001a19b8703000601b001baa777acd727e49d21c49317efab0e000701b001cef702000601b0019121b9200d9d06001a01b001b301000506fc01af02000da12bc5098609d29edde1dd07898e80bf91039bb4f4cb9f01f6ecc5f9f90181a6c99ba73ae2feafa923a1e5b5ff0be0ccbcd50ab5d9bfd909c1e79fe503bcc8bff30395f7dff7028aded9c5799fb4ab53000501b0018dc3d303000901b001a2e6d303000601b001e6f377d0e327f0a121c49317f6c70e000801b0018301000601b001a521b9200da106001a01b001ae01000501b001ad02000da32bc7098609d3d8f694d7078a96c5caf3039bf2fcdc9d01f791e4b7ab0181ba89f8b53aebed9fbb23a78eacbd0be2afb9bf0ab7a2d8cb09c39efaef03bd8bc8990396b4fea5028b86f88f79b1d9c153000501aa0193a3b903000901aa01a3ccb903000501aa0193fd9977e2e927f6a321c49317fa950f000701aa01d0c902000601aa01af21b9200da306001a01aa01ac010200000ea102000dad2bd10986078fc19f85dd039ea9a5b19301f8cbfceaa501829bcdc9fb3b9897d09523c1dafcf30beb9ea9d10abf90d58509cab5c2a103bfdaf1d70398e7968b01f5a4a6ed7a8d93af44a2c5f126b082b712cf9ed909e0aec705a7c9b702d4bb9f0194ecd778bd872894ad21c493188c9b7b000701ce01d3a702000501ce0142e121b91f0dad07001a01ce01a001020000010404141607051075011d121d12000505f90102051305060f03051310033518010e000c05e701b92bdd09860795f4bdcca903a19dd6978701faabb3dad1018390d1f8cf3bcdb0f18123e1d0c3e70bf5f096cd0ac8c7eab131000601a401c2eda3bb04000701a401b7b2fb03000901a401cbe3d703000901a401c1d7b10195f2bb0188ef9f5bedc528b8b918a1ef14000701a401d6cb02000601a4019d21b91e0db906001a01a4019301000507a9010dbb2bdf09860796fd82d88b03a1dbdea88501fad0d298830183a492d5dd3bd69fe19323e6f9baa50bf7d393b70aca9183a332000601a701c3b0abe104000601a701b0d1d2a104000901a701cfb7f503000901a701c29aa3019688e1018983cd5bedc528bebb18a5bd14000701a701d79102000601a701a721b91e0dbb06001a01a70191010100000e8702000dc52be90986079ca7dc92f503a49286fcfb01fc8aeacafd018485d6a7a33c82ca91ed2481c68adb0c80c283c90ad1feffdd3b000601cc01c5ffd59f04000601cc01b1d4eedf04000901cc01e1dd8b03000901cc01c4e8dd0196f89f0189e9b35bedc528dcc518b7c314000701cc01d9ef02000501cc0143d921b91e0dc507001901cc010e86010200001e0b012a0625020318120501030c03071000180006038201050d1c07131602181804080d100d000b01ca01cd2bf1098603a68aa7c0f301fd9fe4c0c50184d3d99bdb3ca685d2b52496e9e4d30c87cdf6f10ad8a3e3a52b000601ca01c88bf6b704000601ca01b2bdebf704000901ca01f0ae8303000901ca01c6f4a50197d1b7018abaeb5bedc528f4cd18c5fb14000701ca01dc8702000601ca018121b91d0dcd06001a01ca01fd0101000015041d0b250f03063009080201010314000501ca01030332230d180a0d0111030201020e0f000b01ce01d32bf7098603a7c4bff3ed01fe8fbff8db01858e9bb3853cc0d2a2eb24a6e4c88d0c8cf6edaf0adcffadfb2b000601c801c9d58fa904000701c8018cc9e903000801c80118fbaadd04000901c801c8bcfb019894a9018af7f55bedc52986d318d0e514000701c801ddd902000501c801449f21b91d0dd307001a01c801f70101000001010101012d031813021b1201051801100000001f051818130a0c0103010119060f02180101122c000a019f010dd92bfd098601feff9bb0f10185c8ddcaaf3cdb9ef3a124b6dfabc70c929fe3ed0ae1daf8d1088086989f03cb9ea89b02d5acddb501b3dba7db5d8c99bd30e1e8e31986a7b70da6a89b069ab4f303ca85d10198d79b018bb4ff5bedc52998d918dbcf0d8fd306dab703dfab01ea8f7ad137df21b91c0dd90b930a970983038101e701a5694d372321150f0b07050301130df10101019500270101000100
      (by decide) ⟨834, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1427,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block42 (.nil))
      34 2793 0xc972abb098620bdc3e5e0c313bec2a3b9f508edefcaa5fb06bfc0e193a702f9fac3b7a901e2e38eedff76e4d782e135ff9bf5cf20b2ddc6c90ae69f97c309c99f8a9f08dee393b30398b583b502f4f6b19101f5869bd358000601bc01caf09d2590babf14abd8e50ad3ebbb05a6f68913000501bc0187e4b571beb524d19721c49315fdc10f000701bc01aaa502000501bc013cf31ec5220c9707001a01bc01f101000502f501e502000c9f2ac3098620d2eecbcbeb13cba8e0c78d08f3d8abf1e306c3e2f5c2af02fbf2e3fba101e3f888e3c777b2d9f79936a2d7b69720c881a0c10aedab8aeb09cfc3ede708e4c1ffdb039ac1a4cd02f6ebaac901f6a795fb5a000501b9014afbeef525a8ec8714b986fd0adaeba305aab48114000601b901bdcd71beb524e99f21c493168bf90e000701b901acbd02000601b9019b21b9220c9f06001a01b901e4010006079501a32ac7098620ddc3fec1bf13d1dbff8dd908f6ccdcd7d706c5f3ffd9f302fceef49d9d01e4c2c5deab77d9dbb1b536b4b596bb20d2d38dbd0af0f184bf09d2d69fcb08e7b1b5ef039bc7b59902f7e5e7a501f6f7d38f56000601b60194aea125b584eb14bfde890adeab9705ac92fd13000501b60188ea9971beb524f5a321c4931693950f000701b601adc902000601b601af21b9220ca306001a01b601dd010005078f01d102000cab2acf098613dec2bc9af108fcb5bea3bf06ca969488fb02fee794e19501e5d7bfd3f378a7dea5ed36d7f0d78320e7f6e7b50af7fcf7e709d8fb839308ed90a297039dd3d6b102f9dae0dd01f898cdb754000601b601c5acf925cdb6b314cd8ca10ae5aaff05afd0f513000601b601c3b171beb5258dab21c49316a1cd0e000701b601afe102000601b601d721b9210cab06001a01b601d001000502f001cb02000caf2ad3098613e4f5dae1bd08ffa9ef89b306cca79ea0bf02ffe3a5839101e6a1fcced778cedfe08936e9ceb7a720f2c8d4b10afbc2f1bb09dc8db4f708efffd8ab039ed9e6fd02fad59db901f8e98acb54000501ba014bddeca525d9cf9714d3e3ad0ae8eaf305b1aff114000501ba0189effd71beb52599af21c49316a8e90f000701ba01b0ed02000501ba013deb21b9210caf07001a01ba01ca0100080cf3010fb502000cbd2ae1098613fba985d8c70989c199ee8906d3e381f2ed038395ddfa8301e8a6d1fcb579d7a4ebeb37a7d6c8a52197e791e30b87f7dba109e78de39508fa85d5f103a2afa18702fe81f1fb01fb82e0d155000601b601b3c9ff2684a5f514eb94970af58ac905b7bca313000601b6018c8771beb525c3bd21c49316c28b0e000701b601b4d702000601b601b121b9210cbd06001a01b601b4010200000faf02000cc12ae509861481dca49f93098cb5cad3fd06d5f48c8ab1038491ee9bff01e8f18ef79979fea6a68737b9b4a8c921a2b8fedf0b8bbdd4f509eaa094f908fcf58c8503a3b5b1d302fefcaed701fbd39de55a000601b301cc89ab2690bed914f1eba30af8cabd05b99b9f13000601b301b8d371beb525cfc121c49316c9a70e000701b301b5e302000601b301c521b9210cc106001a01b301ae01000604b101c72aeb0986148ba99289850990e493eceb06d98ddbadd70385cc86cef901e9e0eaafaf7ab8e8bdb137d480f8ff21b2b3e2990b90e6cbb309eefbdfcf09819c9da303a4fecac50380b489e101fccbf9c350000601b601f0e8ad26a2e3ef14fbedf50afdeaab05bbe9d913000501b6018bfbc571beb525e1c721c49316d4910f000801b601b501000601b601e321b9210cc706001a01b601a501000505e401a302000cc92aed0986148ec2e1acab09929eac9fe506da96a0b9b903868a8edff701ea8688ece17acca99abf37dcefe99121b7dcd8d70b92c9c89d09f0c4f8c10982d3f8ad03a5c1d2eb0380f1a88f01fcf4988d54000501c8014cfd888326a8f0a114ff99bb0affcaa505bcd99714000601c80191eb71beb525e7c921c49316d7df0e000701c801b7fb02000501c8013eed21b9210cc907001a01c801a201020000100b022f1a0f09101d1c0a1000070baa010f9d02000ccd2af109861494f5fff2f7099592dd85d906dca7aad0fd0387869f81f301ead0c5e7c57af3aad4db37eecdc9b521c2aec5d30b968fc1f109f3d7aaa50985c3aec103a6c7e3b70381ebe4eb01fdc4d5a155000601b30195c7af26b589851585f0c70b838a9905beb89313000501b3018cbeb771dae725f3cd21c49316defb0f000701b301b98702000601b3018121b9210ccd06001a01b3019c01000508c2010cd32af70986149ec2eddce90999c1a69ec706dfc0f9f4a30388c0b7b4ed01ebc0a19fdb7badecec8538899a99eb21d2a9a98d0b9bb8b8af09f8b2f4fb0989eabfdf03a890fca90383a3bff501febdb0ff51000601b301baa6b126c7ae9b158ff3990b88aa8705c186cd13000601b30181a97290f92685d321c49316e9e50e000701b301bad902000601b3019f21b9210cd306001a01b3019301000508bc010cd52af9098614a1dcbd808f099afbbed1c106e0c9bf80850388febfc5eb01ebe5bfdd8d7bc1adc99338928989fd21d7d29fcb0b9d9bb59909f9fc8ded098ba29ae903a8d484cf0383e0dea301fee5cfc951000601b601c6c68726cdbacd15939edf0b8a8a8105c1f68b13000601b60197cf72a2ff268bd521c49316edb30e000701b601bb9f02000601b601a921b9210cd506001a01b60191010100000f8902000cdb2aff098614aba9aaea81099faa87eaaf06e3e38ea3ab038ab8d7f8e501ecd59b95a37bfbefe0bd38acd5dab321e7cd83850ba2c4abd709fed7d8c3098fc9ac8703aa9d9dc1038598b9ad01ffdeaba75a000501b6014deba58926dfdfe3159da1b10b8fa9ef05c4c4c514000501b6018ddac172d991269ddb21c49316f89d0f000701b601bcf102000601b601c721b9210cdb06001901b6010f8802000502f001fb02000ce52b89098614bba9b79abf09a6cd81e99106e98de7de95038cef80cddb01ee8fb3c89d7cddb3b28338d9808b8d228299d3bb0babb39be90a86c5d4fd0996dff3b903acecc6ff0387cad1930281a7c49954000501ba014ea8c3b726fe9ddd15adfb8f0b9889d105c8f1fb14000501ba018ec9ff73b3af26bbe521c493178aa30f000701ba01bfcf02000501ba013ff921b9210ce507001a01ba01fa01020000010700810ee102000cf92b9d098614dba9cffbbb09b592f5e6d506f3e39ad3e90391dbd1f7c701f183e4ae917ea0bad58f39b1d4ecc122b7b2f4a70bbd90fc8d0a96a1cdf109a58d829d03b28b99fb038caf80df0284b9f5fd5e000a01b601bb99d103000901b601d1cce703000601b601a8fb74e7eb26f7f921c49317aeaf0e000701b601c58b02000601b601dd21b9210cf906001a01b601e0010200000ed902000cff2ba3098614e4f6bde5ad09b9c1beffc306f6fce9f78f039395eaaac101f1f3bfe6a77edafcecb939cca1bcf722c7add7e10bc2b9f2cb0a9afd98c709a9b493bb03b3d4b2ed038de6dbe90285b2d1db5a000a01ad01cdbee703000901ad01d49ba103000501ad0190ebed759dfd2789ff21c49317b9990f000701ad01c6dd02000501ad0140fb21b9210cff07001a01ad01d801020000000d832ba7098609bcb5efe5b706f98df48ed3039491faccbd01f2bdfce18b7f81fea6d539ddff9d9b22d1ffc4dd0bc5ffec9f0a9e8fcaab09aca3c9cf03b4dac3b9038ee198c50286838eef0192a5baa944a2c5f127d9d7cb12cf9ed909e0aec705d5fa9d02d4bb9f019198b975c28927968321c49317c0b50d8fd306dab703c7e901ea8f7ad1418f21b9200d830b930a970983038101e701a5694d372321150f0b07050301130ed3010101b000410101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1427,1,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block43 (.nil))
      28 2479 0xbb329d709861eb2ecece38f129ec1a7d58908a59286b2a7068a95e2c78302e1dbace68d01d49d9af0bb6f95b2d3a532c3f48ecb1ea8dfa2ad0a8dcab68f08fad3addb089781c9bf02fe9be4c902dd80c39501e5aaa2df0195c9af894cb8e0f522dfcefb14ecc8fd0af5e9a306ac9d9302fd9cdb7f89c974849566ed9922a4b321c49314c98509aceb068feb038ef90190000501bc0138ff1ec5230bb307001a01bc01b90100090fc0010bbf29e309861ed2ed85c48b12b1db83a8ed08adef98e4830690c9818dcf02e4cfddcc8101d5fcd1e0e7708ab781f932f98dafb71ec8d4e9a10a989ca38b09848ac387089fcfebfb0381ae96ad02dfeff9a901e79bda9b698ccbf546affed5238499a71398dcdd0a86edc30580cce16f000601b8018fad67d9bd22c8bf21c49314ded909b6d7068feb03929d17000601b801bb1ec5220bbf06001a01b8019d01000607d301c929ed09861eedc2c4ea9d12c1db8fd9ab08b59292e2e50695f3dac8b902e78686a0f701d7b6ea93e170ebfad3bf33a5b7e0911ee3a1b9d70aa18b939d098bf8bfc108a6e6b3ad0383fdbfeb02e2a2918f01e8e4f38d69e885e346ed9d8323a2d7a113a9b6bb0a8fcda50584fa976e000501ea0180feeb68b3db22e6c921c49314f0df09bef1068feb0394fb18000601ea01ed1ec5220bc906001a01ea018701010000080101180e0901151a011815010103060e0101011400000002041516010f011b01040130080f0101102e000b0ae101cb29ef09861ef2ed9ea58712c4f4defcd108b6ccab95df0696fc9fd49b02e7c48eb1f501d7dc88d19370ffbbb0cd33aea6d0a31ee8cab0950aa2ee9087098dc1d8b308a89e8eb70384c0c89102e2dfafbd01e98d91d769faaaf946f9bcd923a8e3d313ace2810a91ad9f0585e9d56e000601bc01959168c5e122eccb21c49314f4ad09c0c3068feb0395c117000501bc0139f71ec5220bcb07001901bc0111830200050c9f01fb02000bcf29f309861efdc2d19adb12cba7fdc39d08b9c0dbfbd306998da9ebdf02e8c09ed3f101d8a6c5cbf771a6bceae933c084b0c71ef39c9d910aa6b489db0990d48a9708ab8dc4cb0385c6d8dd02e3d9ec9901e9ddceeb5a000601bc0191fc8523b4fcb713b3b98d0a94ed930587c8d113000601bc01c1dd68e9ed22f8cf21c49314fbc909c3e7068feb0396cd17000601bc018b1ec5220bcf06001a01bc01fa0102000010f702000bd129f509861f82edaad5c512cec1cce6c308bafaf4aecd069a95eef7c102e8fea6e4ef01d8cbe489a971b9fdc7f733c8f3a0d91ef8c593cf0aa89786c509929da38908acc59fd5038689e18302e4978ac701ea85edb560000601b9019e9bdb23bb88e913b6e4d30a96cd8d0588b88f13000501b90181d88368fbf322fed121c49314ff9709c5b9068feb03979318000601b901951ec5220bd106001a01b901f60100050ae3010bd529f909861f8dc2ddcb9912d4f4ebad8f08bdefa594c1069ca6f98f8502e9fab786eb01d996a1848d71e0ff829333dad180fd1f839780cb0aabdd80990995afd4ed08afb4d5e903878ff1cf02e591c7a301ead6aac957000601b901b6db8723c7a1cd13bdbbdf0a9a8d81058a978b13000601b90184cf699fff238ad521c4931586b309c8dd068feb03989f17000601b901a91ec5220bd506001a01b901ed01000601b901db29ff09861f9dc2e9fbd712dec1d9978108c29deeadaf069fc0c8b2ab02ebb4cfb9e501da85fcbca3729bc199bd33f59dd1b31f9391e4850ab185f6d7099a8b9fc308b3dbe7870388d98ac102e6c9a2ad01ebcf86a756000501b90147dbba8923d9c6e313c7beb10a9facef058ce5c514000504f80182c7c169d691239cdb21c49315919d09cdd3068feb0399f101d5e36ffd3ac71ec5220bdb24001a01b901e101000509aa010be72a8b09861fbdc382dcd312f1dbb4eae508cafb80df8b06a5f3e6f8f702eea9809fd901dbe5b3accf7390c5c89134aab6f29f1fb387aaf90abbd7e3d309a3c2b4ef08bcaa89c3038bebbca502e9b8d8c101edc0bde357000601d401a4f88d23fe918f13dbc3d50aa9eccb059282b902e8c0c30183cda571beb523c0e721c49315a6f127000701d4019d9501ea8f6ffd3b831ec5220be70e001a01d401c90101000029141f01010201010118180f040401011016000701ec0110b302000bf32a9709861fddc39bbdcf1384f590bec908d3d89390e706aca785bfc302f19db185cd01ddc4ea9cfb7485c9f6e534dfd0938b1fd2fcf1ed0ac6a9d0cf09acf9ca9b08c4f8abff038efdee8902eca88ed501efb1f59f5b000501eb0148eeb69124a2dbbb13efc8f90ab4aca705979fad02ebaeff0184d38971beb523e4f321c49315bcc528000701eb01a0b902000601eb01bf1ec5220bf306001a01eb01b2010200000211070e0a27030105181a0a0304020201011200000008110d0a03170f1e010101011516110a0102122e000a05f2010bfb2a9f09861ff2ee81a8f71391dbcdcbe108d9c0f4dccf06b0c999eecb02f395d1c9c501ded9e492c374d3cceb9d35838bd3d31fe8a0cbe50acdb5c3f709b39eade308cad798a703918a8fa102ee9d888d01f0d2efc757000601bd019fb4e924bb8d8313fcf7910abbac8f059adda513000501bd0185aca171beb523fcfb21c49315cafd0f000701bd01a2d102000501bd013be71ec5220bfb07001a01bd01a30101000001070081000c872aab09862092ee9a89f313a4f5a99fc508e29e878eab06b6fcb8b59702f68a82afb901e0b99b82ef75c8d199f135b8a4f4bf20889692d90ad887b0f309bcd5c38f08d3a5bae303949cc18502f18cbea101f2c4a78361000501bc0149e8f2ed24dfd7af1490fcb50ac5ebeb059ffa9914000601bc01b28571beb524a18721c49315e0d10e000701bc01a5f502000601bc01a31ec5220c8706001a01bc018d01010000108302000c8d2ab1098620a2eea6bab113aec29789b708e6ccd0a79906ba9687d8bd02f7c49ae2b301e1a8f6bb85768393b19b35d2f1c4f5209890f6930addb0a7b109c1b18de508d7cccc810395e5d9f702f2c499ab01f3bd82e160000601b9018dd1ef24f1fcc5149aff870acb8bd905a2c8d313000501b90186f4f771beb524b38d21c49315ebbb0f000701b901a7c702000601b901c11ec5220c8d06001901b901108201020000000c912ab5098620adc3d9b08513b4f5b5d08308e9c1818d8d06bca791f08102f8c0ab84af01e1f3b3b5e976aa94ebb735e4cfa59920a2e2e38f0ae0f6a18509c4c3bfc908dabc82950396ebeac302f3bed68701f48dbff50192a5baa94aa6919b24fe95a914a1d6930acecbcd05a4a7cf02d4bb9f0187a1c371beb524bf9121c49315f2d70d8fd306dab703a8d301ea8f7ad13cd51ec5220c910b930a970983038101e701a5694d372321150f0b07050301130ffb010101bd00350101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1427,2,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 226 0xf9f0215044b070a01030101010810160209080514000549010f9d020300000f950800050601056d010f8b0200050601fd0100050601e10100050601db0100050601d50100052501d3026809041b1701180906020708210403140201010114050ed1020300000eb52000050601b10100050601af0100050601a30100051801950214161e074501060105080c00054e010e93020100000e87020100000dff021d290a1c04130114041809030106051e00071801f9020d14232a0101120617010c010901010110050200000df3022f01340d06161b0304120a05022700430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1427,2,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block45 (.nil))
      36 166 0x10f90200050601f10100050601e30100050601cb0100053301b5026f060215344104030f02020201030e0510b30203000010a502282c120801140517060903080c05020000108f0201000010853400050601fd0100050601f30100050601e70100050601df0100050601d30100050601cd0100051f01b702710501010c3c0a2d110e050202020e050fb5020300000fb11a00050601a7020100000fa502010900470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1427,2,false⟩],1429,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block46 (.nil))
      21 141 0x12850200053701fb020e04070306121701170118151a0102080e01120511f90203000011ed020e08020e0a60150f010203070c2c00051e01d90100051e01cf020f0301040208190d2f1b240104050102100502000011c91900050601bb01000506019f01000506018902010000118502243c04070a03082b090b01010c0502000010fd02011d00270101000100
      (by decide) ⟨714, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1303component_02Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1427,1,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 252 0xf9f021104060112060d09181303020101181c140112050f9d020300000f971f00050601050184010f8b0200050601fd0100051d01e3024019031402012a04070d07010c050ee11200052901db0100050601d50100052301d302780d0b17010f1f010118180209050106010112050ed1020300000eb51e00050601b10100050601af0100050601a3010005200195020d0c0e07042c040c090201260a04050701081400053c010e93020100000e89020100000dff020402052309141708011818090c040e1e00051a01f90211060e23180c0b011814040702080201010412050200000df3020d1c17150458100d0e2509100c05022b00430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1427,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block48 (.nil))
      36 164 0x10f90200050601f10100050601e50100050601cd0100053301b5020501075709081d09020611020c0510b30203000010a5020f082505181701162307010402020e05020000108f0201000010853400050601ff0100050601f50100050601e70100050601df0100050601d30100050601cd0100051d01b7021504010402134904180a1e090c050fb5020300000fb11800050601a7020100000fa502010900470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,false⟩,⟨1427,1,false⟩],1429,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block49 (.nil))
      21 180 0x1287021d01161b080b06070a1f150318010e0512851500051b01fb021008101907200d033009010704010201100511f91600055701ed021207010c1a0f171702300a0701081000061c01d90100051c01cf020e0c0c230b0f011701112107010f0e0502000011cb1700050601bb0100051f01a1020a0835190d0802010c12111801010e05119f02030000118b02010000118502041b0532182d03090105010501010101100502000010fd02013a00270101000100
      (by decide) ⟨714, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,false⟩,⟨1427,1,false⟩],1429,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block50 (.cons rankEight1155Head1303component_02Block47 (.cons rankEight1155Head1303component_02Block44 (.nil))))
      16 1142 0x1070081000b9529b909861de2ecaef0d911eec182c3cf088fa998b68105fa95d696c502dab8b2e7ab01cfeed1d7cd6cf0e7ded331bef4fcbd1dd8f9b18b09f2fde5d908e389b8ad0881bdf3a902f6ade88f02d5e9fbe301e0ced8890192bfd9cf4aefc8832284958d14b5d9bb0ad98aa5069bc3b502f5b1ad7cbb8f71d2e364debf21ca9521c4931492f309949d068feb0386df0194000601d601e91ec5230b9506001901d6011283010100001a080118181602160201320c010403031017000701e80111f902000b9929bd09861dedc1e1e6ad11f4f4a18a9b08929dc99bf505fca6e0ae8902dbb4c389a701d0b98ed2b16d97e998ef31d0d2dce11de3cb9e8709f6c3dfad08e69bea910884ada9bd02f7b3f8db02d6e4b8bf01e19f959d0192f4989b4b8ab1df2290adf114bd81f70adcf4e9069de0b902f6b7917ce7db71fbbf6582cb21d69921c493149a8f0997c1068feb0387eb0193000501e70137fd1ec5230b9907001a01e701f801020000140c021a0b24012b1d0d010502010201100000001e0101120a18181602142f0202020e28000b039e019f29c309861dfdc1ee96eb11fec18ef48d0896cc92b4e305ffc0afd1af02dceedbbca101d1a8ea8ac76dd2abb09931eb9fad971df3c681c109fbecd5eb08eaf7b4e70888d4badb02f8fd91cd02d89c93c901e297f0fb0193c2f68d4bb2d0a922a2d38714c7fed10ae2d4cf06a18bff02f7ffe77daacd72b8c965b8dd21e89f21c49314a4f9099cb7068feb0389bd018e000601bb019b1ec5230b9f06001a01bb01e9010006039e01a729cb09861e92ecd48293128ba7cc81a5089cb4f480cb0683e2c480b702dee6fc809901d2bde4808f6ea0aea4d1328edaeddf1e88e9dbb90a82f8c99308f19c98af088eb3a78302fb89b2e502da918d8101e3b8eba30194abf3a54be8a3e122bb84cf14d6cfc90aeaa9d706a5c68702fa8baf7e83e5738a816680f52280a721c49314b3b109a2ff068feb038bd5018e000601e301c31ec5230ba706001a01e301d501010000140b020101131e0e0a11044008040e0000001127012f240a02030c0108020c24000a02fd010bab29cf09861e9dc286f7e71291daeac7f1089fa9a4e6bf0685f3ce97fb02dfe38ca29501d388a0faf36ec7afdeed32a0b8ce831e93bbc8b50a86bec2e708f4aeca930891a2dd9702fc8fc3b102db8bc9dd01e489a8b70194e0b1f14c838dbd22c79db314ddf8850aee949b06a7e38b02fb91937eb0b173b2dd66a581228cab21c49314bacd09a6a3068feb038ce1018f000601bb01d71ec5230bab06001a01bb01cb01000501bb010bad29d109861ea2ece0b2d11294f4b9eb9708a0e3bd99b90686fc93a3dd02e0a194b39301d3adbfb8a56edaf0bbfb32a9a7be951e98e4bef30a88a1bfd108f5f7e3850892dab8a102fcd2cbd702dbc8e88b01e4b1c7810194fad1974c90c2ab22cda9e514e1cca30af089bd06a8f1cd02fbd4857ec6d773c78b66b7872292ad21c49314be9b09a7f5068feb038da701d5e36ffd38e11ec5230bad0b930a970983038101e701a5694d372321150f0b070503011311c7010101b800190101000100
      (by decide) ⟨714, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1423,1,true⟩],1671,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      25 1720 0xebb02000d9d2bbd098609cbf0c79b9d0784b8f8bed10399a5c2b3df01f5c9db85b90180d1a3bfe73abc9be2e9238ac3eebf0bd8ebfa950aaee9db9909bef7e9d103baa39eb30394fda39b0289aedf8578cfb6eb54000501ad01f4b29303000901ad01a19b8703000601ad0185b377acd727e49d21b88f17efab0e000701ad01cef702000601ad019121ad200d9d06001a01ad01ba01020000000da12bc1098609cee3f2b3a10786c9a0d8e5039aa1a6918b01f693fda3ed0180f896fab33acdf394dd239591f2eb0bdcb0d0f90ab1fafccd09c1e79fe503bba8feef0395f7dff70289feffa978f3f487448a86c525ffedcf5e000901ad01a2e6d303000601ad01b1ef77d0e327f0a121b88f17f6c70e000801ad018301000601ad01a521ad200da106001a01ad01b5010006038401a32bc3098609d09dc7ffa30787d1b4e5ef039adf97ffe101f6b98eb38701818bd0d7d93ad6deedd7239ab8f5810bde92fcab0ab3c3cda709c39efaef03bbebef8d0396b4fea5028aa78fbb798692d54f000501d70185cbad03000901d701a3ccb903000501d70193c88d77e2e927f6a321b88f17fa950f000701d701d0c902000601d701af21ad200da306001a01d701b3010100001004051602220e11010e000509f401101c02031702140000003310051e0c181b0219131503050118000c06e301ad2bcd0986078cfa99a7a1039d94d1a98f01f7f2e3ff890181ecf1aa973b82f9aab923b4fbffef0be6fed5a50abbaee0e909cab5c2a103bebaa0a30398e7968b01f5a4a6ed79e1abdb448a86c526a2a08312c8c7cd09dceed305a7c9b702d3c18b0194b7a378bd872894ad21b88f188c9b71000701a401d3a702000501a40142e121ad1f0dad07001a01a401a701000601a401b92bd909860793ab91f5dd03a087fcc19301f9d1cadaa50182e1cbd9fb3bb7ffc09523d4e68cf30bf1ccd9d10ac4e2c58531000601a401c1cbc1d704000701a401b7b2fb03000901a401c2faa303000a01a401b6850195bcd70188ef9f5bedc528b8b918a1ef13000701a401d6cb02000601a4019d21ad1e0db906001a01a4019901000508c0010dbb2bdb09860794b3a682e703a0c5eeafe901f9f6dbe9bf0182f585b7a13bc0eb998f23da8d8f890bf3af85830ac6ab95df32000601a701c28eb1f504000601a701b0d1d2a104000901a701c6cd9903000901a701c0f8df0195d2f5018983cd5bedc528bebb18a5bd14000701a701d79102000601a701a721ad1e0dbb06001a01a70197010100000e8d02000dc52be509860799dc8ac49903a2fba7d99701fbb0b1b5c10183d6a689df3bed85d5f123f4d099f70bfc9addfd0ace96a9a13b000601a101c4dce38b04000601a101b1d4eedf04000901a101d8ebe703000901a101c3c6a10196c28b0189e9b35bedc528dcc518b7c314000701a101d9ef02000501a10143d921ad1e0dc507001a01a1018c010200000e8502000dcd2bed098603a4f2ef93ef01fcc4f5f2a90184a48cfef73c90b4b9d92489eca2cf0c83a48bc50ad4b8ec8935000601ca01c6e8a48304000601ca01b2bdebf704000901ca01e7b7bf03000901ca01c5d18901979b83018abaeb5bedc528f4cd18c5fb14000701ca01dc8702000501ca01448121ad1d0dcd07001901ca010e840102000006100107120c37030131030b01040204100000001b0219202501010724010405080d28000c01ca01d32bf3098603a6acc4dff101fdb4a99ff70184deba96e93caaf7c4c72499e1a9910c88cb8ddb0ad992de972b000601c401c8b0f4dd04000701c4018cc9e903000901c401f2b0a103000901c401c799970197dddd018af7f55bedc52986d318d0e514000701c401ddd902000901c4011d0dd303001a01c401fd010100000f0402080124310201013706070202021000000010020103011819120b01180d1d190e28000b01cc01d92bf9098601fea3dccdc5018598e7aedb3cc5bacfb524a9d6afd30c8df28ff10addecd0a525000601c601c9f9c5b704000601c601b3dba7db04000801c60118fda98304000901c601c8e1a50198a0b7018bb4ff5bedc52998d918dbcf14000701c601dfab02000901c6011c0dd903001a01c601f7010100000511020518131404010101010118120606110101140000007303143303100201020219110216020302011230000a0199010ddf2bff09860185d394c6cd3cdffddaa324b9cbb6950c939992870ae2c6c2b307fd96e28b03cbc2969102d4b2a0d901b4aa85cd5ceae68130d0a99f1988a1e50da1c5b7069897ef03caa9b30198e391018bf2895bedc529aadf18e6b90d8fd306d88303c5bf01e9bb7aa537cb21ad1b0ddf0b8f0a970983038101e701a5694d372321150f0b07050301130df10101018f00290101000100
      (by decide) ⟨835, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1423,1,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block52 (.nil))
      36 2789 0x504af01ed02000c9f2abf098620c7939ea1c713c4a592949108f0bfb6e69f06c1b78686db02faeabcf7b501e3a6a4c7d37787eeca8d368f9afee320bca9e5d50ae9b8ccc709cc89fef308e4c1ffdb0399adffd102f6ebaac901f5cee6975a000501b9014afbeef5259bba9314b986fd0adaeba305a8bf9514000601b9018cd17195d924e99f21b88f168bf90e000701b901acbd02000601b9019b21ad220c9f06001a01b901ec0100060bb701a32ac3098620d1e4e7a4ab13cad68ae2cd08f3b2e1fea306c3c7aea0ef02fbe6a0d4e101e3f0c6e68777aee284d936a0f2b0d720c6f7ea810aecfda3ab09cf9ba0a708e7b1b5ef039ab3e08d02f7e5e7a501f69f86bb56000601b60194aea125a7cec714bfde890adeab9705aa9dc113000501b60188b98d7195d924f5a321b88f1693950f000701b601adc902000601b601af21ad220ca306001a01b601e50100050bb101d902000cab2acb098613d7b7fbffc508f999b8aeab06c7e7fed59702fddde88fb901e5858ba2ef77fcc8f9f136c4a194bf20dc93f2d90af486d0f309d5bde38f08ed90a297039cbfa18502f9dae0dd01f7bfc78354000601ba01c5acf925bff7af14cd8ca10ae5aaff05adda9913000601ba0192857195d9258dab21b88f16a1cd0e000701ba01afe102000601ba01d721ad210cab06001a01ba01d801020000010700810fd302000caf2acf098613dde8f4ce8108fc8ce3c6af06c9f8a6efab02fed9cbece501e5cfadc1a378a3bcb4bd36d5f8c6b320e6e1f7850af7cba7d709d8cf84c308efffd8ab039dc581c102fad59db901f88fe7a75e000501b6014bddeca525cc8be314d3e3ad0ae8eaf305afb8c514000501b60189bec17195d92599af21b88f16a8e90f000701b601b0ed02000501b6013deb21ad210caf07001a01b601d201000501b601bd02000cbd2add098613f4949ae0d30986a0badabd06d1b1b3caf103828ae8f3bf01e7d3a5abd979abd0c1c73793eab589218bf3869f0b83fbd7b509e3cbb9b908fa85d5f103a199939302fe81f1fb01faa8d8a554000601b601b3c9ff25f6d39914eb94970af58ac905b5c2df13000501b6018ada937195d925c3bd21b88f16c28b0f000701b601b4d702000601b601b121ad210cbd06001a01b601bc01000501b601b702000cc12ae1098613fac593af8f098993e5f2c106d3c1dbe585038386ccd0eb01e89dc7ca8d79d2c3fc9337a5c1e6fd2196c18acb0b87c0ae9909e6dcdaed08fcf58c8503a29ef3cf02fefcaed701faf8f8c954000601b601cc89ab2682e7cd14f1eba30af8cabd05b7a18b13000601b60186cf7195d925cfc121b88f16c9a70e000701b601b5e302000601b601c521ad210cc106001a01b601b601000501b601ad02000cc72ae7098614848ec8a4e9098dc0e6d6c706d6da988ca30384c0a29ced01e98cfaf7db7a8cf1948537c084f1eb21a6b6918d0b8ce7b0af09ebb6ccfb09819c9da303a3e7c4a90380b489e101fbf1a8ff54000601b601f0e8ad2695869b14fbedf50afdeaab05b9eecd13000601b601c9a971a4d525e1c721b88f16d4910e000801b601b501000601b601e321ad210cc706001a01b601ac01000501b601ab02000cc92ae909861487a784cc87098efabca2c906d7e2ac99ad0384fe948bc301e9b28c86f57aa0aaf1ab37c8f0cae521abdd93a30b8ec9dbe109ecff9dd50982d3f8ad03a4aab4c70380f1a88f01fc99b99154000501b6014cfd8883269b90b514ff99bb0affcaa505badde314000501b6018bdfc771b6db25e7c921b88f16d7df0f000701b601b7fb02000501b6013eed21ad210cc907001a01b601aa010200000fa502000ccd2aed0986148dd7fd9ac30991ede7bacd06d9f2d4b3c10385f9f7e8ef01e9fcaea5a97ac79eabf737dac7fcd921b6ab97cf0b928eb2c509f090bf890985c3aec103a5b095830381ebe4eb01fce9d9b55a000601b30195c7af26a7a4e91585f0c70b838a9905bcbc8f13000601b3018c8371dae725f3cd21b88f16defb0e000701b301b98702000601b3018121ad210ccd06001a01b301a401000602e901d32af309861497a1b2909d09969ae89ed306dd8b90dadf0387b3cdb4f101eaebe1d2f77b81cbc3e937f58b87c721c6a09e910b97b5b4db09f4eab1970989eabfdf03a6f8e5dd0383a3bff501fde289eb50000601b601baa6b126b9c3b7158ff3990b88aa8705bf89d113000601b601cedd7290f92685d321b88f16e9e50e000701b601bad902000601b6019f21ad210cd306001a01b6019b010100000f9902000cd52af50986149ab9eeb7bb0997d4bdead506de93a4e7e90387f1bfa3c701eb90f2e2917b9585a18f37fdf6e0c121cbc7a0a70b9997e08d09f6b381f1098ba29ae903a7bbd5fb0383e0dea301fe8a99fd5a000601b301c6c68726bfcdd115939edf0b8a8a8105bff8e713000501b3018ce4fb72a2ff268bd521b88f16edb30f000701b301bb9f02000601b301a921ad210cd506001a01b3019801020000000cdb2afb098614a483a3ad95099c81becedb06e1abe18f870389ab94efc901ec80a68fdf7bcfb2b9813898b9ebaf21dbbca6e90b9ebee2a309fb8cf3ff098fc9ac8703a984a6d5038598b9ad01ff82cab357000501b3014deba58926d1ec9f159da1b10b8fa9ef05c2c6a914000501b3018da7d572d991269ddb21b88f16f89d0f000701b301bcf102000601b301c721ad210cdb06001a01b3018f01000601b301e52b85098614b3fdd0f1ab09a3a1eacae506e6d4c5d0b9038be0ce98f701edb9fbdbe17cb0d38bbf38c4d4a89121f5ffb1d70ba7aabb9d0a82f887c10996dff3b903abd2d7eb0387cad1930280cb9b8d50000501b3014ea8c3b726f09fa108000901b301c6f29703000501b3018e96eb73b3af26bbe521b88f178aa30f000701b301bfcf02000501b3013ff921ad210ce507001901b3010f8102000601b301f92b99098614d3f2abf9d709b1e2c2c2f906f1a68ed39d0390cbc0ebd301f0ada6f3e57df394b0bb399d89a1d522ab85c7b30bb981ed910a92ceaec509a58d829d03b0efba97038caf80df0283dcbcc150000a01b301ad85a503000901b301cfc9f303000501b3018ff59774e7eb26f7f921b88f17aeaf0f000701b301c58b02000601b301dd21ad210cf906001a01b301e701000504b7010cff2b9f098614ddbbe0efb109b68fc3a6ff06f4becafabb03928596b7d501f19cdaa1b37eadc1c8ad39b7ccacc322bafacdf50bbea8efa70a97a8a0d309a9b493bb03b2b88af1038de6dbe90284d4ecf751000a01b001bfa3f303000901b001d297b503000601b001b7f1759dfd2789ff21b88f17b9990e000701b001c6dd02000501b00140fb21ad210cff07001a01b001df010100000edb02000d832ba3098609b982eebf8306f6cef394cf039380fa958101f1e6fcbfe77ed4b582f939c9a3deb722c5c8d2a10bc1edc68b0a9ab9c28709aca3c9cf03b3bdebad038ee198c50285a58d9b0191f0fbdd448a86c527cbb8a761000901d401d3f5e103000601d401e4ad75c28927968321b88f17c0b50e000701d401c7e902000601d4018f21ad200d8306001a01d401da010200001b27120b01030610021b15010c0000001603051e0f0f16090302182902060e24000a01b3010d852ba5098609babcc48b8506f7d787a1d90393beec83d701f28c8dcf817ee7eee09f39d28fb7b122caefd4b70bc3cff1bd0a9c8292e109addba4d903b480dbcb038f9eb6f30285cd9dad76f4c7c3448a86c525afcdab12c8c7cd09dceed305d4e4f702d3c18b0190facb75d48f279c8521b88f17c4830d8fd306d88303c8af01e9bb7aa5419921ad200d850b8f0a970983038101e701a5694d372321150f0b07050301130ed7010101a9003f0101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1423,1,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block53 (.nil))
      28 2471 0xbbf29df09861ec7edc5dee712ab8ec3b8f108aaefaaa5bf068eafc192fb02e3cfe3b79501d5afeeedf36fe29bcbed32e6e9d1831ebdd8fdb50a94c8a9e70980ebdd93089fcfebfb0380a3f4b102dfeff9a901e6c8dfb768e6f19946affed522f7d0b31398dcdd0a86edc304fee6f502d3c18b7fe1b167d9bd22c8bf21b88f14ded909b6d7068feb03929d018c000601bb01bb1ec5220bbf06001a01bb01a701010000119102000bc929e909861ee2b9bca5e112bb88f0fd8708b28fd6a1c90693d8a5d4ad02e6859ce0c301d6e9c4b9f570c3bc9eab3393848de51ed89c88a30a9db482e10988d6f0d508a6e6b3ad0382f2a5c702e2a2918f01e891b09169c28a9f46ed9d83239683b513a9b6bb0a8fcda5058392e378000601bc01d0c768b3db22e6c921b88f14f0df09bef1068feb0394fb17000601bc01ed1ec5220bc906001a01bc019001000501bc018d02000bcb29eb09861ee7e2a0e79312bea1ada4a508b3c9abedcb0694e0b9e1b702e6c38ecf9901d78ed5c98f70d6f5fbd1339befe6df1eddc38ab90a9f96ae93098a9fc1af08a89e8eb70383b595e502e2dfafbd01e8b9c0a35a000501e70146f9bcd9239c8dcf13ace2810a91ad9f058481f914000501e70180e6e568c5e122eccb21b88f14f4ad09c0c3068feb0395c118000501e70139f71ec5220bcb07001a01e7018c0102000011080112061008052404020118180d090201120000001303020210061b2e280a130302010e2a000a0ae2010bcf29ef09861ef2b3e9e9f712c4d2a5f2e108b6bcd785cf0696f0e1fbcb02e7bef2acc501d7d8f7e7c370fde9b69d33adc798d31ee8918ee50aa2db84f7098db0e2e308ab8dc4cb0384baf6a102e3d9ec9901e989e0c757000601b90191fc8523a8a28313b3b98d0a94ed930585e0a513000507be018193a168e9ed22f8cf21b88f14fbc909c3e7068feb0396cd01d5e36ffd3a8b1ec5220bcf24001901b901118302000601b901d129f109861ef7dcceaba912c7eae299ff08b7f6acd1d10697f8f688d502e7fce49b9b01d7fe88f6dd7191a393c333b6b2f1cd1eedb890fb0aa4bdb0a9098ef9b3bd08acc59fd50384fde6bf02e4978ac701e9b1f0d956000601b9019e9bdb23aeac9d13b6e4d30a96cd8d0586cfbb02e3a0d50181a9bf7195d922fed121b88f14ff9727000701b901979302000601b901951ec5220bd106001a01b901ff01000509a9010bd529f509861f82ae97ae8d12ce9bdae8bb08bae9d7e9d5069a899ea2e902e8f8c7f8c701d8c8ab959171b896ce8f33c88aa3c11ef88695a70aa882878d09928ad4f108afb4d5e9038683c6fb02e591c7a301ea8290fd57000601bc01b6db8723bac0d113bdbbdf0a9a8d810588ade702e49ae90181d5fb7195d9238ad521b88f1586b327000701bc01989f02000601bc01a91ec5220bd506001a01bc01f70101000010eb02000bdb29fb09861f92a8c4f2a312d7e58fde9508bf96d8cddb069da1daca8702eab29dc4c901d9b7dec2df71f2c3e68133e2cdaeaf1f87fb9be90aada989a30996e4c6ff08b3dbe7870387cc97d502e6c9a2ad01eafac1b360000501d40147dbba8923ccdf9f13c7beb10a9facef058afba902e5d287018298d57195d9239cdb21b88f15919d28000701d40199f101e9bb6ffd3ac71ec5220bdb0e001a01d401ea010200000703181105191603181315030212000b04e10110d302000be72a8709861fb29d9ffacf12eaf7f9c9c908c7f0da95e706a3d2d398c302eda5c8dccd01db96c59dfb72e79e95e53497d3c48b1fa7e5a8ed0ab7f78dcf09a098ab9b08bcaa89c3038addb98902e9b8d8c101eceba29f5b000601bc01a4f88d23f19cbb13dbc3d50aa9eccb059096ad02e8c0c301839e897195d923c0e721b88f15a6f127000701bc019d9502000601bc01831ec5220be706001a01bc01d20102000010bb02000bf32a9309861fd291fb82fb12fe8ae3b4fd08d0cadbddf306aa83cbe6ff02f098f3f4d101dcf5abf99773dbf8c5c934ccd9d9e71fc7cfb5f10ac2c591fb09a9cc8fb708c4f8abff038deedabd02eca88ed501eedc838b60000501b90148eeb6912495d9d713efc8f90ab4aca70595b1b114000601b901a3bd7195d923e4f321b88f15bcc50e000701b901a0b902000601b901bf1ec5220bf306001a01b901ba010005069d010bfb2a9b09861fe7b58d88c3138aecd4d1f508d6b1b28dfb06aea49c9ba702f290bbafa901de89f0b5ff74a9dfbae134f088bdcf1fdcebbec90ac9cebfc309afeed29f08cad798a7038ffa9bb502ee9d888d01effcc3d357000601eb019fb4e924ae82bf13fcf7910abbac8f0598ee8913000501eb0184fcb57195d923fcfb21b88f15cafd0f000701eb01a2d102000501eb013be71ec5220bfb07001a01eb01ab01010000230b0115041821060403021805110f0404020101140000001003040b0e3f04052d03030f03020101102e000a05f2010c872aa709862087a9e890ef139dffbebda908df8bb3d68706b4d594e9e302f583e6c7ad01dfe8d7919b759eb9eac535a58ed3ab1ffcd5cbcd0ad49cc3ef09b9a2b6bb08d3a5bae303938bbce902f18cbea101f1eda4bf57000501b90149e8f2ed24d2bfdb1490fcb50ac5ebeb059e898d14000601b90181e97195d924a18721b88f15e0d10e000701b901a5f502000601b901a31ec5220c8706001a01b9019501000504b2010c8d2aad09862097a495d58513a7c8f3b38308e3b8b4ba8d06b7edd1918102f6bdbc93af01e0d88abee975d8e782b735bfd1de99208ccad28f0ad9c3c68509bdfca8c908d7cccc810394d48dc302f2c499ab01f2e5d4f557000601c0018dd1ef24e4dea9149aff870acb8bd905a0d6cf13000601c001c4c37195d924b38d21b88f15ebbb0e000701c001a7c702000601c001c11ec5220c8d06001a01c0018b0101000001070081108502000c912ab1098620a1f5ded7e913adf9ec81bf08e6abdfd29106b9fdf9ab9502f7b99ff0db01e1a2acdd9d75ffdabd8335d1a9908d209798d6bb0add889ce909c18dc9fd08dabc82950395d9edff02f3bed68701f3b5f59964000601b901a6919b24f0f2dd14a1d6930acecbcd05a2b4fb13000501b90186f0ff7195d924bf9121b88f15f2d70f000701b901a8d302000601b901d51ec5220c9106001901b901108401020000000c972ab7098620b1f08c9bff13b7c3a0f79908ead8e0b69706bd96b5d2b302f8f2f5bcdd01e291e08aeb76ba87d4f535ebec9afb20a78ddcfd0ae2af9eff09c5e7bc8b08dee393b30397a2bed902f4f6b19101f4aea5cf0191f0fbdd4acaf09d258391ab14abd8e50ad3ebbb05a582bd02d3c18b0187b3d97195d924d19721b88f15fdc10d8fd306d88303aaa501e9bb7aa53cf321ad220c970b8f0a970983038101e701a5694d372321150f0b07050301130ff9010101bd00350101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1423,2,true⟩],1619,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 206 0xf9d02000506019b010005060191020100000f830700050601e90100050601e10100050601db0100052001d9020601010118301003021b180d040202010102121500052401bb0100050601b70100050601b50100051801a902280c141326023e0901020a050200000e9b13000506019901000506018f020100000e85020100000dff020206191817750301130e1b010b010e1d00051801f9025a020201011d0d020202010c0109010210050200000df3020302011918150377012705040301120101011205022f00430101000100
      (by decide) ⟨809, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1303component_02Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1423,2,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block55 (.nil))
      37 207 0x10f90200050601ed0100052101d502071830040d020203182403020105010110051015000501830110bd0200050601ad0100051e0197021d051a151201140302040318180d0a021005020000108d020100001087020412011918181501020b0b171b010e0510853200051d01fb0100051d01ef02540615020117050d040318010c050fed1200052301e70100050601db0100051d01d50215021b0e180a18230d080f020c050fd3020300000fbf1800050601b70100050601af0100050601ab020100000fa502010900490101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1423,2,false⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block56 (.nil))
      24 165 0x12950200050601910201000012850700053e01f7021a050203120611060118200f120711060101120511f51800051b01e3021a04041a1823030a0a0e160112060101100511e11600052701d90100050601d30100052101c502081a150f0518040201180b0b040c0407100511c30203000011a91c000506019301000506018f020100001187021e1305190f0206051c09070d09030e05020000118102011f002d0101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1423,1,true⟩],1619,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 215 0xf9d02000506019b010005060193020100000f850700050601e90100050601e10100050601dd0100052201d9020f0802031c100806080a1818110403090b030101141700052a01bd0100050601b70100050601b50100051e01a9021902030119182c18040d080309070811000664010e9b02000506019901000506018f020100000e87020100000dff020402040c0a0314042e01011701210404071f00071a01f902111d021825060201010104080c1503090f0112050200000df3020402010f010f110474171921070305011005022f00430101000100
      (by decide) ⟨809, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1423,1,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block58 (.nil))
      37 209 0x10f90200050601ed0100051f01d5021a01011810051f13330b030302040e051013000501870110bd0200050601af0100051e0199021c03311e0607020314041703070c03011005020000108d020100001087020601181601150a0704050101360f0301100510853400051d01fd0100051d01ef02080b051a121e16062b1602020c050fed1200052501e70100050601db0100051f01d502070711161703151917030b0502070e050fd3020300000fbf1a00050601b90100050601af0100050601ad020100000fa702010900490101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,false⟩,⟨1423,1,false⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block59 (.nil))
      24 182 0x1297020005060191020100001287020a0c1b0317311217170601020c0512851800051901f70207051a070d011b170b0e2a0303010e0511f51400051901e3020604072e72171b060412100208010e0511e11400052701d90100050601d50100052101c50218011f0e010207220619080e0b0d0201100511c30203000011ab1c000506019301000506018f020100001187020a0402010f0a4602184205480b0c020207040a0214050200001183020125002d0101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,false⟩,⟨1423,1,false⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block60 (.cons rankEight1155Head1303component_02Block57 (.cons rankEight1155Head1303component_02Block54 (.nil))))
      20 1449 0x129302000b9329b309861dd2eca2c09b11e4f494d9dd0cdaaeb3ade7088afacf9d9305f6fc86f39f02d8fe9ab4b101cefef69fb76cb6a5c7a931a4a8ac871dc8fecdd109edd4ef9b08deadedd7088086989f02f4e4cf9d02d5acddb501dfd5fcab0192a5baa94ac7a9b921f1eff714aadce10ad3aabf069ab4f302f3e8d77bf89d71beb564ccb921c49321b88f148fa50992cb0193000501c1019901000601c101df1ec5240b9306001a01c1019201000607de019529b509861dd8958781cd11e88cd180fb0cdcd295a5a1088cb4a4e99505f8849b80a902d9bc8ca38701cfa487aed16cc9dfa4cf31ad9485811dcea5cfe709efb79acd08dff6beb10881bdf3a902f5a7bfbb02d5e9fbe301dffe8cbd0192bfd9cf4ad4d9bf21f7fa9114aeafd70ad59f89069bc3b502f4abb17c8ebb71d2e364debf21ca9521b88f1492f309949d068feb0386df0194000601bf01e91ec5240b9506001a01bf018d0101000001070081000b9929b909861de2e6d084b111eebdc9cfb7088fa7d0819905fa94c39abd02dab7f080b301cfeea9cd856cf0d2df9b31beebb6f51dd8f3d49309f2fbf1b108e387dfe50884ada9bd02f6ad9ff702d6e4b8bf01e0ceace10192f4989b4aefb9cb22848ec514b5d5c30ad9889d069de0b902f5b0e57cbaf771fbbf6582cb21d69921b88f149a8f0997c1068feb0387eb0199000501d10137fd1ec5230b9907001901d1011283010100001a121b0c0148170109020d010c13000b01cf019f29bf09861df2e0fdc8c711f886fec5910893d4d0e59f05fdacffc1db02dbf1c5ccb501d0dddcfad36daafff78d31d9aec1e31de8e8dad509f8a2f3c708e7e1d1f30888d4badb02f7f5f0d102d89c93c901e1c6dd970193c2f68d4b97c9dd2296ad9314c0cea50adee5fb06a18bff02f6f8f37cfdd172b8c965b8dd21e89f21b88f14a4f9099cb7068feb0389bd018e000601cf019b1ec5230b9f06001a01cf01f301010000140301243048110401030a10000a068b010ba729c709861e88848fce8f1284e8efe2890899bba795a70681cdcff68302dde98d878d01d1f2a1b7bb6df8e6eca531fcdda5cb1dfe84e3ad09ffaca18f08ee8494db088eb3a78302fa81b1c902da918d8101e2e79ddf0194abf3a54bcd89f522aed5fb14cf99fd0ae6b8a306a5c68702f983db7dd6c9738a816680f52280a721b88f14b3b109a2ff068feb038bd5018f000601be01c31ec5230ba706001a01be01df0101000011d702000bab29cb09861e92d5d8d0f3128b99e8b0c5089caed2adab0683ddf8909702dee4f0e4b901d2bcc3d5ef6e9fdaa6f1328eb4d7bf1e88d2e7d90a82f0f7f308f195b68f0891a2dd9702fb87928502db8bc9dd01e3b7be830194e0b1f14be7ea8122baeaaf14d6bfe90aeaa1b706a7e38b02fa898f7e838573b2dd66a581228cab21b88f14bacd09a6a3068feb038ce10198000601bb01d71ec5230bab06001a01bb01d6010005038b010bad29cd09861e97febd92a5128eb2a4d7e3089de8a7f9ad0684e68c9da102dfa2e2d38f01d2e1d4e5896eb39484973297a0b0b91e8df9e9ef0a84d3a3a508f2de86e90892dab8a102fbca82a302dbc8e88b01e3dfce950194fad1974bf59a8722c0f4c914da92df0aec968106a8f1cd02facbe97e99a373c78b66b7872292ad21b88f14be9b09a7f5068feb038da7018f000601d001e11ec5230bad06001a01d001d101010000080d012e100c15170416020216010e14000701bf0111c302000bb329d309861ea7f8ead6bb1297fbd9cdbd08a295a8ddb30687fec8c4bf02e0dcb89f9101d3d18892d76eedc19c8932b1e3bba71e9deef0b10a89faa5bb08f7b7f8f7089781c9bf02fd92d2fd02dd80c39501e4d7fecb67f9b9c545e6c0d122d393971384d7b909fcade704f9cbf102d3c18b7edbfd66ed9922a4b321b88f14c98509aceb068feb038ef901d5e36ffd38ff1ec5220bb30b8f0a970983038101e701a5694d372321150f0b070503011311c2010201b800210101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1409,1,true⟩],1639,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2286 0xf8102000cf92b8b098614b9f0edf3b909a5f98f85f706e8d0a4d193038cd38581fd01edfecfe7cb7cd4ceb09538d580dbdb21ffe6ea9d0baaccf8df0a85eb80eb09a58d829d03acceaaf9038caf80df028195b3af55000901ba0126fbbe8b04000901ba01c8bfdd03000501ba018ebff974e7eb26f7f9218e8117aeaf0f000813a7018b01000601ba01dd2183210cf906001901ba010f8001020000010700810ef902000cff2b91098614c3ae9bd2bf09aaa0d2b19106ebe4dec695038e8af0e5db01eeecf6f09d7d8eb28a8338efa2b38d228fc7ebbb0bafeda3e90a8abefcfd09a9b493bb03ae94feff038de6dbe902828ccc995f000a01dd018dc5dd03000901dd01cb89fb03000601dd0181ff759dfd2789ff218e8117b9990e000701dd01c6dd02000501dd0140fb2183210cff07001a01dd01f8010200000601010201010101430277031a310e0000000b130f041808040c1601014404010e26000b05ee01832b95098614c9d78fbcc309ad90a9f8cd06edf2afe9c1038f85b8d2ef01efb6bbcba97db4f4c5f73980e3c2d9229a88c1cf0bb3adc0c50a8dcca58909aca3c9cf03af99b783038ee198c50282dc87b550000a01b60199cae903000901b601cce68f03000601b601ae8375c289279683218e8117c0b50e000701b601c7e902000601b6018f2183210d8306001a01b601f301000508b801f102000d852b97098614ccebc9b1c509aec895dcab06eef998bb97038fc2dcc9b901efdb9df8ef7dc895e3f13989c48abf229fa8ecd90bb58dcef30a8f92f98f09addba4d903afdbd385038f9eb6f3028383e5830190b9a0d343b4a8eb279fcdaf61000901af01cdd49903000501af018fc48575d48f279c85218e8117c4830f000701af01c8af02000501af0141992183210d8507001a01af01f00100050af401d302000d9d2baf098609bfe6a3899306fbcb808f9f0395a28bd8b101f394ba9bb77fafa4cba939f2cae88722deacf1d10bca8efb9b0aa1e2e9d709bef7e9d103b5f6a39d0394fda39b0286e0c8ab77b7c3e552000501ac01c4d3bd03000901ac01a19b8703000601ac01cc9d77acd727e49d218e8117efab0e000701ac01cef702000601ac01912183200d9d06001a01ac01d201000606fa01a12bb3098609c2d5fad0cf06fdd8d1b2cb03969cd3c5c501f3ddfef6c37fd5e7879d3a848bf7d322e8edc7e50bcdcf97f70aa4f091e309c1e79fe503b6fadba10395f7dff70287b083c777dbd3894e000501d601d080c103000901d601a2e6d303000501d60191f8a177d0e327f0a1218e8117f6c70f000801d6018301000601d601a52183200da106001a01d601cd0101000021082811030102240c0109060301050110000000221101202b02030c340305010c26000a0bdc010da32bb5098609c48de6b4ad06fedfba84a10396d9f7bc8f01f482e1a4897fe988a5973a8cecbfb922ee8df2ef0bcfafa6a50aa6b6e5e909c39efaef03b7bcf7a30396b4fea50287d7e19577eddadb4f000501ad01d5d78303000901ad01a3ccb903000601ad018ea377e2e927f6a3218e8117fa950e000701ad01d0c902000601ad01af2183200da306001a01ad01cb01000601ad01ad2bbf098609cba581a783078481c59ccf03998cab8d8101f5bacd87e70180c9aebaf93ab8cfa6b72388afcaa10bd88fee8b0aae988a8709cab5c2a103ba8883ad0398e7968b01f5a4a6ed78c880f543b4a8eb25f287cd57000808ff0105a7c9b704000508ff0192fcad78bd872894ad218e81188c9b0f000701a401d3a702000501a40142e12183200dad07001a01a401bf01000508fc010db92bcb0986078aaab986d3039bfc82d4bd01f7979b998b0181bcf5eed53aed92d59b23a7f1ccdd0be2d0c49f0ab7c082ab32000701a70195abb903000701a701b7b2fb03000901a701a489ad03000a01a70181ab019480b90188ef9f5bedc528b8b918a1ef13000701a701d6cb02000601a7019d21831e0db906001a01a701b101000502cb01af02000dbb2bcd0986078bb1a1d8a9039cb9a6cb8701f7bbfdc6d10181d0978ccf3af5f39d8123ad91f7e70be4b0d2cd0ab986d6b135000601a401bdd7c7bb04000601a401b0d1d2a104000901a401a7d7d703000901a401bcc3b1019496bb018983cd5bedc528bebb18a5bd14000701a401d79102000501a40143a721831e0dbb07001a01a401ae010006059301c52bd709860790d3acf0d7039eebda9bf901f8f3e9aaaf0182b0bda2b13ba1d683ff23c7b3cf990bed919ab30ac0e7facf31000601a701c0a2d3c504000601a701b1d4eedf04000901a701b9dfa903000901a701bf8dcf019584c50189e9b35bedc528dcc518b7c314000701a701d9ef02000b01a701c501001a01a701a3010100000e9b02000dcd2bdf09860794eecfb7af03a0e0e9f6a101fa86f2e0c70182fdc29a993bc4d8a39723dcb4fbc10bf491d3eb0ac782cae73b000601a701c2abc3cd04000601a701b2bdebf704000901a701c898d103000901a701c195e70195dccd018abaeb5bedc528f4cd18c5fb14000701a701c0ed02000b01a701cd01001a01a7019a01000501a7019502000dd32be5098607988389acb103a298d5d9ff01faf599e9990183b7a5f4873bdef9fac923ec95fcdf0bf9b1fef50acbd6c6f935000601a101c3f297d304000701a1018cc9e903000901a101d383cf03000901a101c2dbf901969ed3018af7f55bedc52986d318d0e514000701a101c2b302000901a1011e0dd303001a01a10194010200000e8f02000dd92beb098603a3d0c1bddd01fbe3c0f1eb0183f189cdf53bf99bd1fb23fbf6fdfd0bfed2a9ff0ad0aac38b07f390e4c503c5b8ebd902d185cc9701b3dba7db5bf5f1ef30938af118ddeecd0d90ebd90690b2a103c4a28b0196e0d9018bb4ff5bedc52998d918dbcf720007019e01c3f902000b019e01d901001a019e018e01020000000ddf2bf1098603a588ada1bb01fcd1e7fabd0184aaeda7e33c93bda9ad248bd7ff9b0c83f2d5890ad4febf9d09eea6a79b03c6ffbfdf03a4e28d8901fcbaee9f7c8bbff743b4a8eb2488b4a912b196e309d0cefd04b0a3f302d095c50197a2df5bedc529aadf18e6b90d8fd306cfcd03c5bf01e795798b378521831d0ddf0b810a970983038101e701a5694d372321150f0b07050301130e87010101a100370101000100
      (by decide) ⟨819, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1409,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block62 (.nil))
      30 2482 0x120207030505261815032a060d080301100000002301131d151701171b01020e08010e2300050101070a950100000c912aa309861ff9a4f1a3871395c9aaaed108dba1aac3df06b1ede3ba9b02f3e0b8ebf501df86d5a79374eb8e9acd358de3c6a31feed5aa950acfc78e8709b590eeb308dabc82950391dafa9102f3bed68701f183afd759000601b901a6919b24c2b9d314a1d6930acecbcd059be3d513000501b90185c79170879724bf91218e8115f2d70f000701b901a8d302000601b901d52183220c9106001a01b901a101000601b901972aa9098620898b92ec91139f86d88dd708dfc8edeef906b5829daf9d02f598a4cfd301dff4fcafe575a4f1f4bb35a8859dd51ffeb6abb30ad4e7b99109b9e4eac508dee393b30393a1ce9702f4f6b19101f1fac8c156000601b901caf09d24d4c1a514abd8e50ad3ebbb059eadf313000601b901899770879724d197218e8115fdc10e000701b901aaa502000501b9013cf32183220c9707001a01b901970100060bbe019f2ab10986209e93bfcdc913abd8bfe1df08e5a89cfdf106b99dbff5f502f78db4a9fb01e18885e5fd75f1f6eca335cb87bced2093b7d7db0adbe7f2c909bfffbadd08e4c1ffdb0395aabe9f02f6ebaac901f399bef956000501bc014afbeef524eccbbd14b986fd0adaeba305a1e69b14000501bc0186e19f70879724e99f218e81168bf90f000701bc01acbd02000601bc019b2183220c9f06001a01bc018901010000108302000ca32ab5098620a8d7d5fea513b281b3cbe308e897f4c5ad06bbab9199a102f887fc978f01e1d1cac1897698b9a89735dcc8ccb9209df8adef0adfa88fa509c38ce2e908e7b1b5ef0396aef6a302f7e5e7a501f3e8fa9560000601b90194aea124f8d0c914bfde890adeab9705a3c2af13000601b9018da370879724f5a3218e811693950e000701b901adc902000601b901af2183220ca306001901b901108202000602f501ab2abd098620bde082dfdd13bed39b9feb08edf7a3d4a506bfc6b3dff902f9fd8bf1b701e2e4d3f7a176e5be9fff35ffcaebd120b2f9da970ae6a8c8dd09c9a7b38108ed90a2970398b7e6ab02f9dae0dd01f587f0cd56000601bc01c5acf92590dae114cd8ca10ae5aaff05a6fad713000501bc0187e5ab708797258dab218e8116a1cd0f000701bc01afe102000601bc01d72183220cab06001a01bc01f501000508c201ef02000caf2ac1098620c8a49990b913c4fc8f89ef08f0e6fb9be106c1d48583a502faf7d3decb01e3ae98d2ad778c80dbf336918bfb9d20bdbab0ab0ae9e8e5b909ccb4db8d08efffd8ab0399bc9eaf02fad59db901f5d7abe95a000501b3014bddeca5259cdfed08000901b301a8d6eb03000501b3018891af7087972599af218e8116a8e90f000701b301b0ed02000501b3013deb2183220caf07001a01b301ee01000604a201bd2acf098613db8ba4bcfd08faededd5f306c983e1beff02fea4cf9cd101e5afc991977892e9adc936ceaff1e720e29cddf10af689c9fb09d7a3a7b708fa85d5f1039d8be2bd02fe81f1fb01f7edbb8b5000050789014cb3c9ff25c6f1d708000901b601aed9b103000601b601abbd70cab725c3bd218e8116c28b0e000701b601b4d702000601b601b12183210cbd06001a01b601d701000801b601000cc12ad3098613e1b498a78108fdddc59daf06cb91b2e2ab02ff9f9789e501e5f98deca378b9abe9bd36dff181b320ecddb4850af9c9e6d709dab0cfc308fcf58c85039e909ac102fefcaed701f8bcf6a770f8e4a956000501b901d2f6e303000901b901b0b5c503000501b90189d7c170eec325cfc1218e8116c9a70f000701b901b5e302000601b901c52183210cc106001a01b901d1010103000708bc01c902000cc72ad9098613eaf1c6868709828588c8c906cea5ecd7ad0380d782edc301e6e7b4f4f578f38fc3ab36fa92d8e520fcbeb5a30afeea91e109df84cbd509819c9da3039fd6eec70380b489e101f9b48f9171aefb9f58000501b201e4feb503000901b201b2ffe303000601b20199c771a4d525e1c7218e8116d4910e000801b201b501000601b201e32183210cc706001a01b201c8010006049a01c92adb098613ee85fffb890983bcf4aca706cfacd5a983038194a6e48d01e78c97a2bb7986b0e1a53782f3a0cb2181dee0ad0b80caa08f09e0cb9fdb0982d3f8ad03a0998ac90380f1a88f01f9dbecdf71c182f154000501b201eb80fb03000901b201b3eded03000601b201afc971b6db25e7c9218e8116d7df0e000701b201b7fb02000501b2013eed2183210cc907001a01b201c501010000000ccd2adf098613f4aef3e58d0986accbf3e306d1baa6ccaf03828eeed1a101e7d5dbfdc779acf39d993794b4b097218c9fb6c10b848abceb09e3d8c7e70985c3aec103a19dc2cd0381ebe4eb01faaba7fb71e5929543b4a8eb25f7868763000901b601b5ca8103000501b6018adbcd71dae725f3cd218e8116defb0f000701b601b98702000601b601812183210ccd06001a01b601bf01000502e901b702000cd32ae5098613fdeca1c493098ad48f9efd06d4cee0c1b10383c6dab4ff01e8c483869979e6d6f78737aed687c9219c80b7df0b89aae7f509e8acc3f90989eabfdf03a2e496d30383a3bff501fba2c0e554000a01b301898dd903000901b301b8949f03000601b3019dd37290f92685d3218e8116e9e50e000701b301bad902000601b3019f2183210cd306001a01b301b601000504a3010cd52ae70986148180dbb995098c8bfb82db06d5d5c99387038483feabc901e8e8e5b3df79f9f8958137b7b6cfaf21a1a0e2e90b8b8af6a309e9f397ff098ba29ae903a3a6b2d50383e0dea301fbca9eb351000a01b6018f909f03000901b601b982a903000601b601b3d572a2ff268bd5218e8116edb30e000701b601bb9f02000601b601a92183210cd506001a01b601b3010100000fab02000cdb2aed0986148abe89989b0990b3beadf506d8ea8388890385bbea8fa701e9d78cbcb17ab3dbeeef37d1d8a6e121b181e4870b90aba1ad09eec79491098fc9ac8703a4ed86db038598b9ad01fcc1b79d5a000a01ba01a197f103000901ba01bbccc703000501ba018bf5db72d991269ddb218e8116f89d0f000701ba01bcf102000601ba01c72183210cdb06001a01ba01aa01020000010700810f9d02000ce52af70986149aa4aae1a50997cad9a0cb06de8c8ea0b70387ee9de09901eb8ef8a08f7b948284d137fdbb8ddf21cba3bbb90b998be99309f6a8b8af0996dff3b903a7b892e50387cad19301fe888ba30190b9a0d343b4a8eb26bfa4cf12b196e309d0cefd05bff2f902d095c5018ce3e573b3af26bbe5218e81178aa30d8fd306cfcd03bfcf01e795798b3ff92183210ce50b810a970983038101e701a5694d372321150f0b07050301130f9c010201bd00390101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1303component_02Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1409,1,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block63 (.nil))
      29 2291 0x11e702000bb329c509861e81e2e3aa9512818888b2f30897e0e0f49d0680adadbbd102dda0a0a6df01d1c6c6cab96de1f49ae731f2a997e91df7e5c1bf09fda1eb9508ec988099089781c9bf02f9b2d5b302dd80c39501e2b8808566f6c5eb45e6c0d122a7c1f91384d7b909fcade704f3adff02dc8cbf7dbcb370879722a4b3218e8114c9850186000701d2018ef902000501d20138ff1ec5220bb307001a01d201e6010200001815052d030c03041d150305070803021016000b04d601bf29d109861ea1afa6bca9129482e3f0ff08a0afe7cad10686d6a1a5d502e08ff7ee9b01d3a394dbdd6ed5bbcec332a6ecc6cd1e97a7c3fb0a87e2c1a908f5bff8bd089fcfebfb02fcbffdbf02dfeff9a901e4a6b1d956000601bb01affed522cbd19d1398dcdd0a86edc304f8c2bb02defafb7ec0bf70879722c8bf218e8114ded926000701bb01929d02000601bb01bb1ec5220bbf06001a01bb01c9010005068f01b302000bc929db09861ebbd9deb68f12a3e985ba8908a7c782bda7068bf8acbe8302e2c2abbf8d01d4db80bfbb6fb5e1e4a532d2cfadcb1eb1c99bad0a90c3898f08fda19cdb08a6e6b3ad02ff8b89c902e2a2918f01e5ed85df5a000601bb01ed9d8322e9ddfb13a9b6bb0a8fcda504fce8ed02e1acad7faec970879722e6c9218e8114f0df26000701bb0194fb01e7956ffd39ed1ec5220bc90e001a01bb01b20102000011af02000bcb29dd09861ec0fbe9cebd12a6fdbfaf8b08a8feeea185068cff958fd902e2ffcfb5d701d4ffe2ed816fc983829f32dbaff5b11eb6e9c6b70a92a397bd08fee7f0e108a89e8eb702ffcda5cb02e2dfafbd01e694e3ad60000501e00146f9bcd922efe0c113ace2810a91ad9f04fdd6f702e1e9b77fc4cb70879722eccb218e8114f4ad27000701e00195c102000501e00139f71ec5220bcb07001a01e001ae01000507ca010c3101210f0e1a02050e0c0c000000040518140106110913240c090f010e1e000a0bfe010bcf29e109861ecbbfffff9912ada6b3998f08abeec5e8c1068f8ce6b38502e3fa97a2eb01d5c9a7c88d6fefc5be9332ecf184fd1ec1aa9ccb0a95e3b4990981f598ed08ab8dc4cb0380d1ddcf02e3d9ec9901e6e49ec957000601b80191fc8522fbe5cd13b3b98d0a94ed9304ffb38b02e2e3cb7ff0cf70879722f8cf218e8114fbc926000701b90196cd02000601b9018b1ec5220bcf06001a01b901a50100050bff010bd129e309861ed0e28b97c712b0baed8e9108ada6b1cc9f069093cf84db02e4b7bb99b501d5ee89f5d37082e6dc8d32f5d1cce31ec6cac7d50a97c3c2c70983bbecf308acc59fd5038193f9d102e4978ac701e78bfc9757000601bc019e9bdb2381e89313b6e4d30a96cd8d0580a19502e3a0d5018086d170879722fed1218e8114ff9727000701bc01979302000601bc01951ec5220bd106001a01bc01a101010000119902000bd529e709861edba6a1c8a312b6e3e0f89508b0968993db0692a1a0a88702e5b28386c901d6b7ced0df70a9a99881338792dcaf1ed18b9de90a9b83dfa30986c994ff08afb4d5e9038298b1d502e591c7a301e7dbb7b360000601b901b6db87238ded9f13bdbbdf0a9a8d810581fda902e49ae90180b2d5708797238ad5218e811586b327000701b901989f02000601b901a91ec5220bd506001a01b9019801020000000bdb29ed09861eeb8cc391ad12c0a18ed79b08b4bdccbef50695b5da9d8902e6e9eeeaa701d7a5f5d9b170e38cf1ef33a1b4b3e11ee0ec9f870aa0a48aad098b9d919108b3dbe7870383df85db02e6c9a2ad01e8d2d09d5d000501bc0147dbba89239ff4f113c7beb10a9facef0584c7c714000501bc0180f4db708797239cdb218e8115919d0f000701bc0199f102000501bc013ac71ec5220bdb07001901bc01118b0101000010f302000be729f909861f8ad986a3c112d39bea95a708bd8cd395a9069bdece878d02e9d9c6b1e301d982c3ead571d6d4a5cb33d5f7e2c51f80aea1c30aaae4e0c10994c589b508bcaa89c30386ecade702e9b8d8c101eac181f161000601bc01a4f88d23c4849513dbc3d50aa9eccb0589dc8313000501bc0181f8e770879723c0e7218e8115a6f10f000701bc019d9502000601bc01831ec5220be706001a01bc01f201000501bc01db02000bf32a8509861faaa5c9b5d512e696c5d3b308c5dbd9ebdd06a287c1f19102ecc99df99f01dadf91fbf972ca9bd9a7348abb91a91f9ff0a3ff0ab5a5b6d5099ded81d908c4f8abff0389f9d5f302eca88ed501ecafb3c55a000501bc0148eeb69123e893b913efc8f90ab4aca7058ef0bf14000501bc0182fcf370879723e4f3218e8115bcc50f000701bc01a0b902000601bc01bf1ec5220bf306001a01bc01da01000501bc01cb02000bfb2a8d09861fbfadf6978d12f2e8ada7bb08cbbb88fad506a6a2e4b7e902eebeadd3c701dbf29bb2917397a0d18f34adbdb0c11fb4f1d0a70abca5f08d09a487d1f108cad798a7038c82c5fb02ee9d888d01edcea9fd5a000601bc019fb4e924809dd113fcf7910abbac8f0592a8e713000501bc0183d4fb70879723fcfb218e8115cafd0f000701bc01a2d102000501bc013be72183220bfb07001a01bc01ca0102000010b502000c872a9909861fdefab9a9a11385e388e5c708d48a8fd18906accbd8a1ed02f1ae859b8301ddcee9c3b5748ae884eb34e280dfa51fd4b3d2e30ac6e6c6a109adafca9508d3a5bae3038f8fee8702f18cbea101efbcdbd160000501e10149e8f2ed24a4acf51490fcb50ac5ebeb0597bda314000501e10184d98770879724a187218e8115e0d10f000701e101a5f502000601e101a32183220c8706001a01e101b401020000410d2a08040c0f092f01021201040e0000000418241804032d06130502010c24000a01c0010c8d2a9f09861feee0daf2ab138fa0b6c4cd08d8b1d2fca306afe09296ef02f2e5f0fee101debd90cc8774c4cbded934fca2b6d71fe494d4810acc86f1ab09b283c6a708d7cccc810390d6c28d02f2c499ab01f0b3f4bb0190b9a0d34a8dd1ef24b6b4c7149aff870acb8bd9059a87c102d095c501859b8d70879724b38d218e8115ebbb0d8fd306cfcd03a7c701e795798b3cc12183220c8d0b810a970983038101e701a5694d372321150f0b070503011310a9010101b600310101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1409,2,true⟩],1619,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 173 0xfb90200050601b50100050601ad0100050601057f010f830200053901fb02041b181e05080202300d04040201010110050ef9020300000ef5020d09041f110c0c090807200d02040e08102e00052801f30100050601d50100050601cf0100051c01cd020b0d100f1d0c18181701020f07010e050200000ec11700050601b30100050601b10100050601a501000506019d01000506019701000506018f020100000e8902010900430101000100
      (by decide) ⟨809, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block66 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1409,2,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block65 (.nil))
      37 190 0x119b02010000118d0800050601f50100050601dd0100050601cd0100050601b70100054f01ab022e0218180b0a0201090e011107050e020301120502000010a5022f010e0a180b06050101042c0c0b0101100510a30206021f16021602303a0e18090f0602050804120504000010994a000506018b0201000010850700050601f70100050601f10100050601d90100050601d30100051b01cb020a1e3e04181309070d010a050fc9020300000fc7020100000fc102011e00490101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block67 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1409,2,false⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block66 (.nil))
      26 179 0x12c70200050601bb0100052101b7020403031107150201110513072d0f0904100512b50203000012ab1c000506019b020100001287022e1e24020703280a0a02030501020e0512851a00053b01fd0100051e01f702490201041d0806010a25010c01090102101300053d01e90100051d01cd020d090648081925020c0407020c0511cb0203000011b51800050601b10201000011a702120a450711320d01020206020c0502000011a302011d00310101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block68 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1409,1,true⟩],1619,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 198 0xfb90200050601b50100050601ad020100000f9f020204010720091701581903031929040410050f9d020300000f832200053901fb020b0602020214050d0b30301106020e050ef9020300000ef5020c1404110316081214010101013907060102122e00052a01f30100050601d50100050601cf0100051e01cd021f10350411030201191805010b04030110050200000ec11900050601b30100050601b10100050601a501000506019d01000506019701000506018f020100000e8902010900430101000100
      (by decide) ⟨809, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block69 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1409,1,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block68 (.nil))
      37 186 0x119b02010000118f0800050601f50100050601dd0100050601cd0100050601b70100054701ab0208051435171911050209080401010101100502000010a50212040201181105020a1d11102f020e0510a302120204102e5e1a1e1a07020c01010e05040000109942000506018b0201000010850700050601f70100050601f10100050601db0100050601d30100051f01cb020b07560a18170c010401040101020e050fc9020300000fc7020100000fc102012200490101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block70 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,false⟩,⟨1409,1,false⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block69 (.nil))
      26 197 0x12c70200050601bd0100053801b7020a0706011712070a260e0a1008190e0512b51400051901ad0203021830011106011807010d03190e0512ab02030000129d02010000128702090c0e10120e183002040a0503010e0512853300053c01fd0100051d01f902040601150a1b0183010a2008090f1000074101e90100051f01cd021207011e1104160510070e3a01010e0511cb0203000011b51a00050601b10201000011a9020a080307302c04111a0509010e010e0502000011a302011f00310101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block71 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,false⟩,⟨1409,1,false⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block70 (.cons rankEight1155Head1303component_02Block67 (.cons rankEight1155Head1303component_02Block64 (.nil))))
      21 1482 0x12c502000b8f29a109861da2fd99f3d911c897f5f8cf0cc5ecc1fadd07fdf3ccf18105edb2d1fdc502d4d199d0ab01ccb0dc96cd6b879dffd330d4df8bbd1d999fba8b09dddfe8d908d0a097ad07fd96e28b02f08add8f02d4b2a0d901dceceb890191f0fbdd49cef98321bb948d1489f2bb0ac291a5069897ef02ef90ad7ab08f7195d964a8ad21b88f218e81148889098fa7068feb03858d0199000601c101cb1ec5240b8f06001a01c101c401000604e2019329a509861dadc1b0a4b511cec0e9e2d30ccaaea6fda90880e3a4b8bd05efc0a3a0f102d5cbe1bdbf01ccfaa0f1d96bade0bbc730e6a09b891da3e0909f09e1a085b508d3adbfb9088086989f02f18f959302d5acddb501ddbca6a50192a5baa949e9b7b721c7999914918f8f0ac5f5d1069ab4f302f094b97adc9371beb564ccb921c493218e81148fa50992cb018e000501d9019901000601d901df1ec5240b9306001a01d901b9010100001a040204140413050a0422182f020e14000b07fd019529a709861db2e3bbbce311d1d5a3d7d50ccccf99becf08829b909c9b05f0c78bf2c702d68985b48901cd9f839f9f6bc181d9c130ef80e2ef1da980bba909e38093e308d4f493bf0881bdf3a902f1d1b19502d5e9fbe301dde483f30192bfd9cf49f6d6d121cd9bdf1494ddb90ac7e7e7069bc3b502f0d6bf7af29571d2e364debf21ca95218e811492f309949d068feb0386df0194000601c801e91ec5240b9506001a01c801b3010100000107008112a902000b9929ab09861dbda7d1edbf11d7fe97c1d90cd190fec19b08858ae7e3d705f2d4dd95f302d783cda19d01cde8c7faab6be7c495b53180c1f2bb1db3c191bd09e6c0b0bf08d881bbcb0884ada9bd02f2d5e99902d6e4b8bf01deb3bf8f0192f4989b4a91958521d9a0eb149bfa8d0acbcc93069de0b902f1dacb7b9e9971fbbf6582cb21d699218e81149a8f0997c1068feb0387eb01a2000501c10137fd1ec5240b9907001a01c101a801020000000b9f29b109861dcd8df3b6c911e1bbc5a0df0cd7f3d6858d0889b2ab8ef105f5e9978af502d8bbb984fb01ced6ef82fd6ca1a7efa3319ae3c9ed1dc3a292db09ebe0dbc908dcd5b7dd0888d4badb02f49cbd9f02d89c93c901dfaad7f90193c2f68d4ab8f2d321eba8bd14a6e58b0ad1a2d506a18bff02f3a0dd7be09f72b8c965b8dd21e89f218e8114a4f9099cb7068feb0389bd01d5e36ffd389b1ec5240b9f01a7001a01d2019901010000150a0101031602172e0201170c20010510160007039901128502000ba729b909861de296a0988111ee8dacf4e7088f91da9de905fa84b9d1cd02dab0c8dfa301cfe9f8b9956ceeace78b31bde5e9851dd8a3bf8309f2e1958108e2f087f5088eb3a78302f6a5ada702da918d8101e0c9ceb1668a97ff459d82cd2283b2d512f0d29509f1ee8b04ee99c302d99e837cb8a77087972280a7218e8114b3b10186000701ba018bd502000601ba01c31ec5220ba706001901ba0112840102000011fb02000bab29bd09861decdab6c8dd11f4b6a0deeb089281b1e5a505fc928af4f902dbab90ccb701d0b3bd94a16d94efa2ff31cfa6f8d11de2e4959709f6a1b1dd08e5fdb0810891a2dd9702f7a9e5ab02db8bc9dd01e19989cd66aea7a345b5c1f9228fb7e112f7a9a109f5adff04eff5d702da98977ce4ab708797228cab218e8114bacd018c000701de018ce102000601de01d71ec5220bab06001a01de01fa010200001303021503090f018d0120070c0c0000000d06430101151b1d0a0603010c23000a01be010bad29bf09861df1fcc1e18b11f7cadad3ed0893b99dc98305fd98f3c6cf02dbe8b4c38101d0d89fc1e76da890c0f931d887c0b71de884c0a109f881c08b08e7c484870892dab8a102f7ec81ad02dbc8e88b01e1c0e79b66c0aef545c1e1cf2295baa712fad4e709f78df904f0e3e102dad5a17cfaad7087972292ad218e8114be9b0d8fd306cfcd038da701e7956ffd38e11ec5220bad0b810a970983038101e701a5694d372321150f0b070503011311f5010101b400210101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1303component_02Block72 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1399,1,true⟩],1639,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2434 0xcf92b81098614a7a6d3eeff099dc08eecd106e2b7c6cfd50389eadaa49b01eca6b695dd7be3aed4c338a1c3e0cd21e0f5b9fb0ba0a793a909fcdaf2bd09a58d829d03a9c8fbbf038caf80df01ffabe3d952000a01df01d88b9d03000901df01c3b8bb03000501df018dbebf74e7eb26f7f920eff717aeaf0f0008139b018b01000601df01dd20e5210cf906001a01df019301010000020504191818140126070104010f0901100000000f221601010a0e120302011236010e28000a14bc010cff2b87098614b0dbb3abc909a1e3dd93e706e5c9918ec3038ba19f86cd01ed93f983fb7c9cddefe538bbcdca8b21f0c892ed0ba5c2dbcf0a81aad19b09a9b493bb03ab8e9b89038de6dbe90280a2909f51000a01b301ea82bb03000901b301c680ad03000601b3018089759dfd2789ff20eff717b9990e000701b301c6dd02000501b30140fb20e5210cff07001a01b3018b01000601b301832b8b098614b6fec8a9a509a4d0e6d8cb06e7d4edb8b7038c9af7c89901eddcfaf88f7cc2fdacd138ccfee5df21faffa3b90ba8ffe1930a84b590af09aca3c9cf03ac91dae5038ee198c50280f183a350000a01b301f5fccf03000901b301c7daf903000601b301abe575c28927968320eff717c0b50e000701b301c7e902000601b3018f20e5210d8306001a01b301850100060c9901852b8d098614ba9092e89309a687abbafd06e8dadbcdb1038cd7e3e8ff01ee81bbf2997cd68d8b8738d5d7b3c922809aebdf0baadea3f50a85faaff909addba4d903acd3bad3038f9eb6f3028198bce5500009089b0126fbf9d904000901af01c8c89f03000501af018ec1d375d48f279c8520eff717c4830f000701af01c8af02000501af01419920e5210d8507001901af010f8302000502db01e502000d9d2ba5098609b795e4d7d506f5a185c8e90392b1f6f2c701f1b7c7ab917ebbc9f88f39bdfed9c122bee5cfa70bbfccc58d0a98b9aaf109bef7e9d103b2e8b8fb0394fda39b0284f1eefd76cb83f352000501ac01a2c6db03000901ac01a19b8703000601ac01c7fb77acd727e49d20eff717efab0e000701ac01cef702000601ac019120e5200d9d06001a01ac01e4010006089301a12ba9098609ba82ee9cb906f7ace1f2dd0393abcfb49301f280c99fa57ee1e9b4fb39cfaff59522c99cdff30bc389cad10a9bc3ea8509c1e79fe503b3ebf8d70395f7dff70285c0e28176eef2af4e000501af01ade9b703000901af01a2e6d303000501af0190f3d777d0e327f0a120eff717f6c70f000801af018301000601af01a520e5200da106001a01af01df010100000edd02000da32bab098609bbb9b2feeb06f8b2d087d70393e8bbd4f901f2a58a99af7ef4f993b139d888c2ff22ceb8a8990bc4e88db30a9d8989cf09c39efaef03b4add8c50396b4fea50285e89bc37780e9cd58000501b301b3bae503000901b301a3ccb903000601b30189c577e2e927f6a320eff717fa950e000701b301d0c902000601b301af20e5200da306001a01b301dc0102030007088001d102000dad2bb5098609c2ca8aeae506fdcff6f0b9039698d8f8f701f3dbcefbe17fd4c7ebbf3a83c3c89122e8c291d70bcdc0db9d0aa4e3a7c109cab5c2a103b6f6b7eb0398e7968b01f5a4a6ed77dabde352000502de01cfd1cb03000902de01a7c9b703000502de0191f6eb78bd872894ad20eff7188c9b0f000701ad01d3a702000501ad0142e120e5200dad07001a01ad01d001000501ad01c302000db92bc1098609cb91a7b9910783f38bee95039985e2bddb01f5b6d4d89d0180c7a6a2833ab7d79b8d2387e7c3bb0bd7f7ebe90aae82e4fd3b000602d801ba80f6ff04000602d801b0b7b2fb04000902d8018e81eb03000902d801b8edfd0192f9ff0188ef9f5bedc528b8b918a1ef14000701b101d6cb02000501b101439d20e51f0db907001a01b101c201000501b101c102000dbb2bc3098609ccc7ec9bc30784f8fa838f0399c2cedec101f5db95d2a70180dab680b93ac0afe8f7238d838be10bd9d6aecb0aafc884c709d4bbbfe703bac2d6ed039c93eacd0289c1cddb018fb6849542f78abd25f78b8d5c0008059d0105ad9281040005059d01938fed79bbb128bebb20eff718a5bd0f000701a701d701000a07cd01200dbb03001a01a701c0010005059a01b502000dc52bcd0986078a96a0ebf1039bf2ec82bf01f791dab4d90181ba84d8c73aebeaee8923a78cf59f0be2aefcb50ab7a2a2b935000601a401bd8bb69304000601a401b1d4eedf04000901a401a3c48f03000901a401bbf7b90193fd930189e9b35bedc528dcc518b7c314000701a401bee502000b01a401c501001a01a401b4010006059401cd2bd50986078eadd9bfd9039de69d85d701f8a3de9d81018286c3d29f3b8ecda5b123bbfb96b70be9a987bd0abdb7a0e131000601a401bf92b5cb04000601a401b2bdebf704000901a401b1f0a703000901a401bdfde10194d4cb018abaeb5bedc528f4cd18c5fb14000701a401c0ed02000b01a401cd01001a01a401ab01010000000dd32bdb09860791bfa3fec7039f9ce1e88901f991a18b9f0182bff2edc13ba8d78eef23cbcdefa90beec4cfe30ac286ffbf07ebfa9d9303c0d7d59502ced3b4b101b38cc9e95ba2b1992fe7ac8718bcd1b90d84f4df068ae9d703bfc2bf01959695018af7f55bedc52986d318d0e575000701ab01c2b302000b01ab01d301001a01ab01a501010000010700810e9f02000dd92be109860794d0eebdb503a0d3a6cabb01f9fee3f9bd0182f9a288e33bc2e0f8ad23dba0c89b0bf3e098890ac6d6de9d09e9ff95fd03c29cf4df03a3aab1ff01fbccd1997ae4fcf742f78abd23f8d4df5f001101a10195d7df5bedc52998d918dbcf0c000701a101c3f902000901a1011e0dd903001a01a1019e010200000e9902000ddf2be7098603a289ebaced01faeca6e7db0183b2d1a4853bdceae1eb23eaf3a18d0bf8fbe0af0acba6bcfb09eea6a79b03c3e294a903a4e28d8901fcbaee9f7b9ae2d14d000501920188b4a90300110192019699a95bedc529aadf18e6b90c0007019201c5bf0200090192011d0ddf03001a0192019801020000000df12bf909860184dedef5eb3cab889ea52499ebabe30c88ceb9a10ad995d99509fb9bdaf503c8b1f38703a9899ea701ff85c5b17cbc93df42f78abd24b7d38712a0bd8509c7ef9b04aca6f502cde4930197de875bedc529e0f11986f70d8fd306c9cb03ca9101e5c3789d36d320e51b0df10af70a970983038101e701a5694d372321150f0b07050301130e85010100000dff02150330040c040c0e010104050302010210050dfd020d02023104080301100b0104030204040101010114050dfb020501c9003f0101000100
      (by decide) ⟨819, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block73 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1399,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block72 (.nil))
      30 2488 0x10b902000c912a9909861fdca1fec6c1138494b2aaa708d3ac96f0a906ac86e68e8d02f18edcfae301ddbc84c9d57480fca6cb34ddc491c51fd1dc8ac30ac5f483c109acca88b508dabc8295038eee82e702f3bed68701efa8b4f15b000601b901a6919b24a1a39514a1d6930acecbcd0597858313000501b90184cde76fa1b124bf9120eff715f2d70f000701b901a8d302000601b901d520e5220c9106001a01b901b801000610a501972a9f09861febf9f380e7138dc991e6f108d7cfe597bf06af98b0ccfb02f2c5a1dd9501dea9c7b7f374baabc1ed34f7cdfb831fe1aee3b50acb8fcbe709b199e79308dee393b30390b3a2b102f4f6b19101f09ee1b756000601bc01caf09d24b39ab307000901bc0199ccf503000601bc018fb16fa1b124d19720eff715fdc10e000701bc01aaa502000501bc013cf320e5220c9707001a01bc01ad01010000109f02000c9f2aa709862080ef8ea3ef139a8fbbe2a908dda9f8a18706b3afe9a0e302f4b8d2e0ad01dfbbcba09b7586eabbc5359ab0b2ab1ff69d84cd0ad289d6ef09b7aee5bb08e4c1ffdb0392baa1e902f6ebaac901f1bcc7bf60000501bc014afbeef524cb8edb08000901bc019d828d03000501bc0185e6e96fa1b124e99f20eff7168bf90f000701bc01acbd02000601bc019b20e5220c9f06001a01bc019e01000501bc019902000ca32aab0986208ba9dbf5b313a0b2d0e08508e09781e5eb06b5bbc5cad702f5b2aba1f901e084cd94af75ad89f8b135abe1cdff2080d495990ad5c6dcb309bab9a4cf08e7b1b5ef0393bde1c502f7e5e7a501f28bbac35a00050bf4014b94aea124d788ef08000901bb019edcd903000601bb0192c56fa1b124f5a320eff71693950e000701bb01adc902000601bb01af20e5220ca306001a01bb019801020000108b02000cab2ab3098620a09ef798bb13acf8fadbbd08e5f194efb306b9d2fe9ebf02f7a5dca59101e196d0fcd775f9c8f28935cec485a72095c2b6b10adcc0e7bb09c0cea2f708ed90a2970395c4e0fd02f9dae0dd01f3a9a0cb6eccf7c564000501bc01eefd9703000901bc01a291f103000501bc0186e9fd6fa881258dab20eff716a1cd0f000701bc01afe102000601bc01d720e5220cab06001a01bc018a01000a05f301af2ab7098620aad9c4e9ff13b39c8fd99908e8de9eb49706bbdedac8b302f89fb4e6dd01e1dfd2f0eb769fe8aef535dff5a0fb209ff9c6fd0adffdecff09c3d8e28b08efffd8ab0396c8a0d902fad59db901f3f893cf6ef0e68142f78abd24faf7ab62000901cd01a3ecbd03000501cd018795d96fcc8d2599af20eff716a8e90f000701cd01b0ed02000501cd013deb20e5220caf07001901cd01108301010000160b03160208101813110c11071008011017000705fb010fed02000cbd2ac5098613c99799919b08f2dbffe4f506c387dddb8902fbc9aacca701e3df99c7b177a5d6c3ef369ce1c1e120c4bac1870aec93c0ad09cebdbf9108fa85d5f1039a94bfdb02fe81f1fb01f68ca69d6feea8d359000501b501a4e2f103000901b501a9e9c703000601b501aedb70cab725c3bd20eff716c28b0e000701b501b4d702000601b501b120e5210cbd06001a01b501ec01000501b501e702000cc12ac9098613cfbaae8ef708f5c989a9d906c593ba84fd02fcc3838df301e4a89bbbc577cbf680db36ae92ddb520cef1d1d30aefd0c5f109d1c7fea508fcf58c85039b97ffb702fefcaed701f6db99a17092978f58000501b501b0dd8503000901b501abc49303000501b50188dab770eec325cfc120eff716c9a70f000701b501b5e302000601b501c520e5210cc106001a01b501e6010200000fdd02000cc72acf098613d8ef8dcbc108f9ecd7d0ef06c8a584c3eb02fdf9c7f0a501e595dea9e37885a59bfd36c89cc6f320dec4aac50af4ec8e9709d697dd8309819c9da3039cdd9f810380b489e101f7d1c5e770c7fce95e000501b601c2d4a303000a01b6018c8502000601b6019c8171a4d525e1c720eff716d4910e000801b601b501000601b601e320e5210cc706001a01b601dc0102000001070081000cc92ad1098613dc80d88aaf08fba39cb3a106c9aaf2d8e502feb6b4918b01e5ba9fa3ed7898b4fab336d0f594dd20e3dff2eb0af6cad0f909d7dcfccd0982d3f8ad039d9efeef0380f1a88f01f7f8ffa970d9f4875f000501da01c8d1ad03000901da01aef9ab03000601da01b1ef71b6db25e7c920eff716d7df0e000701da01b7fb02000501da013eed20e5210cc907001a01da01d901000501da01040331190f040d0e020a0b03190e00000007030a1d09093f18080b04020c1e000a078b010ccd2ad5098613e2a3ed888b08fe90a5f88506cbb6cf82d902ffb08cd2d701e683a1988178bed4b79f36e2a6b0b120ee9783b70afa87d6bd09dae7bbe10985c3aec1039ea2becb0381ebe4eb01f8c7f2ad70fde2c355000501b601d4cbc103000901b601b0d3f703000501b60189ddcb71dae725f3cd20eff716defb0f000701b601b98702000601b6018120e5210ccd06001a01b601d301000502e901cb02000cd32adb098613ebd8ccc4d50982b3f49f9b06cec899c1c70380e6d1b58901e6f0e4869f78f883d2c136fcb099ef20fde9dca90affa39ee309dfb79abf0989eabfdf039fe7de950383a3bff501f9be9ef354000a01b301e6c2df03000901b301b39be903000601b3019f957290f92685d320eff716e9e50e000701b301bad902000601b3019f20e5210cd306001a01b301ca01000602e901d52add098613eeea9783c30983eab981cd06cfce87d6c10381a3bdd5ef01e795a580a9798b93b0f7378588e7d9218385a4cf0b8181e1c509e0fcba89098ba29ae903a0a9be830383e0dea301f9e5d8b550000a01b601ecbfe903000901b601b4898f03000601b601b58372a2ff268bd520eff716edb30e000701b601bb9f02000601b601a920e5210cd506001a01b601c7010100000fbf02000cdb2ae3098613f89ef6c08d09888e87a8e306d2dfd295af0382da82b8a101e882e7eec779c4c2cc99379f92d1972192d7fdc10b869da9eb09e5cc98e7098fc9ac8703a1eeddcd038598b9ad01fadc84fb5a000901b30125feb78704000901b301b6d18103000501b3018af6cd72d991269ddb20eff716f89d0f000701b301bcf102000601b301c720e5210cdb06001a01b301be01020000000ce52aed09861487f6eafab3098f9edf94dd06d7fcf8fe9103858a9fdc9f01e9b9acd0f97aa491a4a737cacdd6a921ace1e6ff0b8ef5f7d509eda6b6d90996dff3b903a4b7bcf30387cad19301fca1a4c5018fb6849542f78abd269ca8b912a0bd8509c7ef9b05baf3bf02cde493018be3f373b3af26bbe520eff7178aa30d8fd306c9cb03bfcf01e5c3789d3ff920e5210ce50af70a970983038101e701a5694d372321150f0b07050301130faf010101b600390101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block74 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1399,1,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block73 (.nil))
      29 2322 0xbb329bb09861de6c0de8ac311f0da859ff50890a8f6dffb05faf3acb5a702dae2fcf5a901d08897dfff6cfe98d0e131c4ffc7cf1ddcccc4c909f499c1c308e493bc9f089781c9bf02f6dbe9b502dd80c39501e0eaa5d3669985bd45e6c0d12288acbf1384d7b909fcade704eef48902dc8cbf7ccab56fa1b122a4b320eff714c9850183000701b8018ef901e5c36ffd38ff1ec5220bb30e001901b80112810200060de401bf29c709861e85f0c6ff8f1283c3c499890898f093aea7068196c1b38302ddd086ba8d01d1e39dbcbb6df0f787a531f9939acb1dfbf1f6ad09fed0d28f08edb2f9db089fcfebfb02f9e6a8c902dfeff9a901e2d6fedf56000601bb01affed522ac9afb1398dcdd0a86edc304f483ed02defafb7dcdc96fa1b122c8bf20eff714ded926000701bb01929d02000601bb01bb1ec5220bbf06001a01bb01e3010005098501cd02000bc929d109861ea083898af912939bb8d3af08a080eb9aa10686b3e89be502e080a3de8b01d399e29eed6ed0c5dfb332a4ce9fdd1e95fbdfeb0a87a99ff908f58d97cd08a6e6b3ad02fcaf87ef02e2a2918f01e49c9ea95a000601b801ed9d8322ca8cad13a9b6bb0a8fcda504f8a6ab13000501b801baef6fa1b122e6c920eff714f0df0e000701b80194fb02000601b801ed1ec5220bc906001a01b801cc01000604c801cb29d309861ea5a0aff3db1296ad83929d08a1b7affcd30687b9d6b0df02e0bd8ffef101d3bea398f76ee3d5bde932ada6edc71e9b97a8910a8987e2db08f6d2b79708a89e8eb702fcf0e7dd02e2dfafbd01e4c3d7eb56000501d50146f9bcd922d089b713ace2810a91ad9f04f993d114000501d501d0dd6fa1b122eccb20eff714f4ad0e000701d50195c102000501d50139f71ec5220bcb07001a01d501c701000504c8010307100d18181104031d11020c090101021100080cc40111bf02000bcf29d709861eafdafdc59f129cd0988ff908a4a4b9c1b70689c5b2dad302e1b6e8c0bd01d487a58d8b6f89f4fad532bed8899b1ea5ceb8dd0a8cc4e89f08f9dcf6ab08ab8dc4cb02fdf4a7b902e3d9ec9901e592caef5b000601bb0191fc8522dc83cb13b3b98d0a94ed9304faee9d02cde4937efcb96fa1b122f8cf20eff714fbc926000701bb0196cd02000601bb018b1ec5220bcf06001a01bb01be0102000011bb02000bd129d909861eb4f8a4ae81129fe1e2cee708a5dafea3e9068acba0efcd02e1f3d4e1a301d4abe687956f9d84d98b32c7b0d7851eaaea81830a8ea3ab8108fba295f508acc59fd502feb687a702e4978ac701e5ba84b160000601b8019e9bdb22e280d513b6e4d30a96cd8d04fbdbc313000501b80192a76fa1b122fed120eff714ff970e000701b801979302000601b801951ec5220bd106001a01b801ba01020000000bd529dd09861ebfb2f1ffc512a684f7ccc308a8c887e8cd068cd6fd99c102e2edada2ef01d4f4e7fba96fc3a495f732d8e1f2d91eb5a191cf0a91e0b0c508feacd58908afb4d5e902ffb9c78302e591c7a301e688f7b55d000601ca01b6db8722edfae913bdbbdf0a9a8d8104fdb68f13000501ca01be836fa1b1238ad520eff71586b30e000701ca01989f02000601ca01a91ec5220bd506001a01ca01b1010100000f07303a07090202080e000b03a601db29e309861ecf8ae6b9eb12afb9d7898d08acebd68fe3068fe8c7d8af02e4a3f285a101d5e2aae9c76ffcd3b19932f2ebdc971ec4f3eac10a96fbf8eb0982fcb3e708b3dbe7870380fee6cd02e6c9a2ad01e6ffa3fb56000501bb0147dbba8922fff28713c7beb10a9facef04fffe8102cde4937fffcd6fa1b1239cdb20eff715919d27000701bc0199f102000501bc013ac71ec5220bdb07001a01bc01a301010000118b02000be729ef09861eeebacfaeb712c2a39682a108b5b2f2de8f06968bdcd68b02e790fbca8501d7bdb0c68370efb1e7dd33a6ffaf931ee4999ca50aa1b389b7098c9bf1a308bcaa89c3038489a5e102e9b8d8c101e8ebfd8760000601eb01a4f88d23a3e0c313dbc3d50aa9eccb05858de513000501eb018182e16fa1b123c0e720eff715a6f10f000701eb019d9502000601eb018320e5220be706001901eb01118a0102000074011b0c070401180f0404012d030d0701020101140000000501032905032f1c0c090c0602010202102f000a06a4010bf329fb09861f8deab8a38312d58cd4fbb508bdfa8facbb069caef1d3e702e9fe858ee901d998b6a2bf71e2909ea133db93828f1f83bece890aabea9a830995bbaedf08c4f8abff038793e4f502eca88ed501ead8d69357000501b90148eeb69123c7ceff13efc8f90ab4aca7058a9dc914000601b90185f56fa1b123e4f320eff715bcc50e000701b901a0b902000601b901bf20e5220bf306001a01b901f101000504e4010bfb2a8309861fa2dfd3c68b12e1d2fef6ed08c3d4a2b68306a0c6aaa7cf02ebf1b6928101daaaba8ae772aecf97f933fdf5b9b71f98acefa10ab2e4a58b099bd0ad8708cad798a703899ae4ad02ee9d888d01ebf6bc9b57000601bc019fb4e923dfc3a713fcf7910abbac8f058dd2e113000501bc0182ddad6fa1b123fcfb20eff715cafd0f000701bc01a2d102000501bc013be720e5220bfb07001a01bc01e10101000010cb02000c872a8f09861fc28fbcbad712f4bcbdf08108cc9bbf84af06a6e9bfa5ab02eedebfd6e501dc85bfe7a373a1adcebd34b2898cb31fb7d2a1850abd9bb5d709a4efeac308d3a5bae3038ca5a3c102f18cbea101ede395a760000501ef0149e8f2ed2483b1e31490fcb50ac5ebeb0592e2c514000501ef0183e0c16fa1b124a18720eff715e0d10f000701ef01a5f502000601ef01a320e5220c8706001a01ef01ca010200001701012708021813050e0a15060905040316000516017302110109180f1c010301120617010513011213000701c401010700810000000c8d2a9509861fd1e7b0f4fd12fdf19daccb08d0bf8dabc506a9fb89e49902f09584b99701dcf382d5c173dadce9df34cc92f5f11fc7a4f9f70ac2b6fdfd09a9bfc9a108d7cccc81038deac38b02f2c499ab01eed9c1ed018fb684954a8dd1ef2495a981149aff870acb8bd90595aab702cde4930184a28b6fa1b124b38d20eff715ebbb0d8fd306c9cb03a7c701e5c3789d3cc120e5220c8d0af70a970983038101e701a5694d372321150f0b070503011310bf010101bd00310101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block75 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1399,2,true⟩],1629,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 179 0xfb10200050601950100051a018d0247490c07022d0303050705080c050200000f1400050180010f850200050601e70100050601e10100050601df0100052501d30203030205000543011814040f045910060e18300114050ed11000053d01c50100050601c30100050601b70100050601ad0100050601a70100052501a10211040101140b1218110301010101240c1302030114050e9f020300000e99200005060187020100000e8102010900430101000100
      (by decide) ⟨814, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block76 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1399,2,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block75 (.nil))
      36 173 0x10f50215010402181613070908341008040e1200052001e50100050601cd0100051a01c1020801091e0a1816181a0d010b0c0502000010bb1500050601af0100050601a101000506019b01000506018d0201000010850700051d01ef020503020104447c1e0f0219010c050fed020300000fe91800050601df0100050601db0100051801d502170130730401132a010b0a050200000fcd1300050601c9020100000fc102010900450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block77 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1399,2,false⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block76 (.nil))
      34 215 0x138d020f030501180b071e2a07180607080301101400052201e30100052201d9021104010215031119051202020329060d01020208140502000012d31d00050601c70100052101b70241010401010e28121133010201021304100512b50203000012a31c00050601990100050601930201000012830700050601e70100050601cf0100050601cb0100052101c102171a17010e1902040b100c05090c0a01100511bf1600052501bd0100050601b30201000011a70209150a1606110318300b0b0101010e0511a502030000118d02012200410101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block78 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1399,1,true⟩],1629,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 170 0xfb10200050601950100051e018d020f0301351202160101181104020a0f0110050200000f89020100000f851f00050601e70100050601e10100050601df0100051f01d3021c110b16171b18150505090106020e050ed11400053701c50100050601c30100050601b70100050601ad0100050601a70100051f01a1020402051507140c200410081818010e050e9f020300000e9b1a0005060187020100000e8102010900430101000100
      (by decide) ⟨814, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block79 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1399,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block78 (.nil))
      36 198 0x10f50212080a0e13133a160202070403060102100502000010e51a00050601cd0100053101c3020b0b02180e03040316220d040c0510c10207181502011e0704050114030218090d0201120504000010bb2c00050601af0100050601a101000506019b01000506018d0201000010850700051d01ef020a081e1302020726061302020c050fed020300000fe91800050601df0100050601db0100051801d502102f2f031c0b020709100a050200000fcd1300050601c9020100000fc102010900450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1303component_02Block80 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,false⟩,⟨1399,1,false⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block79 (.nil))
      34 213 0x138d020e0407010c0c1a10021d121c030207080701121600051e01e50100051e01d902170112161d031102021b110702070808100502000012d31900050601c90100052301b9021a03010208022625040601110710070a0f01120512b50203000012a31e00050601990100050601930201000012850700050601e70100050601cf0100050601cb0100052101c1021a1602130f0d1801181805010f010201100511bf1600052301bd0100050601b50201000011a7020e0701062f012515052017030c0511a502030000118d02012000410101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block81 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,false⟩,⟨1399,1,false⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block80 (.cons rankEight1155Head1303component_02Block77 (.cons rankEight1155Head1303component_02Block74 (.nil))))
      20 1651 0xe0504060f0301182f010c092808030f000503bf01020301040f090a0d01602f01180c0c0315011213000b03a90181298909861ce3e493cfb111a2a2befcb70caae1e3eb9507ecd5bfc49905e0e0eaa9bd02cef1eac1b301c8f7bff48569a08f989b2febd8adf51cda9bb59309c8debcb108bdd0a6e507f390e4c502e9f08cf702d185cc9701d99087e162d8e0cf43b4a8eb20f2f5c512b196e309d0cefd04d9c7d302d095c578a7f7708797218e8120eff713eee70187000701c00181a302000601c001851ec5230b8106001901c001138902000503a901e102000b8f299709861d88b1a3acdf11b89dc8b4b90cbab9d8a5bb07f6d3a0f4f705e889edbc9302d29be0a6fd01caf786cacb6aa5fdad9530a8c4cedb1cfedcaf9d09d4f48fdf08c8b583eb07fd96e28b02edbcabf902d4b2a0d901dba49aaf63d6a3a1448a86c5219ce18b12c8c7cd09dceed304dfc4dd02d3c18b79c0f96fa1b121b88f20eff7148889018b000701e901858d02000601e901cb1ec5230b8f06001a01e901e0010200000a0101024954181a151a010801020e0000000f10053003151602131c04030e0301011028000a0abf010b93299b09861d92ebf0fea311bec0ddb2950cbef7b0b68f07f9c0aab9db05ea95c9e68702d395b8e8c901cbc088bedf6acc9cea8130b9f5eaaf1d8993bfe909d8b195a308cbbfc2ff088086989f02eebfebd502d5acddb501dbf38db363fa91dd44a2c5f121a8db9f12cf9ed909e0aec704e19fa902d4bb9f79ecd56fa1b121c49320eff7148fa50188000801c0019901000601c001df1ec5230b9306001a01c001d501000507c101d102000b95299d09861d988997e78511c1d2a7f1830cc1969cbeb907faf6ef9c8d05eb9bb7fb8102d3d2a589af01cbe4c9b8e96adfacc8b730c2ceb8991d8eaf888f09da8fd88508cd84e2c90881bdf3a902ef81cbc302d5e9fbe301dc9ac6f5648c88fb44aee5c721aed8a912d2ca9f09e28ec104e28ccf02d4f8a97a82c36fa1b121ca9520eff71492f3018b000701bd0186df02000601bd01e91ec5230b9506001a01bd01d00100060393019929a109861da2c3e5b8c911c7f5bceedf0cc5d3f4cf8d07fde3f8e0f105eda794a4f502d4cbfdcafb01ccadcbacfd6b85cc85a330d3ffd3ed1d98e698db09ddccddc908d08fa1dd0884ada9bd02f0858b9f02d6e4b8bf01dce9b9f964aff7b744c7a4f321bad2bd12d9a1ab09e5ceb504e3e79b02d5f2bd7aae9f6fa1b121d69920eff7149a8f0187000701d60187eb02000501d60137fd1ec5230b9907001a01d601c501010000150b01030414182808181a0412010e14000705ed0112b502000b9f29a709861db29bd9f2ef11d1aa9caba90cccb0b8e88b088287c7888705f0b8dee3e302d682c2adad01cd9b8e9b9b6bbefba0c530ee89bdab1da8b8f1cd09e2e8a5ef08d4df80bb0888d4badb02f1caaae902d89c93c901dddfe6bf64e5dd9144ec83f521ccc9db12e3a3fd09eaeea304e6af8d02d7a9db7aefe96fa1b121e89f20eff714a4f9018c000701b70189bd02000601b7019b1ec5230b9f06001a01b701b401000504a8010ba729af09861dc790f595f711ddf0c6a6e10887e1da91cf05f4d097b7cb02d7f5f3b0c501cead9283c36c8bba9a9d3190ebf4d31dbda792e509e9e2b0f708daf3fee3088eb3a78302f3d1aaa102da918d8101defdccc765adba89459d82cd21e4be8312f0d29509f1ee8b04e9e4a502d99e837bc7a16fa1b12280a720eff714b3b10182000701b7018bd502000601b701c31ec5220ba706001a01b7019f01010000000bab29b309861dd1cbc2e7bb11e493dba4bd088acee3d6b305f6dbf3e1bf02d8efcbf29101cef693f7d76cb1d9d78931a29d90a71dc7dea3b109ed9fb6bb08ddfebdf70891a2dd9702f4d4e9fd02db8bc9dd01dfccbfcb65d1a8c545b5c1f921f0b89712f7a9a109f5adff04ebbef102da98977bf2fd6fa1b1228cab20eff714bacd0188000701ba018ce102000601ba01d71ec5220bab06001a01ba019501010000129102000bad29b509861dd6e8e9d09d11e7a5a5e3ab088c85a8b8e505f7e1e1f6b902d9acb892f701cf9ad4f1e16cc4e9b5bf31aaf5de911dccf9ebd709eefdf99d08dfc3ddc10892dab8a102f596c9eb02dbc8e88b01dff3f98d65e39fe345c1e1cf21f6b5a112fad4e709f78df904ecac9702dad5a17c88eb6fa1b12292ad20eff714be9b0d8fd306c9cb038da701e5c36ffd38e11ec5220bad0af70a970983038101e701a5694d372321150f0b07050301131290010201bd00250101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block82 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1381,1,true⟩],1709,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      23 1766 0x1070081000dad2ba3098609b2f39bfeaf06f2909d87ab0390fbded4e501f0ca9f99a37e82a8dcbd39a3fb9eb322af96df850bbab29fd70a93eadcc309cab5c2a103b1a3c9c10398e7968b0283fbdfa750000a01ad0195828103000901ad01a7c9b703000501ad019086c178bd872894ad20b9e5188c9b0f000701ad01b8cd02000b01ad01ad01001a01ad01f10100060d8801b92baf098609bbacacf1b306f8a987a8bf0393e48efb9101f2a2bc96d77ef3ca988939d7b8ffa722ce88ccb10bc4d899bb0a9cfafcf709d383e4dd03b4a8fefd039bd6cc9f0285e5b2cb4a000a01ca01b6b5bd03000901ca01acac9b03000601ca0187fd79a9ab28b8b920b9e518a1ef0e000701ca01bbd902000b01ca01b901001a01ca01e30101000030102c1301010101012c04060303030405011218000804e601e102000dbb2bb1098609bce0c584c906f9ad9983ad0394a09781c301f2c6c180f57f86bab7ab39e083a4e522d39bc9a30bc6b3ede10a9ebdd7d509d4bbbfe703b4e9f2c7039c93eacd02868cab91018dc9eabf4288edb725bbfe5a000908f60105ad928104000501d201919dc779bbb128bebb20b9e518a5bd0f000701cf01bc9b02000901cf01200dbb03001a01cf01e00100050684011101190c380102012308050c0d0e0000000713051b213c061001021b000c068801c52bbb098609c3e5bde4b706fec1f1c9d30396ccbfa1bd01f3fad9948b7fe4ebd3d53a8af6e09b22ecfab9dd0bcefe939f0aa68b9dab09dbd2879903b7aeb4b9039ec682b301f8dd9b8577e9dfe14e000501d301c4969303001201d30189b95bedc528dcc518b7c30b000701d301bee502000901d3011f0dc503001a01d301d5010100000101290304010f030601a704160c0000001b0d03031a110711071502011812061101010501142b000b04b001cd2bc309860782d2b8b58b0398bcdfbb8501f58aecbd830180b0acd0dd3aad9ff6932381c6ada50bd5ece4b70aac9688a309e1b0f3c103b9b282e103a0bafbeb01f9f0978d78b0c6c949000501bb01d995cb03001101bb0192dfe15bedc528f4cd18c5fb0c000701bb01c0ed02000b01bb01cd01001a01bb01cb0101000003180602040c1848140102020c12000702f6010ec502000dd32bc909860785deedc5d50399f0f7ce9b01f5f6fafbdd0180e8fdaec33ac6fee6cd2390ffa3fb0bdaffe1a90ab0de98bd09e5d884df03baf4ddbf03a1f2d6f501fadeb49378e5d3d74e000501a701e8f59503001201a701a0bf5bedc52986d318d0e50b000701a701c2b302000b01a701d301001a01a701c4010200000ebf02000dd92bcf09860788eba2d69f039ba58fe1b101f6e389bab70181a1ce8ca93ae0ddd78723a0b89ad10be092de9b0ab5a6a8d709e9ff95fd03bcb7b89d03a3aab1ff01fbccd199799ae0e54288edb723f8d4df5b001101ce0193e19d5bedc52998d918dbcf0c000701ce01c3f902000b01ce01d901001a01ce01be01020000070904050c0c042c060c040119180c030901120000000f1003440419011008310a26000a069a010ddf2bd50986078bf7d7e6e9039cd9a7f4c701f7cf97f9910181da9eea8f3afabcc7c123aff191a70be5a5db8d0ab9eeb8f109eea6a79b03bdfa92fb03a4e28d8901fcbaee9f79cfedf34a000501a10188b4a903001101a10194a1fb5bedc529aadf18e6b90c000701a101c5bf02000901a1011e0ddf03001a01a101b7010100000ea502000df12be7098603a0f5f0ae8901fa93c3b59f0183849183c13bc7d998ef23de9bf5a90bf4ded1e30ac7c6e9bf09fb9bdaf503c2c2a39503a9899ea701ff85c5b17aef959d4d0005019e01b7d387030011019e0195e4955bedc529e0f11986f70c0007019e01ca9102000b019e01f101001a019e01a401020000000df72bed098603a2aa88c19f01faffd1f3f90183bce1e1a73be1b889a923edd4ebff0bf9f1ced50acc8ef9d909ffc2ec9303c484fdf303aac0f9b101fff3e2b77ba4a2ab4a0005019801c7b2d1030012019801a4f35bedc529f2f71991e10b0007019801cbd70200090198011d0df703001a0198019d010006019801fb2bf1098601fbc7dbc8b50183e2c29feb3bf2ccd4a523f7fae5e30bfda8f7a10acf94af950a82b2a2a703c586e58703abbbb68d0280bda0bb7bc7d5df3d0005019801d1f2ad030012019801d0875bedc529fefb1998fd0b0007019801ccdb02000b019801fb01001a019801990100050198010dfd2bf3098601fbebe0b2d30183f5b2bf8d3bfb96f9e323fd8de2d50bff84cbc70ad0d789f30a83e9fdb103c5c7d8d103abf8d4bb0280e1ffbd7bd9afb94288edb724d7929b1282b58f09b88fd104a592df02c9beb90196e5d15bedc52a84fd199ccb0d8fd306bee103cd9d01e2c976d735f920af1c0dfd0ae50a970983038101e701a5694d372321150f0b07050301130e9701010195002b0101000100
      (by decide) ⟨854, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block83 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1381,1,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block82 (.nil))
      32 2718 0xcaf2aa509861ff5b9c6d7fd1393a2c481cb08da9baac6c506b18bc1ab9902f3b3e3c29701deebeef4c174dd89aadf3587b2e4f11feaeba2f70acea3e0fd09b48088a108efffd8ab0391aad88b02fad59db901f0e6b4ed6dba98835c000501bc01be888103000901bc019b93b703000501bc0185b78b6fcc8d2599af20b9e516a8e90f000701bc01b0ed02000501bc013deb20af220caf07001a01bc01ab0101000001070081000cbd2ab309862099cab2c48713a8f9b7f5d108e488d3ccdf06b8a8bda79b02f6d89beef501e0e890dc9375e19b85cd35c3baeba3208ef08d950adaa5af8709bed383b308fa85d5f10394f1819102fe81f1fb01f2f780d76eb68bf965000501bb01e7aed303000901bb01a186d503000601bb01ce9170cab725c3bd20b9e516c28b0e000701bb01b4d702000601bb01b120af220cbd06001a01bb019301010000108d02000cc12ab7098620a3f3e3d0d313af92a296e508e6f183f38b06bab0e0dcf702f7d0abfbd901e1b09ab0cf7686fbc49135d4cfb69f20999686f90adddcd7d309c1d8b8ef08fcf58c850395f2e8a502fefcaed701f3c4f1e36ed9bfad64000612bc019501000a13f101a2de02000613f10186f9a570eec325cfc120b9e516c9a70f000701b801b5e302000601b801c520af220cc106001a01b8018c010006079901c72abd098620b3b1eda3c513b8b7c1c8c308eb8dccaccd06bdbd95edc102f984c48eef01e29ca8efa976bfcca1f735eeaea6d920a8cefdcf0ae2efd4c509c6a0c98909819c9da30397b5c3830380b489e101f4b9dbb56f8eccbb5a000501b20184eee903000901b201a5a28f03000601b201ba8371a4d525e1c720b9e516d4910e000801b201b501000601b201e320af220cc706001901b201108302000601b201c92abf098613bbc3f6d98d08ecc1e4bfe306bec1a7c8af02f9c0cc95a101e2c0add9c776d2bcc19935f6f8cc9720ade1fac10ae4cba8eb09c7e3a3e70982d3f8ad0397f6b6cd0380f1a88f01f4e0d3fb6fa0a69554000501b2018ae28703000901b201a68e8103000601b201cfcd71b6db25e7c920b9e516d7df0e000701b201b7fb02000501b2013eed20af210cc907001a01b201ff01000601b201cd2ac3098613c1dce0faa108efaa94e68f06c0c9cafe8b02fab8dca28501e388b7ae8376f89cffdd36888d979320b887f4a50ae882d1b709cae8d9a30985c3aec10398f89de10381ebe4eb01f5aec5876fc3d9c954000501b30196c8c303000901b301a7e5e503000501b30187fae171dae725f3cd20b9e516defb0f000701b301b98702000601b3018120af210ccd06001a01b301f901010000000cd32ac9098613cb8280abff08f3c6dd9fd106c3d6808ed502fbecf4b59b01e3f4c5ecdd77b0edddc336a1ec87cd20c7c0eafb0aed95cea909cfb0e9bd0989eabfdf039abaf8bf0383a3bff501f6a3aed957000a01ca01a8a29d03000901ca01aaa9bb03000601ca01bbbf7290f92685d320b9e516e9e50e000701ca01bad902000601ca019f20af210cd306001a01ca01ef0100050ced0110290106600407010304060c0c00070e93010fed02000cd52acb098613ce8eb5bcc908f4faf5b2e706c4da91e9c302fca8fcbbcd01e498cad6fb77c3ddfce536aab6ad8b20ccd3e7ed0aeef1a2cf09d0f3c49b098ba29ae9039afbec890383e0dea301f6caa79f55000a01b301ae95bb03000901b301ab95ad03000501b30188d18972a2ff268bd520b9e516edb30f000701b301bb9f02000601b301a920af210cd506001a01b301ec01000602e901db2ad1098613d7b3d4eea708f997bdeca906c7e6c6fa8d02fddd94cee301e584d995d577fcaedacb36c4959dc520dc8cdec30af4849fc109d5bbd4b5098fc9ac87039cbec6e7038598b9ad01f7bf90f150000a01b601bfef9503000901b601add98303000601b60191e772d991269ddb20b9e516f89d0e000701b601bcf102000601b601c720af210cdb06001a01b601e301000502e901d502000ce52adb098613e6f1dec19909809cb6cc9706ccfb9fc0b3038089bceedd01e6b8f1a8eb78dadff6f536ef88d8fb20f5ebcefd0afccec4ff09dd899a8b0996dff3b9039f8388d90387cad19301f981ebcf54000901b30125ddafab04000901b301b1f4bd03000501b30189fdd973b3af26bbe520b9e5178aa30f000701b301bfcf02000501b3013ff920af210ce507001a01b301d401000502e9010cf92aef09861485edf1e6fd098ea6a88bf306d7a4d0ccff0384e28daed101e9a1a1cf977a97c2afc937c4efcfe721a9a9aff10b8de38ffb09eca4a5b709a58d829d03a48c8cbd038caf80df01fc87a18b51000a01b60198afd703000901b601baabb103000501b6018bd5bd74e7eb26f7f920b9e517aeaf0f000701b601c58b02000601b601dd20af210cf906001a01b601b701000502e901af02000cff2af50986148f939198db0992c2f0c5b506dab185ddc9038696a5c1e701ea8db08df17ad0938daf37decec0a121b8e2a6c70b92f68ced09f0ecb5d109a9b493bb03a5cee79b038de6dbe901fcfc8add54000a01b301aa8902000a049e01bcef8703000601b301969b759dfd2789ff20b9e517b9990e000701b301c6dd02000501b30140fb20af210cff07001a01b301ae010006049e01832af909861495abfbb9ef0995aba0ebe106dcb9a993a503878eb5cecb01ead5b9e2ad7af5f3cbf337efe38b9d21c388a0ab0b96adb5b909f3f1eb8d09aca3c9cf03a6d0ceaf038ee198c501fdc9fbe950000a01b601b5efed03000901b601bec6eb03000601b601c1af75c28927968320b9e517c0b50e000701b601c7e902000601b6018f20af210d8306001a01b601a9010100000fa702000d852afb09861498b8b0cab90996dfb8fef706ddbdbaee930387cabdd4fd01eaf9becccb7b88e3eb9537f8adb0db21c89b9d9d0b988989df09f5b4c5eb09addba4d903a791c1f9038f9eb6f301fdf0f4af5a000902e80126bbe38b04000901b501bfb2dd03000501b5018cd6f975d48f279c8520b9e517c4830f000701b501c8af02000501b501419920af210d8507001a01b501a6010200000f8702000d9d2b93098614bdcdae91b109a7d1dae4ff06e9ef8fb0bb038d9b9ea1d501eea9f8c7b37ceba6e2ad38dfa8f2c32285fef7f50bacd4fda70a87d586d309bef7e9d103ad9cacf10394fda39b0281c49af77587ddd95e000501b301e8bdb103000901b301c9c1b503000501b3018ed9f177acd727e49d20b9e517efab0f000701b301cef702000601b3019120af210d9d06001a01b3018601000502e8010da12b97098614c3e698b2c509aaba8b8bab06ebf7b2e697038e93aeaeb901eef2829bef7d9187a0f138f0bdbdbf2290a4f1d90bb08ca5f30a8adabc8f09c1e79fe503ae9e94850395f7dff70282928c83018dc9eabf56000501b501f3cec503000901b501cb999903000601b501858577d0e327f0a120b9e517f6c70e000801b5018301000601b501a520af210da106001901b5010f81010100000eff02000da32b99098614c6f2cdc38f09abeea39ec106ecfbc4c185038ecfb6b4eb01ef9687868d7da3f7c09338f987e2fd2295b7eecb0bb1e7fa990a8c9d96ed09c39efaef03aedf87cf0396b4fea50282b984c975bceae74288edb724f9978f1282b58f09b88fd105a3ccb902c9beb9018f9acf77e2e927f6a320b9e517fa950d8fd306bee103d0c901e2c976d742af20af210da30ae50a970983038101e701a5694d372321150f0b07050301130efe010201b9003f0101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block84 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1381,1,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block83 (.nil))
      28 2132 0x2b031505111906182e020f04010103011011000804c201e102000bd529cb09861e8d96b5fccf1287f3ed97c9089aeeebe7e70682d1a4b2c302dea4f9a2cd01d29695c7fb6e8bceabe53285a3ce8b1e8395aeed0a81878fcf08efc6959b08afb4d5e902fac2878902e591c7a301e38e849f5a000601bb01b6db8722b4c6bb13bdbbdf0a9a8d8104f59cad02c9beb97dec896dea93238ad520b9e51586b326000701bb01989f02000601bb01a920af220bd506001a01bb01e00102000011d302000bdb29d109861e9cd4bfcfc11291998cc9a7089f8bb4a1a90685ddd9c38d02dfd991b5e301d382a486d56ec49f89cb329f82bec51e92cea5c30a869a8cc108f48ea5b508b3dbe78702fc84e1e702e6c9a2ad01e482edf160000501b80147dbba8922c6a09513c7beb10a9facef04f7e08302c9beb97eace76dea93239cdb20b9e515919d27000701b80199f102000501b8013ac720af220bdb07001a01b801d2010006038801e729dd09861ebbd0d2f5a512a3e3cbace308a7c4c594ad068bf6c3e4a102e2c1c1dc8f01d4dac184896fb5c0c59732d2c09fb91eb1c092ef0a90c086a508fd9ec5e908bcaa89c302ff8a97a302e9b8d8c101e5ecc19556000601cf01a4f88d22e9d3c913dbc3d509b88fd104fce7af02c9beb97faea36dea9323c0e720b9e515a6f126000701d0019d9502000601d0018320af220be706001a01d001b7010100001103160241040317121a05010c12000704da01119f02000bf329e909861edacce69b8912b6ae8a909f08affdd687b106928fae85b502e5a9f282bb01d6b2de81bd70a6e280e33385fe80ad1ed0b2809b0a9ae680890986aee69d08c4f8abff03828fccdf02eca88ed501e7d694b9018dc9eabf48eeb691238d86fd68000901b80181eedb03000501b80180afdf6dea9323e4f320b9e515bcc50f000701b801a0b902000601b801bf20af220bf306001a01b8019e0100050cad010bfb29f109861eef9fc8b4a112c2dfded2c708b5ceb6d48906969ff4f0ed02e79a929c8301d7c2f1aab570f2a2fdeb33a8a796a51ee4fdf3e30aa1d4d1a1098cb9d19508cad798a70384939b8702ee9d888d01e8f1f6d169edfbdf5b000501b801a4d3f503000901b801859ea303000501b8018186876dea9323fcfb20b9e515cafd0f000701b801a2d102000501b8013be720af220bfb07001901b801118d01010000000c8729fd09861f8e9bdbda8512d5aa9db68308be87c7c78d069cb8df928102ea82c2c2af01d99b8ea7e971e3c4b9b733dbe4f7991f83efe18f0aabfacb850995c9f1c908d3a5bae3038798d0c302f18cbea101eadbc9f56ad895fb62000501e801c887a903000901e8018aa5cf03000601e80187c36dea9324a18720b9e515e0d10e000701e801a5f502000601e801a320af220c8706001a01e801f501010000190114171d0f040308101f0806040114000507ea0110030201010105271c15012f0214030101011213000a0994010c8d2a8309861f9dd9e5acf712decfbce7e108c2a49080cf069fc594a2cb02ebb6dad5c501da879ce6c3729c95979d33f5c3e7d31f93a8d7e50ab18dc7f7099a9281e308d7cccc810388dbaba102f2c499ab01ebd0b3c76b8da3895b000501bb01d9e18303000901bb018ce9a503000601bb01c8a16dea9324b38d20b9e515ebbb0e000701bb01a7c702000601bb01c120af220c8d06001a01bb01e90101000010e302000c912a8709861fa88396b9c312e4e8a788f508c58cc0a6fb06a1cdb7d8a702ecaeeae2a901dacfa6baff72c1f5d5e13486d8b2cf1f9dced1c90ab4c4f0c3099d97b79f08dabc82950389dd92b502f3bed68701ec9ea4d36bb0d6bd64000501bb01e5c7bf03000901bb018ec18903000501bb0182f3b56dea9324bf9120b9e515f2d70f000701bb01a8d302000601bb01d520af220c9106001a01bb01e201000501bb01d702000c972a8d09861fb7c1a08cb512ee8dc6bad308c9a988e0bd06a4d9ece8f102ede382f5bf01dbbbb4f9d972fac6b3c734a0b7a3891fad87c89f0ab9d7edb509a1dfc7b908dee393b3038b9fed9302f4f6b19101ed938ea56be5e3cb4288edb723f7a19966000901bb019184df03000501bb0183b4936df3c524d19720b9e515fdc10f000701bb01aaa502000501bb013cf320af220c9707001a01bb01d60102000010c902000c9f2a9509861fcc9482a5cd12fabf9afcfb08cef9e9ad9506a8eab3d4a902efd3a38f8701dccbc8a2d173c687b0cf34c2e0b9811fc1d3bbe70ac0c6becd09a7eab2b108e4c1ffdb038da3bbbb02f6ebaac901eeaef0bd6caccab364000501d1018eee9103000901d10194b4a703000601d1018abb6ebbdd24e99f20b9e5168bf90e000701d101acbd02000601d1019b20af220c9f06001a01d101c801020000360d1d0f092b03021812190104010e14000801d301c102000ca32a9909861fd6bdb3b2991380d8859e8f08d1e299d3c106aaf2d78a8502f0cbb39beb01dd93d1f78d73ebe7ef9334d3f583fd1fcbf9b5cb0ac3fde79909aaefe7ed08e7b1b5ef038ea5a2cf02f7e5e7a501eefce1c96ccffde75e000501d3019ad4cd03000901d301968c8b03000501d30184b5cf6edfe924f5a320b9e51693950f000701d301adc902000601d301af20af220ca306001a01d301c0010200000f08191503187502010a1d07020414011016000701c00110b302000cab2aa109861feb9095cbb1138d89d9e0b708d7b2faa09906af839df5bd02f2bbd3b5b301dea3e5a08574b7a8ec9b34f69e99f51fe0c5a9930acaecb8b109b0fad2e508ed90a2970390a8f0f702f9dae0dd01f098c3e16d96e4cf4288edb724b2a1c51282b58f09b88fd10599bbd302c9beb901858bf76fa881258dab20b9e516a1cd0d8fd306bee103afe101e2c976d73dd720af220cab0ae50a970983038101e701a5694d372321150f0b070503011310b2010201b900310101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block85 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1381,1,true⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block84 (.nil))
      20 1731 0x20219018e13061702260b0a0c000b03cf01a7299d09861d96bac1abe511c0d6a79aa30cc0bdd2ee9907fabec0aeed05eaf28d88e102d3bfc08fcf01cbd9a6bcc96ad9b8dcd730bff6eff91d8ce0f6af09d9cafce508ccc7eea9088eb3a78302eeeda4e302da918d8101dc8eafd55c000501dd0149afbac721acec891481a79f09f1ee8b04e1eaef02d99e8379fbe36dea932280a720b9e514b3b10d8fd306e6bb038bd501edb376d738c31ec5230ba73c001a01dd01d3010100000b100318172a0401010115031a0f020201010118000903cf0112c902000bab29a109861da0e3f2b8b111c6ef91bbb70cc4f3fa989507fda6f0d59905ecfab0bebd02d4b7d09cb301cca1b091856aff999b9b30d18bbaf51d9786f09309dd82a5b108cfcda3e50891a2dd9702efef8bf702db8bc9dd01dcdca0e161000601f201b5c1f921b8d2c512f7a9a109f5adff04e3c2d313000501f201a6f76dea93228cab20b9e514bacd0d8fd306e8ef038ce101ee8776d738d71ec5230bab23001a01f201c8010200007104030f2028041d180c01040301010115000609e20106060102021801180f0603481b10040108102f13000d06a501ad29a309861da5f8cafed711c9fbc6cc810cc78f8ded9307fedb88e8af05edfec299ab02d4f3d8a2e501ccc5b4fba36b9289babd30d9d5e0b31d9c99ed8509deddf9d708d18ffec30892dab8a102f0afffc102dbc8e88b01dd8399a75c000601d601c1e1cf21bec5e312fad4e709f78df904e4aec513000501d601bcc16dea932292ad20b9e514be9b0e000701d6018da702000601d601e11ec5230bad06001a01d601c301010000011809070701171002020201011917100403020119000c04c901b329a909861db5b6d4d1c911d3a0e5fddf0882f7d1a1f105f18af7a9f502d6a7f0b5fb01cdb1c3b9fd6bcada98a330f3b4d0ed1dabd2e3db09e3f0f6c908d5d88edd089781c9bf02f1f2da9f02dd80c39501ddf882f956000501b80145e6c0d121d09fbd1384d7b909fcade704e6f29b02c9beb97afd9f6dea9322a4b320b9e514c98527000701b8018ef902000501b80138ff1ec5220bb307001a01b801b301000507fe010bbf29b509861dd4b2e7f7ad11e5eba4e19b088bb0e294f505f7a3e1cb8902d990a0dca701cf89e0b7b16cbbfbd3ef31a6f2b1e11dcac4d18709ee96f0ad08dee8af91089fcfebfb02f4f88fdb02dfeff9a901dfe1d69d57000601bb01affed521f3d2f11398dcdd0a86edc304ebf9c702c9beb97bfedb6dea9322c8bf20b9e514ded926000701bb01929d02000601bb01bb20af220bbf06001901bb0112950101000011fd02000bc929bf09861dee9aa2d6eb11f5a9aeb48d0892b5daf4e305fcb8ba91af02dbbcc8fca101d0bdf8cac76d9aacf09931d1e5ed971de4a3c1c109f6e195eb08e6b5f4e708a6e6b3ad02f7bcd1cd02e2a2918f01e1a4b0fb61000601d601ed9d832291938713a9b6bb0a8fcda504f0958102c9beb97ceacd6dea9322e6c920b9e514f0df26000701d60194fb02000601d601ed20af220bc906001a01d601fc010200000105010301010116110977120203023013020202141a000b03b501cb29c109861df3aefb9d9111f8b5e3c4d70893e9f387f905fdbccbec9d02dbf8d182d301d0e1fdb4e56dad9d8fbb31dab092d51de9b6beb309f8bcea9108e7f8cfc508a89e8eb702f7fdc59702e2dfafbd01e1cba9c156000501d10146f9bcd9229786a513ace2810a91ad9f04f180f314000501d10180976dea9322eccb20b9e514f4ad0e000701d10195c102000501d10139f720af220bcb07001a01d101f7010100001304171604140413111f050810010e14000701e50111ef02000bcf29c509861dfdd8aca9dd11fececde5eb0896d2a3aea505ffc4efa1f902dcf0e18fb701d1aa8789a16dd2fdcdff31ebc4ddd11df3dcb89709fbf492dd08eafe858108ab8dc4cb02f8ffacab02e3d9ec9901e2999acd5b000601e40191fc8522a2ece113b3b98d0a94ed9304f2d8d713000501e401abab6dea9322f8cf20b9e514fbc90e000701e40196cd02000601e4018b20af220bcf06001a01e401ee010200002103131d181201052d030606010204040101120000001f0117050b0d1718192408050c28000a01bf010bd129c709861e82ed84f0831281db82f6b5089886bbc1bb0680c980fce702ddace995e901d1ce8bf3bf6de5ededa131f48f838f1df8efb58909fdcfe78308ecc0dfdf08acc59fd502f9c09ff502e4978ac701e2c09393018dc9eabf479e9bdb22a8dfff13b6e4d30a96cd8d04f3c4c902c9beb97dc0f56dea9322fed120b9e514ff970d8fd306bee103979301e2c976d73a9520af220bd10ae50a970983038101e701a5694d372321150f0b070503011311e9010101b5001f0101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block86 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1381,2,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 207 0xfb90200050601b10100050601ab0100050601a9010005060189010005060183020100000f810700050601f30100050601e50100056601e3020a08075007020202010101161901040d070112050ee11800054301d7023c0b3606191a050906030a0d00051601cd021401040201090d021829291b0b011000063701c70208070f3911020101023005050806010110050ec5020300000ebf1c00051c01b902040f3509080601041414040d06060e050200000ea517000506019f01000506019b020100000e9902010900430101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block87 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1381,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block86 (.nil))
      36 193 0x11910200050601f70100052001ed020e030105012a1e1717060d06010d08010201120502000010e51b00050601d90100050601cb0100053801c3024b01111007010501331005020c0510c11200051b01b5020f02040132180a090233090305060101100510b30203000010ad1c000506019501000506018f0100050601850201000010810700050601fb0100050601f10100052101ef0209080401020414410205160d1608060210050fed020300000fe5020100000fd702012400470101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1303component_02Block88 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1381,2,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block87 (.nil))
      36 320 0x13c502000506019b01000506018f0201000013890700050601fd0201000012ed0215011b1232073b01090201010c0512eb1800051901d702010402470104070b0119180e07040e0512d51400051b01cb0215020118090f2209021b170103090b02100512c91600053301c7021d0103013218140301110403180c010202050102140502000012b702031504052b740a060e1c12070c0512b50203000012973400050601ff0100057101fb020103031502014818110f010802020301100511f91600051b01f102090805020e061b010e04061834080c01100511ef1600053501ed02150401010116020e200217310d060204100502000011e3020a07181813051302110a1106011402010101120511e10203000011d53600050601bb0201000011a102100d040101011519020e0919182f01011005119f02031e00450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block89 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1381,1,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 235 0xfb90200050601b10100050601ab0100050601a9010005060189010005060183020100000f810700051f01f5021008180b040204010108291302040e050ef31400052101e50100056d01e3026004100424050714041803030905040110050ee11600054c01d702102013051815030506060201010201011200065201cd020204040101011e110187031b0418090c020101121600053701c7022c1035020101010111190a0111040e050ec5020300000ec11a00051e01b9021507180413051413020201390703040210050200000ea719000506019f01000506019b020100000e9902010900430101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block90 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1381,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block89 (.nil))
      36 202 0x11910200050601f90100051c01ed02202e280302023302070a020102010e0502000010e51700050601d90100050601cb0100053801c3020e030217021206140477050a25160e0510c11400051901b502052c081e070501012a080e0205020e0510b31400051b01af0100051b01970229020522091a1b1414090a05109502030000108f1600050601850201000010830700050601fb0100050601f30100051f01ef02090f040817010e0a780a0e1b0d090e050fed020300000fe5020100000fd702012200470101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block91 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1381,1,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block90 (.nil))
      36 303 0x13c702000506019b01000506018f02010000138907000506010501860112ed020805091a1848020b030101070c0512eb1300051901d7020e07050208211807130201012d1d0e0512d51400051901cd021c0a0e201d040303011524020b030e0512c91400053101c7020e070301031e121701121e21070206011200056d0112b7020b0719171f150101010a0a120a190e0512b50203000012991b00050601ff0100056901fb020711531b060f010a0803020201010e0511f91400051701f1021825250c10200209080203010c0511ef1200053301ed0207011e17010c0a080f032e0209010708100502000011e30206141816013012070e0a02020d060101100511e10203000011d53400050601bb0201000011a102033b020d67060804321501010c05119f02031a00450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block92 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,false⟩,⟨1381,1,false⟩],1383,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block85 (.cons rankEight1155Head1303component_02Block88 (.cons rankEight1155Head1303component_02Block91 (.nil))))
      20 1351 0x13e7020b04020a0d16030f08015c1a19012110101400051b01073101e702030c05074830050c020203010c0513e30203140006150119050f1e2a0402030c0c1a0f04040e0f000709aa0113e302000af728ed09861c9ac9f494d510f6acac8cb30c8bb1faf6c907d8d9fce2dd05d28ee4849102c89dfef69f01c4f8b2c6f96794b2eea72ef1ffeca91c9199c0ff09b0b395d508a886ecd907ebfa9d9302e2d7cef302ced3b4b101d4e7e2c5018fb6849546f7f697209f9eb913acabef0a9190f1068ae9d702e1e1d975f5f36fa1b162cfe520eff720b9e513dce108fbcf06bee102fec50199000501c40136d31ec5240af707001a01c401e20102000013c302000b8128f709861cb4b1aef4931185eab5dfa50c96b9dd9fbf07dfdef5c2cb05d7a3bccab702cacaa7969901c6accada8f67f2e48ad12f9cf3a7df1caaf8b1b909b8fdbb9308afd4b2af07f390e4c502e59c90e502d185cc9701d6aabda30190b9a0d347b8e9e120bcdecf13be85c90a9ab3d70690b2a102e4a5af76e1e570879763aa83218e8120b9e513eee70983e906bee10381a3019e000601c101851ec5240b8106001a01c101c201020000000b8f298509861cd8c29ae09d119bc1a9d3ab0ca5f7e6f2b107e9cc9ec8e505dec0b8c6b902cdeedfc2f701c8a8ecc1e168f6f5e5bf2fd8fbae911ccefd9bd709c4ff899d08baa7adc107fd96e28b02e8e2b9eb02d4b2a0d901d8bb898d0191f0fbdd4893d8af20e685a113d6e9c70aa7b199069897ef02e7eac177f8eb7195d964a8ad21b88f20b9e5148889098fa706bee103858d019b000601c401cb1ec5240b8f06001a01c4019701010000138d02000b93298909861ce2ebcbece911a1da93f4bf0caaae8e9cad07ecb4ceef9105e0c8dbfc9502cee6efcfdb01c8f0f6969d699cd6a4832fea8ff98d1cd9a395bb09c8b6b1e908bdace2fd088086989f02e9e4a0ff02d5acddb501d988fa990192a5baa948add3b320f1ebdd13ddf3eb0aab8bf5069ab4f302e8ebfd78a3ff71beb564ccb921c49320b9e5148fa50992cb0198000501c4019901000601c401df1ec5240b9306001a01c4018c0102000001070081138702000b95298b09861ce880a4b38f11a4e6c985890cacc9a1f1ab07ede8e782a705e1ccedd78302cfa2f7d68d01c994fb80bb69afc6c3a52ff2da9ecb1cdeb692ad09ca92868f08beefbddb0881bdf3a902eaa594c902d5e9fbe301d9aff2df62e79cf144aee5c720f7defb12d2ca9f09e28ec104da9fed02c9beb978b9c964debf21ca9520b9e51492f309949d06bee10386df019e000601c101e91ec5230b9506001901c10113860102000012fb02000b99298f09861cf2a9d5bfdb11aaffb3a69d0cb0ffc99ba707f0d197a8d305e3d5918cdf02d09b87e2f101c9dd84d4f769d5a781e93083eee9c71ce8dc8c9109cdc9aedb08c1f4f3970884ada9bd02eba6fbdd02d6e4b8bf01d9fde3eb67000601d801d4cbf92183c5b713e8c3a109e5ceb504dbf7d102d5f2bd78e4dd6dea9321d69920b9e5149a8f0d8fd306bee10387eb01e2c96ffd37fd1ec5230b993b001a01d801fa010200000f010201170147010c070515031302041016000a01c5010b9f299509861d81e7df92cd11b4a4d2d7fb0cb7d1849aa107f4eddfe29505e6e1c69da902d1cf9ff68701cac99393d16a8df7dfcf309dcdda811cf89582e709d2dcabcd08c6bd83b10888d4badb02ece9d6bb02d89c93c901daf2cdbd018dc9eabf48fbc4bf21959f9113f392d709eaeea304debba702d7a9db79a5bb6dea9321e89f20b9e514a4f90d8fd306e1d30389bd01ec8b76d7389b1ec5230b9f0ae50a970983038101e701a5694d372321150f0b070503011312e9010101bb001f0101000100
      (by decide) ⟨691, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block93 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1373,1,true⟩],1695,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2152 0xf9102000da12b8f098614b4c9d9ccbd09a3c4b4aeb306e6edf399bf038bec91ba9101edc0f0efd77cb4a2df8938c6a788a721f6fdebb10ba7d4cebb0a839db5f709c1e79fe503abdf91fd0395f7dff70280d2d7cb55000a01b601f3cec503000a01b60186f102000601b6019afd77d0e327f0a120a1dd17f6c70e000701b601b5c102000b01b601a101001a01b60190010200000f8f02000da32b91098614b7d3e8e4f709a4f7c6f3d906e7f1a2f6fd038ca7ecfbf301ede4dafdc57cc784fedb38ceeaffb521fc8cffd30ba9aefff10a84df80a509c39efaef03ac9fd5b70396b4fea50280f9b3a15a000501ad01050b8a01f9978f03000901ad01c7f29303000501ad018eb0b777e2e927f6a320a1dd17fa950f000701ad01b68302000901ad01210da303001a01ad018e010006049101ad2b9b098609abf7a3ce9706ed8291cab3038ed2b6c4dd01ef97edc2eb7da4f09cf538f9bed2fb2295d8e4fd0bb1f2f6ff0a8ca6f48b09cab5c2a103aee2a6d90398e7968b0282bafdcf4a000a01b40195828103000901b401a7c9b703000501b4018f9bd978bd872894ad20a1dd188c9b0f000701b401b8cd02000b01b401ad01001901b4010f8101010000010700810ef302000db92ba7098609b4aa92edfb06f396affba70391b8dbcfa901f0eeea95ff7e95bddae139acd69dcf22b4b3dec90bbc919fc30a95b0b29f09d383e4dd03b1e5bbb5039bd6cc9f0284a3a3d359000a01b001b6b5bd03000901b001acac9b03000601b0019cb579a9ab28b8b920a1dd18a1ef0e000701b001bbd902000b01b001b901001a01b001f2010200000ef102000dbb2ba9098609b5dda5b3a106f499dfd8e50391f4b7918b01f192d4a3ed7ea89ffab339b59a94dd22b9c2f2eb0bbdebd0f90a96f1fccd09d4bbbfe703b2a5feef039c93eacd0284c9ffa954000a01ad01bbfe8703000901ad01ad928103000501ad0190b1ef79bbb128bebb20a1dd18a5bd0f000701ad01bc9b02000b01ad01bb01001a01ad01f001000602d901c52bb3098609bcdd828ddf06f9aaceac9b03949f80d9f501f2c5e6e9937f868b98cd39dfede8a322d38ed8950bc6afc8870a9eb9f0b309dbd2879903b4e8d091039ec682b302868bc9d7018ce0eda741d7eedf25d7e8f957000801af0105b18eff04000601af019d917a95cf28dcc520a1dd18b7c30e000701ac01bee502000901ac01200dc503001a01ac01e301000502d001db02000dcd2bbb098609c2a9cca2f706fdb88da29303968deee0fd01f3d58fa0cb7fd19497953a81fdc4db22e7cba99d0bcd998ddf0aa4c099eb09e1b0f3c103b6eaddf903a0bafbeb01f9f0978d77d7a5a152000501a401d995cb03001101a40191f2f95bedc528f4cd18c5fb0c000701a401c0ed02000901a4011f0dcd03001a01a401da01000605be01d32bc109860780c29cbacd0397c181a6a301f4c0cdca95018089baf68b3a9bc9aa8522f6f8e6830bd2a8a2810aa984f8f509e5d884df03b8aca8a703a1f2d6f501fadeb493788c8aff49000501a701e8f59503001201a701b3a75bedc52986d318d0e50b000701a701c2b302000b01a701d301001a01a701d301000502f901cd02000dd92bc709860783ccabd3870398f493ebc901f5ac8bf3df0180c1e1d5813ab5958faf2386a6a2e90bd7b7b6a30aadc9d7ff09e9ff95fd03b9edf2d503a3aab1ff01fbccd19978c0f0dd41d7eedf23f8d4df55001101d20192f3d55bedc52998d918dbcf0c000701d201c3f902000b01d201d901001a01d201cc0102000026460401012b0301010705030206011400051401132806021201057701062a04010112011011000b049901df2bcd09860786d6baebc1039aa7a6b0ef01f697ca9da90180fa88b3f73acee0f4d92395d3dfcf0bdcc6cac50ab28eb78909eea6a79b03bbafbd8303a4e28d8901fcbaee9f78f5d6bb49000501a10188b4a903001101a10193b4835bedc529aadf18e6b90c000701a101c5bf02000901a1011e0ddf03001a01a101c5010100000eb302000df12bdf0986039ec0de80e101f8da859a870182a2fcd0d93b9bc4a4d723c3dc96810bebf487ab0abfdcd4a709fb9bdaf503bff49c8d03a9899ea701ff85c5b17a9487d54d0005019e01b7d387030011019e0194f58d5bedc529e0f11986f70c0007019e01ca9102000b019e01f101001a019e01b201020000000df72be50986039ff3f0c68701f9c5c3c3d10182dba3afcf3bb5908a8123d389d2e70bf1839bcd0ac4a1b3b109ffc2ec9303c1b5e6bb03aac0f9b101fff3e2b77ac8edb34a000501d401c7b2d103001201d401b5bb5bedc529f2f71991e10b000701d401cbd702000b01d401f701001a01d401ab010100001b041403110d2704010101010130050a040401180005180116010205100817191101010202011809090618011415000a03d8010dfb2be9098603a0eba7c9cb01fa8d97dfad018380e7eef33bc697f89d23dda7fbab0bf4b7feb90ac7a4c88d0a82b2a2a703c2b6edaf03abbbb68d0280bda0bb7aec86c7440005019e01d1f2ad030012019e01e0af5bedc529fefb1998fd0b0007019e01ccdb02000b019e01fb01001a019e01a7010005019e010dfd2beb098603a1a7838bad01fab181ed9b018393ca8ec53bcedbefab23e2b78fcd0bf692afef0ac8e692bb0a83e9fdb103c2f7b0e903abf8d4bb0280e1ffbd7afdd391440005019201d7929b03001101920195f5e95bedc52a84fd199ccb0d8fd306b9f903cd9d1500090195011d0dfd03001a019501a50100050195010e892bf7098601848497ccb13c81f3b9ff24819289990c80b0d8b30ad1efd0cf0a8cb89fed03c5fac5c503aee88acf0282beb9c97be79ecd41d7eedf24f6d1af11f586f709b18fe904a1fbc702c7ca910196f6c56d98db2aa98920a1dd13adeb0bc5b106b9f902f7b701e1a175ff35d120971c0e890add0a970983038101e701a5694d372321150f0b07050301130e990101019200370101000100
      (by decide) ⟨847, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block94 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1373,1,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block93 (.nil))
      31 2596 0xcab2a9909861fd3c2bfc5c912fef4d9a9df08d0faeeb5f106aaa6f38df502f0a8fa91fb01dcfefcbdfd73e0fe94a334ceff94ed1fc8ffbfdb0ac2ffeac909aa8092dd08ed90a297038e80869f02f9dae0dd01eee6b6f96cc5eab75c000501bf0197a3bd03000901bf0195ce9b03000601bf01a99f6fa881258dab20a1dd16a1cd0e000701bf01afe102000601bf01d72097220cab06001a01bf01c50100080ecf0110bf02000caf2a9d09861fdde49cecb5138588f7dad308d3e193c0bd06acadd2c8f102f1a0b195bf01ddc6d0d9d97486c2d3c734e08783891fd39de89f0ac6b4cdb509ad83a7b908efffd8ab038f818d9302fad59db901efb3eea56ce983cb5f000501bc01a3819903000901bc0197a4df03000501bc0184d4936fcc8d2599af20a1dd16a8e90f000701bc01b0ed02000501bc013deb2097220caf07001a01bc01be01020300080d9001bd2aab09862081daa3b4af139acfe285e908ddc795a5c706b3c5a0d7a302f4c2b1e1ed01dfc1b7badb7589f2b185359be2c4eb1ff787f68d0ad2ada7af09b7ceaffb08fa85d5f10392c4e5a902fe81f1fb01f1c2efff6de49bd15a000501bb01cc899b03000901bb019d93cd03000501bb0185eaa970cab725c3bd20a1dd16c28b0f000701bb01b4d702000601bb01b12097220cbd06001a01bb01a501010000109f02000cc12aaf0986208bfc80db9b13a0e480b6dd08e0adbab09306b5cc80929f02f5b9e8e5b101e0898bd6b775afb6f0a935aceab3872081a69ed10ad5e28a9b09bad1c4d708fcf58c850393c5ec9d02fefcaed701f290a7ab6e87b4e564000501d701d7e6f703000901d7019eea9103000601d701959d70eec325cfc120a1dd16c9a70e000701d701b5e302000601d701c52097220cc106001a01d7019e010200001505140219190f020202010101270e0705060101141a0007118b01109502000cc72ab50986209baeccd5bd13aa82ae808b08e4c6f2808506b8d68faad902f6ecfbaad701e0f4ca808175e7ddcf9f35c6b698b12090d3dbb70adaf19ebd09bf96a3e109819c9da3039587b6cb0380b489e101f384baad6ebc9ac35f000501b801e9b3c103000901b801a1abf703000601b801d5cb71a4d525e1c720a1dd16d4910e000801b801b501000601b801e32097220cc706001a01b80194010006078f01c92ab7098620a0bfbba8f313ad8cbd98c508e5fa84c5ab06b9d9bf889702f7a8d6ecb901e198b48def75fabfeef135cefa8fbf2095e2efd90adccbcff309c0d7ee8f0982d3f8ad0395c7fa850380f1a88f01f3ab96836ecde78d5a000501b801efa2af03000901b801a2979903000501b80186eb8571b6db25e7c920a1dd16d7df0f000701b801b7fb02000501b8013eed2097220cc907001a01b8019101000601b801cd2abb098620aae198cfdf13b3a0dbc9b908e8e0a9cff706bbe09ec39302f8a08deffd01e1e088a9cb76a084ae9535e081fddb20a081989d0ae080b2df09c3db82eb0985c3aec10396c980f90381ebe4eb01f3f8cdaf6ef180a15a00050cdb01fb808b03000901b301a3eddd03000601b30195f971dae725f3cd20a1dd16defb0e000701b301b98702000601b301812097220ccd06001a01b3018b010006078901d32ac1098613bcbf8992e708ecf9e19fe906beeaaddbcd02f9d3a0b5a301e2cbc6d39576d8ab8d8b35f9cde38520afaed5830ae58fc78109c89fe1f50989eabfdf03988acba70383a3bff501f4ece0b150000a01b6018cccd503000901b601a6afc303000601b601d6a77290f92685d320a1dd16e9e50e000701b601bad902000601b6019f2097210cd306001901b601108102000508bc01ff02000cd52ac3098613bfc998aba108eeacf3e58f06bfedddb98b02fa8efbf78501e2efb0e18376eb8dacdd368291da9320b4bde9a50ae6e9f8b709c9e1aca3098ba29ae90398cb8ee10383e0dea301f593bc8754000a01b60192bbc303000901b601a79ae503000501b60187ebe172a2ff268bd520a1dd16edb30f000701b601bb9f02000601b601a92097210cd506001a01b601fe01000508bc01f502000cdb2ac9098613c8e7c5f4cf08f2c6abb58106c2f7ecd1c502fbc28ebcab01e3daef8acd77a3b48bd3369bddbfbd20c3eba68b0aebf98cd909cea68bad098fc9ac87039a8cd98f038598b9ad01f687cf8954000a01b301a4888d03000901b301a9dccb03000501b30188ac8f72d991269ddb20a1dd16f89d0f000701b301bcf102000601b301c72097210cdb06001a01b301f401000508bc010ce52ad3098613d89a91eef108f9c6888fbf06c888dba4fb02fdecd8859501e58e81cff378819fa9ed36c6b1938320ddb78bb50af4bd83e709d5edff930996dff3b9039ccfaab10387cad19301f7c999b751000a01b701c1b2b303000901b701adf4f503000501b7018997b173b3af26bbe520a1dd178aa30f000701b701bfcf02000501b7013ff92097210ce507001a01b701e50101000001070081000cf92ae7098613f6ffa9e3b50987c5c1c4bb06d2aab8cbe70382c1eb96e901e7f4a6dabf79bcf5e6a1379bd8ba8f2190ced6890b85c4f28309e4fde6df09a58d829d03a1d4ccf5038caf80df01faccae935b000901b30125fc86ff04000901b301b6a5c903000501b3018aedf574e7eb26f7f920a1dd17aeaf0f000701b301c58b02000601b301dd2097210cf906001a01b301c701000501b3010cff2aed098614809dd7ace3098bdef994ad06d5b4c7e4a10383f4fddc8f01e8dfe5848979f59cc59737b5a49fb9219ffc92ef0b8ad486a509e9c2c5e909a9b493bb03a39697a3038de6dbe901fbc0c19551000a01b3018dd3c903000901b301b8e7af03000601b301aea3759dfd2789ff20a1dd17b9990e000701b301c6dd02000501b30140fb2097210cff07001a01b301bf01010000000d832af109861486b1f5ddd7098ec59e9ef906d7bba79f9d0384ecb4dfd301e9a7b99fe57a9ae184bb37c6ac8dd521aa9abbb30b8e88e99109ecc5dac509aca3c9cf03a4979e97038ee198c501fc8df8c157000a01b60199b1a503000901b601babdf303000601b601d99775c28927968320a1dd17c0b50e000701b601c7e902000601b6018f2097210d8306001a01b601b9010100000fb702000d852af309861489bc84f691098ff8b0e49f06d8bed6fcdb0385a890a1b501e9cba3add37aadc3a48d37cef084e321afa9cfd50b8fe39ac709ee87a4f309addba4d903a4d7e1d1038f9eb6f301fcb4d4975a000901b601269fa09304000901b601bba99503000501b6018beed175d48f279c8520a1dd17c4830f000701b601c8af02000501b60141992097210d8507001a01b601b6010200000f9702000d9d2b8b098614aeb5bb9bc909a0de8fa3e706e4e793dec3038af4dab6cd01ecf99cd3fb7c8ede9fe538b59f9a8b21ecdfc2ed0ba49febcf0a809aa19b09bef7e9d103aade8b890394fda39b028085a09f018ce0eda741d7eedf24e8bdb111f586f709b18fe905c5b0ad02c7ca91018df08977acd727e49d20a1dd17efab0d8fd306b9f903cef701e1a175ff42912097210d9d0add0a970983038101e701a5694d372321150f0b07050301130f96010201b9003b0101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block95 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1373,1,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block94 (.nil))
      33 2573 0xbc929b709861dd88891cdf311e884f0fbc5088cb0e1f2ab05f881d0a99702d9baf5fbb901cfa3ad96ef6cc9b085f131acfec8bf1dce98ded909efb2f4f308dff2d78f08a6e6b3ad02f5a69d8502e2a2918f01dffdab8358000601bb01ed9d8321f7ebaf13a9b6bb0a8fcda504ecc69913000501bb018e856d98db22e6c920a1dd14f0df0e000701bb0194fb02000601bb01ed2097220bc906001a01bb019301010000128f02000bcb29b909861ddd9980a1a911eb8f8093ff088de3f4b7d105f9858086d502d9f6d1bd9b01cfc797a4dd6cdc92a5c331b5c2bfcd1dd3a7f2fb09f18da6a908e1b4a1bd08a89e8eb702f5e6e0bf02e2dfafbd01e0a486d960000501d30146f9bcd921fdda9d13ace2810c000501d301edb1bb03000501d301a3bf6d98db22eccb20a1dd14f4ad0e000701d30195c102000501d30139f72097220bcb07001a01d3018e010200001405010103161702010a04130e171a191016000704c001128502000bcf29bd09861de7baddc89511f1a39ec4f30890ca99c29d05fb8bdfc1d102daee88c0df01d08eebc0b96d81d6e4e731c6caade91dddc69bbf09f4c2899508e4b7b69908ab8dc4cb02f6e7e7b302e3d9ec9901e0f1be855b000601b80191fc852289b7f913b3b98d0b000601b80187ff02000501b801ceb36d98db22f8cf20a1dd14fbc90e000701b80196cd02000601b8018b2097220bcf06001901b801128402000607b401d129bf09861deccbcc9bcb11f4adadddad0891fdac87c305fc8f8f9f8f02dba9e482c101d0b2d5cea76d94b984b931cf8ea4f71de2d5afe109f69cbacb08e5f980c708acc59fd502f7a8aaed02e4978ac701e19899db56000601bb019e9bdb228fa6e713b6e4d30b000501bb01eff3a102c7ca917ce3ed6d98db22fed120a1dd14ff9716000701bb01979302000601bb01952097220bd106001a01bb01ff0101000011f702000bd529c309861df6eda9c2b711fac1cc8ea10894e3d1928f05fe95eeda8b02dca19b868501d0faa9ea836db9fdc3dd31e09693931decf3d8a509f9d19db708e8fc95a308afb4d5e902f8a9b1e102e591c7a301e1e5d18760000601cd01b6db87229b84c313bdbbdf0b000501cd01f1c9e503000501cd018ee16d98db238ad520a1dd1586b30e000701cd01989f02000601cd01a92097220bd506001a01cd01f6010200000f252b072a180a0904020a1000070da80111e902000bdb29c909861e869ff5bcd91283dff9d7cf0898fd88e28106819ffdf2c502ddd4adcbab01d1e5e893cd6df2a4a2d331f9e1f8bd1dfca1958b09fee0b1d908edc0f4ad08b3dbe78702f9eafc8f02e6c9a2ad01e2d9e489018ce0eda747dbba8922acd18d13c7beb16c000501ba01f48bcb02c7ca917dcf8f6d98db239cdb20a1dd15919d16000701ba0199f102000501ba013ac72097220bdb07001a01ba01e801000501ba01cd02000be729d509861ea5858db19d12969cd4eaab08a1aff881e50687b49ca3b902e0bad2d5f701d3bce4e6e16ee2f1e0bf32acf9c3911e9afc8ed70a88feda9d08f6cab2c108bcaa89c302fcee90eb02e9b8d8c101e4c28a8d67efbee35e000501ba01cfeaa103000901ba01f98f9702c7ca917ecfeb6d98db23c0e720a1dd15a6f116000701ba019d9502000601ba01832097220be706001a01ba01cc0102000011b302000bf329e109861ec3eaa5a5e112a8d9affd8708a9e2e7a1c9068dc8bad4ad02e3a0f7e0c301d593e1b9f56fd3bf9eab32e0918de51eb9d788a30a939d82e108ffd3f0d508c4f8abff02fff1a5c702eca88ed501e6aab09168d98a9f41d7eedf22f383b56c000801b70104fe92e302c7ca917fd0c76d98db23e4f320a1dd15bcc517000701b801a0b902000601b801bf2097220bf306001a01b801b2010005079b010bfb29e909861ed8addff3b912b581ecdeef08afafb1b6e10691d5f9caa502e58fe5e7cb01d6a389f1ad709ec89cf33382a0ea9d1ece93d9ab0a9a86c8b90985da9a8d08cad798a70381f3b3af02ee9d888d01e7c59ee9699fbcc75b000501b8018abeed03000901b80181bfeb03000501b80180a6af6d98db23fcfb20a1dd15cafd0f000701b801a2d102000501b8013be72097220bfb07001a01b801a101000601b8018729f509861ef792f7e7fd12c7bec7f1cb08b7e2a0d6c50697ea97fb9902e7f68af29701d7fa86c4c1718f95dadf33b5b8b4f11eeceed2f70aa4a4f0fd098ee3d8a108d3a5bae30384f6c88b02f18cbea101e9adc4ed6a8988835a000501b801add88103000901b80186c3b703000601b801a78b6d98db24a18720a1dd15e0d10e000701b801a5f502000601b801a32097220c8706001901b801118902000601b8018d29fb09861f86c5c3e29f12d0dcf5baf908bbfbd8a6b7069af4a793d302e9a99db7bd01d8e5c4ee8b71c7bcb9d533cf849a9b1efc9c8fdd0aa9b4859f0993a8b7ab08d7cccc810386b892b902f2c499ab01eaa1d7ef6abdede15a000501b801bfa4cb03000901b80189859d03000501b80181e7b96d99a724b38d20a1dd15ebbb0f000701b801a7c702000601b801c12097220c8d06001a01b801fd010005068b010c9129ff09861f90e7a1898b12d6f193ebed08bee1fdb183069cfb86cecf02eaa0d4bb8101d9ad9989e771ed80f8f933e08c88b71f86bab8a10aace8e88b0996abcc8708dabc82950387b999ad02f3bed68701eaef8f9b6ae186f55b000501bb01cb82a703000901bb018adbe103000601bb0192ad6dbdb324bf9120a1dd15f2d70e000701bb01a8d302000601bb01d52097220c9106001a01bb01f50101000010eb02000c972a8509861fa099ed83ad12e08fc1b59b08c2fbb580f506a08595e78902ebd3e780a701da98d7b3b172a5a7d7ef33f9d7ede11f95e7f5870ab1f7fcad099af0ab9108dee393b30388fae3db02f4f6b19101ebe3a29d6b95ecd364000501b801dccef103000901b8018d9dc703000501b80182d2db6df3c524d19720a1dd15fdc10f000701b801aaa502000501b8013cf32097220c9707001a01b801ea01020000000c9f2a8d09861fb4dda7d18512ecb7fe978308c8c7ff968d06a492d4dd8102edc2d587af01dba7ffeae972f0b0d6b7349be7ca991faaa4c68f0ab8e1c28509a0f6d4c908e4c1ffdb038afcf1c302f6ebaac901ecfe90f56bdc9efb61000501e001f48aa903000901e00190cacf03000601e001a8c36ebbdd24e99f20a1dd168bf90e000701e001acbd02000601e0019b2097220c9f06001a01e001db010100001e05190603272e26010605010c0000000503020e07031812061827120d030e24000a01bf010ca32a9109861fbeff84f7f112f2cc9cc7f708cbaea4a0d906a699b497fd02eeba8c8af301dbefd486c57395f595db34acefb8b51fb4c2eed30abc96a4f109a3f9e9a508e7b1b5ef038bfdf8b702f7e5e7a501edcbc8a16bffb88f41d7eedf23ffe88511f586f709b18fe90592a19302c7ca910183d3b76edfe924f5a320a1dd1693950d8fd306b9f903adc901e1a175ff3daf2097220ca30add0a970983038101e701a5694d372321150f0b070503011310d3010101b500390101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1303component_02Block96 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1373,2,true⟩],1663,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 175 0xfc10200050601bb0100050601b9010005060199010005060193010005060191020100000f830700051f01f50206490b060202030b110d130a01020e050ef3020300000ef11a00050601e50100050601dd0100050601d50100050601cf0100052001c7020b0701042a18200118130103010d06030102121500052201b50100050601ad0100051c01a9020e011830130c09081403010d0a020e050200000ea7020100000e9b02011f00430101000100
      (by decide) ⟨831, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block97 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1373,2,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block96 (.nil))
      36 191 0x1101000501940111810200050601f90100050601ed0100050601dd0100051e01d70203121c0610110802021209170e0a0101100502000010c71900053a01c102080503020101120a1412065f0d0c34120201120510bf1800051701a90270060137281a17010c0903010c0510a71200051e01a10100051e019702010a010f30019a130503090c010c05109502030000109319000506018d0100050601830201000010810700050601f70100050601e7020100000fc902010900470101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block98 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1373,2,true⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block97 (.nil))
      36 199 0x13b50200050601a90100050601a30100050601970201000013850700051e01ef02060304010217012e060d1f08100d0903100502000012e31900050601df0100051f01cf0210142d020130150a2303010101010e0512cd1400052b01af010005060195010005060191020100001287021a0a1817170215092702010211060e0512850203000012832000050601f90100052301eb020b0a071817081d0702020112061104190201120511e90203000011cf1e00050601b50201000011a502010900450101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block99 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1373,1,true⟩],1375,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block95 (.nil))
      26 2398 0x3010102010c0c31541a06022c06020c06051213000701fa0114bd02000ae528d309861bd7bcf582e710ce8af9b4f10beed0fba5e307c6b3c2e9bf05c4d8fde6fb03fa9afeb7a102c29196a39501c1a3f3e1f3659effd7ed2e82ba85831bcea2e9b5099a8bcde70894a3d19307df84e9b902dc8bf0b102caaca39301d0edc3b7018dc9eabf45cf96bd1fd2c4b312fea98509f9839b0680e78502db989373ddb16dea9361adaf20b9e520a1dd13bca308eced06bee102f9cf01e2c96ffd35f91ec5250ae501ab001901f90114bc0102000020010101190e0632180218020b06040210000000020201020101180124601a010603031201021b16142f000a0af6010af728e509861c85d4d8f1cd10e9e68290fb0c82b6cad5a107d2ffe9d99505cdf7abb0a90480e7c3c78b02c6aacdf38701c3e6aeded166c7f3f4cf2ecf9db5811bfcab9fe709a9b98acd08a1f1eeb107ebfa9d9302e0d0cfbb02ced3b4b101d3c9fcbd018fb6849546c3a9bf2087aa91139dffd70a89cf89068ae9d702dfdbb1759ebb6fa1b162cfe520eff720a1dd13dce108fbcf06b9f902fec5019b000501c10136d31ec5250af707001a01c101fd01000601c1018128ef09861c9fa98292db10f998ce8b9d0c8db6939aa707d9ffc6b3d305d3889a83df02c8d597bbf101c599c1a3f767a5df92e92ef9f188c71c95f7859109b1fd81db08a9b9e29707f390e4c502e393a0dd02d185cc9701d58bc6eb0190b9a0d34783ecf920a4d4b713afcca10a92eaff0690b2a102e29d977689dd70879763aa83218e8120a1dd13eee70983e906b9f90381a301e1a16ffd37851ec5240b8101a0001a01be01dd01000601be018f28fd09861cc39f88dad5118edfb8b6b30c9ce8df94c907e3e5c898dd05da9fe8929102cbf798889f01c794a884f968a98ef0a72fb5cccaa91cb9e192ff09bdf5dbd508b484ead907fd96e28b02e6d6f8f302d4b2a0d901d79ac8c55c000601be01de989720cddcb913c89def09dceed304d49fbf02d3c18b779ff36d98db21b88f20a1dd1488890d8fd306d88303858d01e9bb75ff37cb1ec5230b8f3b001a01be01b101000601be0193298109861ccdc0e681c11194f3d6e7a70ca19be2c9e507e6cbeda3a905dca6c7cd8d02cceecf8be301c7dbfca0d568ced3afcb2fc6d4b8c51cc3ffbbc309c1aabec108b787ffb5088086989f02e7d7ffe702d5acddb501d7e7fff15c000501be0147f7fffb20d9ba9513cfa2f309e0aec704d5f68302d4bb9f77cae76d98db21c49320a1dd148fa50d8fd306dab703869901ea8f75ff37df1ec5230b933c001a01be01a501000601be0195298309861cd2d1d4d4f71197fde5ffe10ca3b5a4a4b307e7feffe8cf05dda9f7aacb02cdaaaacdc501c7ffe6aec368e1b5cf9d2fcf98afd31cc98ecfe509c384eff708b8c9c9e30881bdf3a902e898c3a102d5e9fbe301d88edbc75c000601be0184f3ed20dfa98313d2e5b509e28ec104d6e1a502d4f8a977e0a16d98db21ca9520a1dd1492f30d8fd306dbd10386df01eab975ff37e91ec5230b953b001a01be019f01010000000b99298709861cdcf3b1fbe3119e9284b0d50ca7e8a7d9cf07eae5a4f39b05dfb0d6e5c702cea1e1d18901c8c7baca9f6986fa8ec12fe0a09def1cd3acf8a909c6b9d2e308bbccdebf0884ada9bd02e999ca9502d6e4b8bf01d8dc92f363000503b401489edbd120eb86df13d9eab909e5ceb504d8b7e902d5f2bd788b956d98db21d69920a1dd149a8f0d8fd306de850387eb01eb8d75ff37fd1ec5230b993c001a01c4019301000806b301138302000b9f298d09861ceca5fdf68511a7b0b1fa830caeb4ece9b907eefedcc38d05e2bae5fe8102cfd4f496af01c9b2f8f3e969bfa0edb72ff9ec83991ce2dab58f09cbc8e78508c091bdc90888d4badb02eadb94c302d89c93c901d9d0a5f562f5f9fb44ec83f520fcd3a912e3a3fd09eaeea304daf9cf02c7ca9178cbc36d98db21e89f20a1dd14a4f90d8fd306e1d30389bd01ec8b75ff389b1ec5230b9f01a1001901f0011382010200001c0302011802181602040f0518180d040202010314000000051706170111070f0602190a0e170101102f000a07c1010ba7299509861d80e9b8c3dd11b3d8eedbeb0cb79af3d3f107f4cba6d8a505e6c8a4f3f902d1c3e29db701cac2a1aba16a8aa9ebff309bfbdfd11cf797869709d2b2acdd08c697e781088eb3a78302ecdda2ab02da918d8101daeb94cd5d000601c1019d82cd21948ee112f0d29509f1ee8b04dea6d713000501c101a1ab6d98db2280a720a1dd14b3b10e000701c1018bd502000601c101c31ec5230ba706001a01c101eb01000504c101e102000bab299909861d8b8b95eac911b9ed8d8cdf0cbbcdf7898d07f7b1cbe2f105e8cf84aef502d2bb99a0fb01cb89f5c6fd6aafeeaba330ad83cded1d81b5aedb09d5e78fc908c99afbdd0891a2dd9702eddea99f02db8bc9dd01dbb8cbf960000601be01b5c1f9219fecbd12f7a9a109f5adff04dffd9b13000501be01cc9f6d98db228cab20a1dd14bacd0e000701be018ce102000601be01d71ec5230bab06001a01be01e001000504bb010bad299b09861d909c84bdff11bcf79ca5990cbde7b8e3db07f8e4dea89705e9d2b48cb302d2f6f4e2dd01cbaddfd4eb6ac2d0caf530b5c7c4fb1d86c4c2fd09d7c1c0ff08cadcc68b0892dab8a102ee9eecd902dbc8e88b01dbdfa7cf5d000601c201c1e1cf21a5dbab12fad4e709f78df904e0e8bd02c7ca9179e1d96d98db2292ad20a1dd14be9b26000702fd018da702000502fd0138e11ec5230bad07001a01c201db0101000001070081000bb329a109861d9fced0b8a111c695c9eec70cc4b3fdf3c507fcfe95f88905ecdcc3a4ed02d4aa87a88301cc999dfeb56afaf7a9eb30cf93aaa51d95f1ffe309dcd0d5a108cfa1a595089781c9bf02efe0b78702dd80c39501dcd3bad167000501bb0145e6c0d121b7a7f51384d7b909fcade704e3aaa302c7ca917aa2876d98db22a4b320a1dd14c9850d8fd306edd7038ef901efaf75ff38ff2097230bb33c001a01bb01cb0101000012ad02000bbf29ad09861dbeb3e8ace511d8d2a581a30885b18597ed05f2f0e1d5e102d790acb2cf01cdf09ad1c96bebc4e7d73182aaf4f91db4ccf9af09e6eefde508d8aae3a9089fcfebfb02f2e3cbe302dfeff9a901debbe0d5018ce0eda746affed521dac1891398dcdd0a86edc304e8adef02c7ca917ba2e36d98db22c8bf20a1dd14ded90d8fd306b9f903929d01e1a175ff39bb2097220bbf0add0a970983038101e701a5694d372321150f0b070503011312ac010201be00310101000100
      (by decide) ⟨687, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block100 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1373,1,true⟩],1663,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 174 0xfc10200050601bb0100050601b9010005060199010005060193010005060191020100000f830700051f01f5020604031813052c011b06062301010e050ef3020300000ef31a00050601e70100050601dd0100050601d50100050601cf0100051e01c902170304140e0a042c2c030406030a01021200062401b50100050601ad0100051e01a90204050402022b080f651c250b090e010110050200000ea7020100000e9b02012100430101000100
      (by decide) ⟨831, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block101 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1373,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block100 (.nil))
      36 196 0x1101000501990111810200050601f90100050601ed0100050601dd0100051c01d702043508120c07022c0f01070701010e0502000010c71700053e01c102010202020101020312063a0e580502010a363207140510bf1a00051901a90202020317160313651503301107010e0510a71400052101a101000521019702012f0d17010902013005080301060101100510950203000010951c000506018d0100050601830201000010810700050601f70100050601e7020100000fc902010900470101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block102 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1373,1,true⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block101 (.nil))
      36 193 0x13b50200050601a90100050601a30100050601054d0113850200051e01ef023a0b010110201913021a180102070808100502000012e51900050601df0100051d01cf02150205182a0c3f030a0707010c0512cd1200052901af010005060197010005060191020100001287020932230e1519050d030301020c0512850203000012831e00050601f90100052301eb02230d13060d0201010402011818020f050102120511e90203000011cf1e00050601b50201000011a502010900450101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_02Block103 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,false⟩],1453,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,false⟩],1375,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_02Block92 (.cons rankEight1155Head1303component_02Block81 (.cons rankEight1155Head1303component_02Block71 (.cons rankEight1155Head1303component_02Block61 (.cons rankEight1155Head1303component_02Block51 (.cons rankEight1155Head1303component_02Block41 (.cons rankEight1155Head1303component_02Block31 (.cons (rankEight1155Head1303component_02Block23 hcut01) (.cons rankEight1155Head1303component_02Block22 (.cons rankEight1155Head1303component_02Block21 (.nil)))))))))))
      32 114 0x11bb0200050601b10100050601ad01000506019f0201000011850207101a180822030a2205010110070101100511831c00051f01ef0201000010eb0201040218270910150b18100701010e0510e90203000010e302130716140a1411040329050209060601020112050236003d0101000100
      (by decide) ⟨687, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem rankEight1155Head1303component_02Block104 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,false⟩],1453,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,false⟩],1369,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons (rankEight1155Head1303component_02Block103 hcut01) (.cons rankEight1155Head1303component_02Block99 (.cons rankEight1155Head1303component_02Block98 (.cons rankEight1155Head1303component_02Block102 (.nil)))))
    12 114 0x14c1021a021817190d0802012d0101010908081014000a490103010201181802080e5e1301181e0a0b020212130016470114c1021d04032904030e0a11061219030104150101120514bd02030000148102170b1109172a061702150201020b0804100502000013e102013900150101000100
    (by decide) ⟨684, rfl⟩ (by decide +kernel)

theorem rankEight1155Head1303component_02_closed (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,false⟩],1453,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,false⟩],1369,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankEight1155Head1303component_02Block104 hcut01)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H4_R1_H1_R2_H2_R1.H1 := by
  change (rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1303,1,false)] 1453 3 (10^21)) → rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1303,1,false)] 1369 3 (10^21)
  intro hcuts
  have hcut01 := box_closedBelow_iff_raw.mpr hcuts
  exact box_closedBelow_iff_raw.mp (rankEight1155Head1303component_02_closed hcut01)
