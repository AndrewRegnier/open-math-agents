import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H4_R1_H1_R2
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
  private theorem rankEight1155Head1303component_03Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1367,1,true⟩],1699,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2036 0xf9b02000da32b8b098614ac9cdd9ea5099fdec1d3cb06e489c9dfb7038aca95f19901ecdfd9f78f7c81af8dd138af95b4df21e98cecb90ba384a49309ff90afaf09c39efaef03aab08fe50396b4fea501ffe9d6a355000501dd01050be401f9978f03000901dd01c4e3f903000501dd018de0e577e2e927f6a3208fd717fa950f000701dd01b68302000b01dd01a301001a01dd019a010200000a0f130a11052f1b1806090402021300060aa3010a20170b25011811011c01020c0d000b08c001ad2b95098614bbc6daf68b09a6daa9aa8506e997c8fcd9038cf3b8b8d701ee9288a2817cdee5ed9f38d9d19ab12282caa9b70babc3b8bd0a86d485e109cab5c2a103acf1accb0398e7968b0281aab4ad50000a01b00195828103000901b001a7c9b703000501b0018ecbcb78bd872894ad208fd7188c9b0f000701b001b8cd02000901b001210dad03001901b0010f8d02000505b301ff02000db92ba1098609af88bfabb106efa8aeb9b5038fd8958ebb01efe88cd5bd7dcef4ace3398ccc94ad22a1948c9b0bb5dc84890a8fd8ba9d09d383e4dd03aff2e8df039bd6cc9f028391d8b94e000a01ad01b6b5bd03000901ad01acac9b03000601ad01cbdf79a9ab28b8b9208fd718a1ef0e000701ad01bbd902000b01ad01b901001a01ad01fe0100050ddf010dbb2ba3098609b0baedd6a306f0ab94d8ef039093cf9ce101f08be2de877de1cc8cd939958ba8d722a6a0b2810bb7b5bbab0a919998a709d4bbbfe703b0b3888d039c93eacd0283b89ebb4b000a01ad01bbfe8703000901ad01ad928103000501ad018fe18d79bbb128bebb208fd718a5bd0f000701ad01bc9b02000b01ad01bb01001a01ad01fb01000601ad01c52bad098609b7b6d5acdd06f5b993f6910392bcf1e49f01f1be9188f97ebf82eca739bfc78ea922bfddeeff0bbff4cfd50a98dceed909dbd2879903b2f4a4f3039ec682b30284f8fcc5018c928fb541b38fdd25d7e8f957000801ac0105b18eff04000501ac0190cbf37a95cf28dcc5208fd718b7c30f000701a901be01000a0ca001200dc503001a01a901ef01000605fa01cd2bb5098609bd808ed8a506f9c4acf3f90394aada9db701f2cce9aba17f89e1ebff39e1c3dfd122d48f86970bc6daacdd0a9edfe78109e1b0f3c103b4f5a2ab03a0bafbeb01f9f0978d7794aca34e000501ac01d995cb03001201ac01a1ab5bedc528f4cd18c5fb0b000701ac01c0ed02000b01ac01cd01001a01ac01e5010100000edf02000dd32bbb098609c19799d8fb06fcccdfd2a70395dd88c8a901f3b7ebc4ff7fc1e98be139fb819ccf22e3b3f7c90bcbe6d2c30aa3a2819f09e5d884df03b6b680b503a1f2d6f501fadeb49377c8f4bd58000501d101e8f59503001101d10191e1b55bedc52986d318d0e50c000701d101c2b302000901d1011f0dd303001a01d101de010200000f0142110a010101181304041001010410000000121b090927061201020231040c01010729000c01d301d92bc1098606ffd592b0d503978fb6f39b01f4a2eddedd7ff9f0abc33a94bed9cd22f2d8e8fb0bd0f2f8a90aa7e49bbd09e9ff95fd03b7f6debf03a3aab1ff01fbccd19977fdbcd741b38fdd23f8d4df50001201d401a1bf5bedc52998d918dbcf0b000701d401c3f902000b01d401d901001a01d401d7010100002106301105010112060f02070501060702041200000011251806121003051818050707040101102c000a07d1010ddf2bc709860782ddc58f830398c1e59e8d01f58deff8bb0180b1f7cba53aadfc96cb2381fddaad0bd5ff9e8f0aaca6b5db09eea6a79b03b9b7bcc903a4e28d8901fcbaee9f78b284f14a000501a40188b4a903001101a40192e1c95bedc529aadf18e6b90c000701a401c5bf02000b01a401df01001a01a401d101000506a6010df12bd90986078bf6ddaa8d039cd8f09ee301f7cef6c5d50181da8daacb3afab4cdc523afecaec30be5a48fc10ab9ed84b509fb9bdaf503bdf9d6e703a9899ea701ff85c5b179cfddbf4a000501a501b7d38703001201a501a1e75bedc529e0f11986f70b000701a501ca9102000901a5011e0df103001a01a501bd01010000010700810eb702000df72bdf0986039e8b9ec9d501f8b9f8dfb301829294caad3b93f28ac323bf919ff50beab0b5a70abeaf9ed309ffc2ec9303bfbab4f103aac0f9b101fff3e2b77a84a5d941b38fdd24c7b2d159001101a10194e1f15bedc529f2f71991e10c000701a101cbd702000b01a101f701001a01a101b601000501a101b302000dfb2be30986039f8292e6a101f981a4f0c70182b7c48a993ba4f0b39723c9a9ebc10bede3a3eb0ac1b0dae70a82b2a2a703c0baf3cd03abbbb68d3e000601a101a7ab9503001a01a1018ccd5bedc529fefb1998fd0b000701a101ccdb02000b01a101fb01001a01a101b2010200000eb102000dfd2be50986039fbdccf4c701f9a4faf9910182ca9bea8f3badafc7c123ceb691a70befbcdb8d0ac2f1b8f10a83e9fdb103c0fb92fb03abf8d4bb4400050198017ab8edf304001901980195a1fb5bedc52a84fd199ccb0d8fd306b6ab03cd9d15000a019b010dfd02001a019b01b001020000000e892bf1098601fafaffaccd0183baaaa9d33be0aac1bd23ecfff48b0bf9d5a6d90acbf5edad0a8cb89fed03c3fccf8f03aee88acf01c499af977ba1fea741b38fdd1ddd879311eb84a509abeffb049fca9502c692f30196a28f6cdbd12aa989208fd713a3810bc5b106b6ab02f5e501e0a375bd35b320851d0e890ad70a970983038101e701a5694d372321150f0b07050301130ea30101019e00330101000100
      (by decide) ⟨849, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1367,1,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block0 (.nil))
      29 2332 0x10ad02000cc12aa909861ffa8296c391139681a78ed708dbbae39df906b280b7da9d02f3e8f6b4d301df8be0d2e574ede3b1bb358efed0d51fefb2b0b30acfe6909109b5acadc508fcf58c850391e48f9702fefcaed701f188efc16dc9ecef5f000501d101c3a4a503000901d1019bf2f303000501d10185ca9770eec325cfc1208fd716c9a70f000813b201e301000601d101c52085220cc106001a01d101ac01000508ff010e01361214041805130c0b01010d000904c401a302000cc72aaf09862089ac949af7139f9abfa9e108dfd1ee9ecf06b588eab8cb02f59ba4dfc501dff6e2ecc375a5ead19d35a8bc8dd31ffed7a1e50ad4f2b5f709b9eec7e309819c9da30393a4eda10380b489e101f1fcc1c76dfeb5895e000501b801d4e78303000901b8019eb3a503000601b8018aa171a4d525e1c7208fd716d4910e000801b801b501000601b801e32085220cc706001a01b801a201000604c501c92ab10986208eba93b89913a2a2f2888f08e1849cc9c106b68bd0d88502f5d6deedeb01e09ab8f58d75b8c2b19335b0fba1fd2083e3c7cb0ad6cbed9909bbafa5ed0982d3f8ad0393e58ccf0380f1a88f01f2a387c96e8ff7e75a000501bb01dad2cd03000901bb019f9e8b03000601bb019fcf71b6db25e7c9208fd716d7df0e000701bb01b7fb02000501bb013eed2085220cc907001a01bb019f01000504c0019902000ccd2ab509862098d691f2dd13a8b3d7c4eb08e3e8f99fa506b8919d96f902f6cdd38ab701e0e1e586a175ddf1f0ff35c1f9cad1208dfc93970ad9fedbdd09beb0e2810985c3aec10394e5cbab0381ebe4eb01f2f093cd6eb2fda35e000501d201e6a9e103000901d201a0f3d703000501d20186caab71dae725f3cd208fd716defb0f000701d201b98702000601d201812085220ccd06001a01d20198010200001c03341913030101210d011204041300080da201108f02000cd32abb098620a8808fcac313b1ccefdff508e880849ffb06bb99cff5a702f88081b5a901e1cce79fff7695f990e135dbb787cf209da184c90adf8b81c309c2f2fc9f0989eabfdf0396a6a9b50383a3bff501f3e3e5d35b000a01b301f7ecbf03000901b301a3b48903000601b3018ab57290f92685d3208fd716e9e50e000701b301bad902000601b3019f2085220cd306001a01b3018e0100050d9c010cd52abd098613b4d5a2bea308e9b2b2caed06bc9cb694e102f8bbbbc3cf01e1f0bda8c976a8d0f0d735e3f69bf920a2adaaaf0ae0e4b8e509c4b3daa9098ba29ae90396e6c8e30383e0dea301f48aabd551000a0a9d01fdd88903000901b601a49eef03000601b6019fe372a2ff268bd5208fd716edb30e000701b601bb9f02000601b601a92085210cd506001a01b6018b01010000108302000cdb2ac3098613bdeebad9ad08edc9bdcbc306bfa4e8f38f02f9ede9eec101e2dbbfc2a776e0d890b935fdb3d8f720b1d29be10ae5f0decb09c8f5f4c7098fc9ac870398a7a6ed038598b9ad01f4fdfddb5a000a01b6018f9ae703000901b601a6dfa103000501b60187dfed72d991269ddb208fd716f89d0f000701b601bcf102000601b601c72085210cdb06001901b601108202000501b601f302000ce52acd098613cd98b8b19308f4c5a5a1fd06c4b2e890b102fc978cb5ff01e48deded9977be8ef08736a7efbec920cb8fd8df0aeeaff2f509d0b9caf90996dff3b9039ae8c3d30387cad19301f6bedbe554000a01b601acb4d903000901b601aaf59f03000501b60188cad373b3af26bbe5208fd7178aa30f000701b601bfcf02000501b6013ff92085210ce507001a01b601f2010200000fd502000cf92ae1098613ebecb3e0df0982bcf4cef106cecee6caf50380e9d1c4fb01e6f2cac2fd78f8fcafa336fce789ed20fe8ad2db0affae9bc909dfc0f7dd09a58d829d039feafd9f038caf80df01f9c097f95a000a01b701e6e8bd03000901b701b3a19b03000601b701a09f74e7eb26f7f9208fd717aeaf0e000701b701c58b02000601b701dd2085210cf906001a01b701d40102000001070081000cff2ae7098613f585cbfbe90986d3ffcfc706d1d799a9a303829bffefed01e7ddccdcdb79b183cf853796a4c6eb218dafc48d0b84bac1af09e48391fb09a9b493bb03a1abdba9038de6dbe901fab3e9ff5b000901b30125f8ab9b04000901b301b5e1cd03000501b3018ae0a9759dfd2789ff208fd717b9990f000701b301c6dd02000501b30140fb2085210cff07001a01b301cb01010000000d832aeb098613fb96b1b8c50989b8dca5ab06d3dce5e897038392f48cb901e8a4f8edef79d6b38ef137a7a2efbf2197c88fd90b87edaff309e784ce8f09aca3c9cf03a2ac9a85038ee198c501fb80f68357000a01db018482af03000901db01b7b79903000601db018b8575c289279683208fd717c0b50e000701db01c7e902000601db018f2085210d8306001a01db01c501010000190301300122050401012d011d010e000000020215030b030f6d19053b0e0c24000a04bc010d852aed098613fe9ee496f3098aeb8ad09d06d4dfcc87d10383ceae9adf01e8c8cef6b979e98aeee737afe283e9219cd4b5bf0b89c6e79509e8c5ac9909addba4d903a2ecb9b3038f9eb6f301fba7bc8551000901b6012689edf904000901b601b8a1ff03000501b6018ba0b375d48f279c85208fd717c4830f000701b601c8af02000501b60141992085210d8507001a01b601c3010100000fa302000d9d2b85098614a383c5839b099bc7b6d2f506e181978189038997e7c6a701ebf4d7ddb17bc9a7edef3895d7f7e121d9e7fb870b9df7fead09face959109bef7e9d103a8efb1db0394fda39b01fef6849d5a000a01cc01e8bdb103000901cc01c2a3c703000601cc01a0db77acd727e49d208fd717efab0e000701cc01b4bd02000b01cc019d01001a01cc01a2010200001f181d0a040301190c050d0904060e14000701bb010f9d02000da12b89098614a994aabff7099eac93a8d906e386e3bffd038a8edbe2f301ecbc83eec57beed7addb38a6d6a0b521e480c6d30ba1aaecf109fdcfd1a509c1e79fe503a9eff0b70395f7dff701ffc390a1018c928fb541b38fdd24f3cec511eb84a509abeffb05c3f99302c692f3018dcbb777d0e327f0a1208fd717f6c70d8fd306b6ab03b5c101e0a375bd35b32085210da10ad70a970983038101e701a5694d372321150f0b07050301130f9c010201b400330101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1367,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block1 (.nil))
      27 1971 0x1504010324080401181601010c0c17010f0402041415000709820111c302000bf329db09861eb2e0b4cde3129eb9ecaed508a58ed4959b068a93a48fc702e1da9c878901d49cc4849f6f958594c132c3dfb7ef1ea8d2eea90a8dc6a4e308facfd8bf08c4f8abff02fe9ac89502eca88ed501e5a9c4f3689ec29d5f000501b701dfc0df03000901b701fbade903000501b70189956cdbd123e4f3208fd715bcc50e000701b701a0b902000601b701bf2085220bf306001a01b701c201000505e8010bfb29e309861ec798b1c2eb12aadbb7a88d08aad88dc0e3068e9ebd8daf02e3c884c0a101d5ab9ca6c76fdfe4949932e5dc89971ebd8485c10a94ac81eb0980d2d0e708cad798a703809bc5cd02ee9d888d01e6c3dcfb68e4cd9541b38fdd22f6ef8763000801ba0104fed98102c692f37fdecd6cdbd123fcfb208fd715cafd17000701bb01a2d102000501bb013be72085220bfb07001a01bb01b101010000119902000c8729ef09861ee5ecacf2b712bd8de7dea108b386a3c28f0694afa2ca8b02e6ace1968501d781a0da8370cff2d3dd3398d783931edbcde8a50a9ec4cdb70989d785a308d3a5bae303839d81e102f18cbea101e8ab818769cdddc964000501bb0199f4c303000901bb0183d9e503000501bb0180dee16ce39524a187208fd715e0d10f000701bb01a5f502000601bb01a32085220c8706001a01bb019801000501bb018d02000c8d29f509861ef596aaca9d12c6a6fff9ab08b79daec2e50697b7d5a8b902e7df8fc0f701d7eca2f3e17187f9f3bf33b294c0911eeaf2d9d70aa3d0f39d098e999fc108d7cccc810384dddfeb02f2c499ab01e99ed38d6a82a5e35e000501bb01abb7a103000901bb01869a9703000601bb019eeb6d99a724b38d208fd715ebbb0e000701bb01a7c702000601bb01c12085220c8d06001a01bb018c0100050690018502000c9129f909861effb2a984e112ccb7e5b68708ba828b98c90699bda1e7ad02e8d683ddc301d8b3cf84f571ada9b3ab33c392e8e51ef58ba5a30aa783e1e109919adbd508dabc82950385de9ec702f3bed68701e9ebdf916aa5ab9f5e000501b801b78eb503000901b80187efe303000501b80181c9c76dbdb324bf91208fd715f2d70f000701b801a8d302000601b801d52085220c9106001901b801118401020000000c9729ff09861f8edca6dcc712d5d0fdd19108be9996999f069cc5d4c5db02ea88b288b501d99ed19ed371e5b0d38d33dcd0a5e31f84b096d50aac9087c70995dcf5f308dee393b303879efcd102f4f6b19101eadfb1976ad9f3b962000501e201c8d19303000901e2018ab09503000601e20189d16df3c524d197208fd715fdc10e000701e201aaa502000501e2013cf32085220c9707001a01e201f90101000018300f03150202030c2104010d0c0e000000030206450f07101f0303110101030e26000b039f019f2a8709861fa394a3d1cf12e1f2c8cac908c3e2cfc4e706a0d0edc3c302ebf69ac1cd01daada9c0fb72b08fd2e533feccf78b1f98e1aded0ab2f5e4cf099bdfee9b08e4c1ffdb03899ffa8902f6ebaac901ebf9c99f6b9ffeb15a000501bb01dfffbb03000901bb018ddbad03000501bb0182df896ebbdd24e99f208fd7168bf90f000701bb01acbd02000601bb019b2085220c9f06001a01bb01e9010005039f01e302000ca32a8b09861fadb0a28c9312e883ae87a508c6c7ac9acb06a2d6ba82b702eced8ede9901daf4d5d28f72d5bf92d1348fcb9fdf1fa2f9f9b90ab6a8d393099ee1aaaf08e7b1b5ef038aa0b8e502f7e5e7a501ecc6d5a36bc383ed41b38fdd23ebd6cf66000901e4018fb0f903000601e40189e56edfe924f5a3208fd71693950e000701e401adc902000601e401af2085220ca306001a01e401e2010200001104034215042b02070103080d010e000000010103181818100303220d01021401041028000b039d01ab2a9309861fc1e89f819b12f4a4f980dd08cc90e5c69306a6e1d3809f02eedaf797b101dc83adf4b773a09e92a934b1c7f1871fb7ab90d10abd8eb09b09a4e4a2d708ed90a297038ca1b69d02f9dae0dd01ede0edab6c898ee55a000501bb018384f703000901bb0192dc9103000501bb0183df9d6fa881258dab208fd716a1cd0f000701bb01afe102000601bb01d72085220cab06001a01bb01d30101000010cd02000caf2a9709861fcc849dbbdf12fab5debdb908cef5c29bf706a8e79fbf9302efd1ebb3fd01dccada85cb73c5cdd29534c2c699db1fc1c3dc9d0ac0c19edf09a7e5deeb08efffd8ab038da1f4f902fad59db901eeadf9af6cac94a164000501e2018edc8b03000901e20194b1dd03000501e2018489f96fcc8d2599af208fd716a8e90f000701e201b0ed02000501e2013deb2085220caf07001a01e201cc0102000016020a26181602180f0702070f010101100000000902021b3f2110070d0b01010c26000a01bf010cbd2aa509861fefe69888cd138ff0c1d1fb08d8d686c89506affaeb9ba902f2f282988701dec4b4c1d174c8b3f1cf34fe80a8811fe599e4e70accb3a1cd09b2aaf1b108fa85d5f10390e3d0bb02fe81f1fb01f0bbe3bd6da6e7b341b38fdd24b7cd9111eb84a509abeffb059a9da702c692f301859fbb70cab725c3bd208fd716c28b0d8fd306b6ab03b4d701e0a375bd3eb12085220cbd0ad70a970983038101e701a5694d372321150f0b070503011310b3010101b5002d0101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1367,1,true⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block2 (.nil))
      26 2168 0x12ff02000ba7298f09861cf0ccd1f5d711a9fae4ad810cb0a0eca09307f094f3b7af05e3a8f6e4ab02d086fbe7e501c9d0fdbea369cefed7bd3080ffb3b31ce6ffd28509ccfff0d708c1b3e1c3088eb3a78302eb91a0c102da918d8101d9f0e0a761000601be01d0a08d2181c8e313e7abd509f1ee8b04dbd3c502c692f378ddc16cdbd12280a7208fd714b3b10d8fd306e6bb038bd501edb375bd38c32085230ba73b001a01be01fe01000607d701ab299309861cfae8d0b09b11b08bc9e9dd0cb4d1b4dde707f2f9d08d9305e5aec3a39f02d0fdf084b101ca98a9cfb769f4ae97a93091fddc871cf1989dd109d0b2df9b08c4b59dd70891a2dd9702ec91df9d02db8bc9dd01dabdecab5c000601be01e9f9b9218d9ff713eeace109f5adff04dda99113000501be01889d6cdbd1228cab208fd714bacd0d8fd306e8ef038ce101ee8775bd38d72085230bab23001a01be01f3010006039201ad299509861cfff6cfcdbd11b393fcc88b0cb6e9d8fcd107f4abfeb88505e6b1a9c2d902d1b9aa92d701cabbffd8816a8785f79f309abcf0b11cf6a4c3b709d28c96bd08c5f5fbe10892dab8a102ecd1fecb02dbc8e88b01dae4b2ad5c000501d40148f6e68f21938bc113f1eda709f78df904de93f714000501d4019dcb6cdbd12292ad208fd714be9b0d8fd306ea89038da701eeb175bd38e12085230bad23001a01d401ed01010000150115191705131b02090a060c12000b099c01b3299b09861d8fa0cda5a311bcad94e3950cbdb2c5d98f07f8c389b8db05e9b9dca18702d2ebd8bdc901cba781f1df6abf8d978130b3faadaf1d85c9b4e909d798bca308cab895ff089781c9bf02ee92dcd502dd80c39501dbd884b35c000501b80145e6c0d121a4ce9f1384d7b909fcade704e0d4a902c692f379ddd56cdbd122a4b3208fd714c98527000701b8018ef902000501b80138ff2085230bb307001a01b801dd01000604bf01bf29a709861dadf4c8d4ef11cedfc599a90880f19fba8705efcac1dde302d5d0b593ad01ccfd86a59b6baf9bd6c530e6f5a7ab1da49397cd09e1b187ef08d3bccabb089fcfebfb02f19498e902dfeff9a901ddbfa8bf56000601cf01affed521c7d3db1398dcdd0b000501cf01e5d58d02c692f37adde96cdbd122c8bf208fd714ded916000701cf01929d02000601cf01bb2085220bbf06001a01cf01bd0101000006040102142d7702202c03020c12000706900112a502000bc929b109861dc7bac4e79911de89c2f18f0887ed8790c105f4d8c0fb8502d7f9d7daeb01ceafb4d08d6c8cd2b6933191b18cfd1dbdd0d4cb09e9f09c9908db80a0ed08a6e6b3ad02f3d5b5cf02e2a2918f01df8086c95b000601b801ed9d8321e4edcd13a9b6bb0b000501b801e9eb8b03000501b801c8cf6cdbd122e6c9208fd714f0df0e000701b80194fb02000601b801ed2085220bc906001a01b801a401020000000bcb29b309861dccc8c484bb11e191f5cfbd08899fb5bbb305f5dba79abf02d8b591e99101ced38ad8d76c9faa96893199f0a1a71dc2dcfab109ebc9d3bb08dcc0fef708a89e8eb702f495d4fd02e2dfafbd01dfa6cccb5d000501b80146f9bcd921ead99713ace2810c000501b801ead5f102c692f37bddfd6cdbd122eccb208fd714f4ad16000701b80195c102000501b80139f72085220bcb07001a01b8019f0100050889010bcf29b709861dd6e4c2beff11e7a2db8c99088c8492919705f7e0f3d9b302d9ac8685dd01cf9ab6e9eb6cc4d9d5f531aaeec9fb1dccf5c5fd09eefcc1ff08dfc2bb8b08ab8dc4cb02f59693d902e3d9ec9901dff3d8cf57000601bb0191fc8521f6b0ab13b3b98d0b000501bb01ecabbd03000501bb0188d96cdbd122f8cf208fd714fbc90e000701bb0196cd02000601bb018b2085220bcf06001a01bb019501010000129102000bd129b909861ddbf2c1dca111eaab8deac7088db6c0bc8905f8e3d9f8ed02d9e7c0948301cfbe8cf2b56cd7b1b5eb31b3addea51dd281ebe309f0d5f9a108e183999508acc59fd502f5d6b38702e4978ac701e09a9ed1018c928fb5479e9bdb21fc9bf513b6e4d371000501e301ed96a303000501e3019e876cdbd122fed1208fd714ff970e000701e301979302000601e301952085220bd106001a01e3019001020000130518151b18062c07030a0101010e0000000c122f011305120104012c180102010127000c03b301d529bd09861de68ec096e511f0bbf3a7a308909b9d91ed05fae9a6b7e102dadeb4b0cf01d085b983c96cfce0f5d731c4ac86f91ddc9ab7af09f488e7e508e484d5a908afb4d5e902f6d6f1e302e591c7a301e0e7aad56697d99b5a000501d20187f38903000901d201eeebef02c692f37cc8e36cdbd1238ad5208fd71586b316000701d201989f02000601d201a92085220bd506001901d2011287010100000d0401011008161a740412060e0a021716000801e20111f902000bdb29c309861df5b8bdeecb11f9d58bc2ad0894b2a892c305fdf1d9968f02dc90e2dbc101d0f0bb9da76db4e895b931dde9c3f71debbfa8e109f9958dcb08e8c6efc708b3dbe78702f897cfed02e6c9a2ad01e1dafcdb66cca1b55f000501e10199b5e703000901e101f1aca102c692f37d88ed6cdbd1239cdb208fd715919d16000701e10199f102000501e1013ac72085220bdb07001a01e101f80102000014011b171f032502170410060c00000013050e0a1701186b0c0118150d0706021026000a01be010be729cf09861e948cb99e97128c87bbf8c1089ce0be93ef068482bed2eb02def5bfb1a501d2c6bfd0e36ea4f6d4fd3290e4bdf31e8a898bc50a83add99708f1cba48308bcaa89c302fb998c8102e9b8d8c101e3c2a0e767b5b1e941b38fdd22bcbba311eb84a509abeffb04f6ad8502c692f37e89816cdbd123c0e7208fd715a6f10d8fd306b6ab039d9501e0a375bd3b832085220be70ad70a970983038101e701a5694d372321150f0b070503011311dd010101b4002b0101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1367,2,true⟩],1663,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 232 0xfcd0200050601c90100052001c5020f0b0130011c0508060116021b0e02010104121500053d01a501000521019f021b012708050f0514010101330a0b010110050f9d020300000f9d020100000f8f021f02020127050410040417013d0c0e050200000f813800050601fd0100050601f10100050601e70100050601e10100053601d9022108060118061218100401010101180b09040d0c141700051401d3023206120907012a010b0415010c050200000ebf1500051f01b90205080403270815621505040f191d0e050eb7020300000eb51a00050601b3020100000ea502010900430101000100
      (by decide) ⟨831, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1367,2,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block4 (.nil))
      36 209 0x119b02000506018f0201000011870700050601fb0100052001ed021a03071811110c021201020230010d010a1300074001e50100052001d70211010616021724060501310c0104020202021400062001cf0100052001b702010319021811070f02071612080c01050601120502000010af1b00051f01a5021716140810061104020311071a170e0510a31400052501a101000506019b0100051f01910202014813010418180306080403010e05108f02030000108d0201000010852000050601f5020100000fd702010900470101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1367,2,true⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block5 (.nil))
      36 259 0x13c90204020402270a12055d33012a06010e0513c71500052501bd0100050601b70100051f01ab021a040618041301160d0c18270a010e0513a90203000013190005560113810200050601f70100050601f10100051f01e102160705100a1f11181701181601020e0512df1400051f01c10100051f01a70210040512071533171602031302020e0512a50203000012a31a0005060199010005060193020100001289024922050506191510040203031400062d01fb021a0f090b0d2c04181804010d06010e0511f91400052b01e1022a0f01170f3a0607080b0005140102000011c5023e25072a18030507060201010c0511c30203000011b502011e00450101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1367,1,true⟩],1663,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 251 0xfcf02301504581a061c1f0a040a050fcd1100053d01c90100051e01c50230040f040c1e0202010119170a0a0204101300053f01a50100051f019f021d032d1b060b0202191d0b0703010e050f9d020300000f9d020100000f8f020f1734130201010118041103090a0101020212050200000f813a00050601fd0100050601f10100050601e90100050601e10100053801db021f02100b080201010132070e01010e1100051c01d3021a0414131d130202012b01030a0201040104020214050200000ebf1d00052101b9020406121b2f021b13150102020101010110050eb7020300000eb51c00050601b3020100000ea502010900430101000100
      (by decide) ⟨831, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1303component_03Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1367,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block7 (.nil))
      36 206 0x119b02000506010501ac0111870200050601fb0100052001ed021a04011918250502043207040301020203011400063e01e50100051e01d70207190606112e01010d0c210706010101101300052001cf0100052001b7020c060501050f051c141715041701090a0204120502000010af1b00051d01a5021b01151b38141305031401010c0510a31200052501a101000506019b0100051f0191021e062c2803022e050508040601010e05108f02030000108f0201000010852000050601f5020100000fd702010900470101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1367,1,true⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block8 (.nil))
      36 277 0x13c9022207041b0f0925080310081701110404100513c71700052901bd0100050601b70100052301ab021906011204021107171918180b0502030301120513a902030000131d0005560113830200050601f70100050601f10100052301e1020e0702040118171917011101051617020102120512df1800051b01c10100051b01a70201182b0a2c18031401010a0512a50203000012a316000506019901000506019302010000128b020b0703300317311107090401030402021800063101fb020b07053e040202150618090708010e0511f91400053301e1021506011815021812050107061d100d03100502000011c502181a190b050302020130090702030202100511c30203000011b502013600450101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1367,1,false⟩],1369,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block3 (.cons rankEight1155Head1303component_03Block6 (.nil)))
      21 1747 0x14f50200050601d7020100001497021a04040119121e0e0702010e220c010107020101140502000013f5022400130ed00114f102000add28c509861bb3c6eebaed10b8c48f89db0bdf9eafabc107bccdc184b505bdc1afd8c903f58a8fe3eb02beef95d6e702acd2efef8d01bfa98d80f1649bcffaaf2dc6dec3a11baab8dbc7098e92f3ed0889d8c8d107d9a5fd9102d8c8989b02c8b7a9db01cedec1dd018ce0eda744f4eb9f1fa9bcb112e5d7b709ec8fa905fcacfd02d7d5d172c79b6d98db60e59720a1dd208fd713adeb08e6a506b9f902f7b701e1a16ffd35d11ec5260add01b1001a01d001f00102000014d302000ae528cd09861bc7feebaff510c4e5da83930be7ffc0a6e907c296faaffd05c1ccc8d6b103f7ffeae2a302c0dcfe8fff02aeb38cee9501c0b7e5a39964e6aefa872de8db94c91bbee9f2df0994f8d0f5088fdbc0f907df84e9b902dac995d302caaca39301cff8d9e5018dc9eabf45a89df71fc0ead912f3d9cf09f3bb910680e78502d9d5f9739cd36dea9361adaf20b9e5208fd713bca308eced06bee102f9cf01e2c96ffd35f91ec5260ae501b6001a01f101d201020000200201151c210a051616030e060413000603b6010112040415031818121e0f0a0c0d000a03a6010af728df09861bf5fce4b7a710e0b1a2d4b10bfbda86bca307cedc9bb1ff05cae5e0f1bb03fec8d7bee102c4f48990d501c2f8ebf0b3668ec4d9ad2eb593cbc31becd8c6f509a49dc2a7089da28fd307ebfa9d9302df8baff102ced3b4b101d2d3cff7018fb68495469beffd1ff5b2f313939ec50a83fddb068ae9d702de96d374dcf16fa1b162cfe520eff7208fd713dce108fbcf06b6ab02fec5019b000501c50136d31ec5250af707001901c50114930101000001070081000b8128e909861c8fc2e0c9d110efdba0ac970c86d3bbd6b507d5d88388b905cff3e08edd02c79dabd89301c4ab9a9ba566ebfbb8fb2edfcfb1951c869683f309acdcd6d108a4e5e68507f390e4c502e1ccccd702d185cc9701d494ae810190b9a0d346dc8fab2092cce513a4e1a30a8d94bd0690b2a102e0d78575c7d770879763aa83218e81208fd713eee70983e906b6ab0381a301e0a36ffd37851ec5240b8101ac001a01d801f1010100000301011e121656150b03011818170114000d04d4018f28f709861cb3a4db96bf11859683c0d90c95fdb9ae9b07dfb8c7b4d705d787abeaf302cabdc2bc9d01c6a4f4d7ab67eee1d8b52f9b89bfbb1ca9ec8cbd09b8ced9bf08afaaf8cb07fd96e28b02e58ea89902d4b2a0d901d6a2988f5c000601be01b6888520bbbdeb13bda58d09dceed304d1d1fd02d3c18b76dd996cdbd121b88f208fd71488890d8fd306d88303858d01e9bb75bd37cb1ec5230b8f3b001a01be01c501000601be019328fb09861cbdc0d9d183118ba6e8fdb50c9aae81ebef07e29da48abb05d98cf8a9e702cbb4b6d8e901c6eca0e8bf68949198a12fac87e88f1cb484d88909bc81c88308b2acb4df088086989f02e68ee6f502d5acddb501d6efa4935c000601be01cfe1b120c794ff13c4a69909e0aec704d3a7c913000501be0187f56cdbd121c493208fd7148fa50d8fd306dab703869901ea8f75bd37df1ec5230b9323001a01be01b90100060396019528fd09861cc2ced8eea5118eaf9bdbe30c9cc6a68ad907e3cfd2b5ad05da8fdec9a102cbeff0e78f01c78ff6f18968a6e8f8972fb4c6fcb91cb990fdef09bddaffa508b3ed92e90881bdf3a902e6cf86a302d5e9fbe301d795ea955c000601d801dcce8720cd80c913c7e6df09e28ec104d492af13000501d8019da36cdbd121ca95208fd71492f30d8fd306dbd10386df01eab975bd37e91ec5230b9523001a01d801b3010100002004171801062009170215030e0802011016000a0383010b99298109861cccead7a8e91194c08198bf0ca0f6eec8ad07e6b4af8b9105dc95ab889502cce6e583db01c7d7a3829d68cc98b8832fc5c5a58d1cc3a9c9bb09c18dede908b6eecefd0884ada9bd02e7cfc4ff02d6e4b8bf01d7e2f6995d000501be0147f6a7b320d8d7dd13cee7eb09e5ceb504d5e7fb02c692f377c7ff6cdbd121d699208fd7149a8f0d8fd306de850387eb01eb8d75bd37fd1ec5230b993c001a01be01a701000501be010b9f298709861cdc94d580cf119dd999b3c90ca7bfdba4eb07eacbba8be705df9ddde6c302ce9993aecd01c8c2a59bfb69849fd7e52fdf82e28b1cd2cebaed09c69a93cf08bbb0e99b0888d4badb02e990a38902d89c93c901d8d6c89f018c928fb5489cedb520ea9abb13d9a9bd09eaeea304d8a8ad02c692f37888896cdbd121e89f208fd714a4f90d8fd306e1d30389bd01ec8b75bd389b1ec5230b9f0ad70a970983038101e701a5694d372321150f0b07050301131395010101bb00250101000100
      (by decide) ⟨684, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1361,1,true⟩],1671,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2330 0xfaf02000d9d2aff09861497d1ceeaed0996b0de828306dd9b9aa3cf0387baf4d68101eaf092e6e77b83f1bbf937f690d5b721c6f0b3a10b97d0918b09f582898709bef7e9d103a780d8ad0394fda39b01fde6e89b55000a01b301e8bdb103000901b301bf96e103000601b301d1ad77acd727e49d1ffdd117efab0e000701b301b4bd02000b01b3019d01001a01b301ae01000602e901a12b830986149ddefbb3b1099993f2a2ff06df9fd3e6bb0388b1a68bd501ebb796edb37ba98bfcad388785b8c321d183a1f50b9b818ba709f881ecd309c1e79fe503a880cef10395f7dff701feb3c8f750000a01b601f3cec503000901b601c0ebb503000501b6018cfbf177d0e327f0a11ffdd117f6c70f000701b601b5c102000b01b601a101001a01b601a9010100000fa702000da32b85098614a0e5d1d7d3099ac5bcb3bd06e0a1f0c7f10388ecbee6bf01ebdad8f0d97bbbd99cc7388fbfea8921d68cd99f0b9cd9c8b509f9c1deb909c39efaef03a8c0ca930396b4fea501fed9f9a55a000501b301050ae801f9978f03000901b301c1d5df03000601b301919377e2e927f6a31ffdd117fa950e000701b301b68302000b01b301a301001a01b301a601000602e701ad2b8f098614b087818cfd09a1bdaf85f306e5ad80aeff038b94baacd101ed8ca381977c98dbbdc938b9e3e1e721efbbedf10ba593f9fb0a818197b709cab5c2a103ab80b2bd0398e7968b028099eb8b50000a01b40195828103000901b401c5e9b103000501b4018dfbbd78bd872894ad1ffdd1188c9b0f000701b401b8cd02000901b401210dad03001a01b4019901010000010700810f8b02000db92b9b098609a9e6ebe8e706ebbaacf7c3038df7cecdcd01eee1af94fb7d88aafee538ecc28b8b228df4b9ed0bafa6e8cf0a8a80c29b09d383e4dd03ae809689039bd6cc9f0282808d9f58000a01ad01b6b5bd03000901ad01acac9b03000501ad018efb8979a9ab28b8b91ffdd118a1ef0f000701ad01bbd902000b01ad01b901001a01ad018a01000605af01bb2b9d098609ab98b5f9a506ecbcc9d8f9038eb2e7a8b701ef84f198a17d9af89eff38f4fcbcd12292fdf1970bb0ffa5dd0a8bc0b48109d4bbbfe703aec091ab039c93eacd0282a6bdcd4a000a01ad01bbfe8703000901ad01ad928103000601ad0190ab79bbb128bebb1ffdd118a5bd0e000701ad01bc9b02000b01ad01bb01001901ad010f8702000601ad01c52ba7098609b290a8cbdb06f1c7d9c0870390dae2eec901f0b6bba8df7df7fac081399fa0b4af22acad85e90bb9b9d7a30a92ffecff09dbd2879903b0fff9d5039ec682b30283e6afb3018bc3b1c3418eb0db25d7e8f957000801ac0105b18eff04000501ac018ffad57a95cf28dcc51ffdd118b7c30f000701a901bee502000901a901200dc503001a01a901fb01000607ef01cd2baf098609b7d6d18dd306f5d0ccc5df0392c7c5d9f101f1c4c3b5f77ec2afc0e939c189fac722c0d2e3910bc09bcbdb0a98ffb49709e1b0f3c103b2ffe6dd03a0bafbeb01f9f0978d76d1b3a54e000501ac01d995cb03001101ac0190cfdd5bedc528f4cd18c5fb0c000701ac01c0ed02000b01ac01cd01001a01ac01f101000502d501eb02000dd32bb5098609bbebafbf8d06f8d7a2ea810393f98feaaf01f2af89bfe97efa97a1b739dab98f9922cfef898f0bc5a583850a9dbf89c909e5d884df03b4bfd8c303a1f2d6f501fadeb4937785ddfb52000501a901e8f59503001201a9018fc35bedc52986d318d0e50b000701a901c2b302000b01a901d301001a01a901ea01000603f601d92bbb098609c0808df0c706fbddf98ea30395aad9faed01f399cfc9db7fb1ff828539f3e8a3eb22df8baf8d0bcaaebaaf0aa1fedefb09e9ff95fd03b5ffcaa903a3aab1ff01fbccd19977ba88d1418eb0db23f8d4df56001101a60191cfa95bedc52998d918dbcf0c000701a601c3f902000b059801d901001a01a601e301000506b901dd02000ddf2bc1098606fee4cfb2c50396dca48bab01f48495d3cd7fe9e6e2d33a8d97b8bd22eea7d58b0bcfb7f1d90aa6beb4ad09eea6a79b03b7bfbc8f03a4e28d8901fcbaee9f77eeb3a74c000503ef0188b4a903001101a701928f8f5bedc529aadf18e6b90c000701a701c5bf02000b01a701df01001a01a701dc01000506b101c902000df12bd309860787f8d29fab039af182bce501f6c3e7f1a30181919e84bd3ad9a4f6b3239bfcc7850bded497d70ab3fdb4c309fb9bdaf503bbff91c103a9899ea744000601a4018bb3a903001901a40193cec15bedc529e0f11986f70c000701a401ca9102000b01a401f101001a01a401c801000506a2010df72bd90986078affa8c3cd039ca2cccda301f7aeadfb950181c985e58b3af2d48b8523ab98ed830be3ddcf810ab8bd89f509ffc2ec9303bdbf83a703aac0f9b141000503e30179bfddff04000803e3011201a4018ea75bedc529f2f71991e10d8fd306b2dd03cbd714000b02c801f701001a01a701c101000601a701fb2bdd0986078d83e286b9039d98fe82f701f7f5b281e10181eea0a5bf3b83c8ee9123b5abdbd70be78ec99d0abbbcedc10a82b2a2a703bebef9eb03abbbb68d0280bda0bb79e2cfe349000501a101d1f2ad03001201a101b8eb6c9ec729fefb08000701a101b9f302000f01a1011f0dfb03001a01a101bd01010000000dfd2bdf0986039dd496dde101f898f48587018280edc5d93b8c839fd723bab593810be8e786ab0abcfcdfa70a83e9fdb103befef58d03abf8d4bb0280e1ffbd79f488d5418eb0db24d7929b520011019e0194ce8d6c9ec72a84fd090007019e01bbc502000f019e011e0dfd03001a019e01bb010100000eaf02000e892beb098601f9ee8098eb0182f0bd86f53bbee1c8fb23d8eddefd0bf2f9f4ff0ac5fc8a8b0a8cb89fed03c1fed8d903aee88acf3e00050198017adcde8104001901980195cdd96c9ec72aa989090007019801c5b102000f0198011d0e8903001a019801ae010200000ea502000e932bf509860183cdbfa7f73be985c0d923f29cf3cf0bfbb4a6c50acdbbc3890a93cee79f03c4bec18303b19aa2b501c3ab92917bb3fabb418eb0db1dccadb511e181d309a6d08d049d98e302c4dbd50196b8836c9ec72ac7931ffdd11398970bcdcb06b2dd02f49301dfa574fb35951ff31c0e930ad10a970983038101e701a5694d372321150f0b07050301130ea40102019b003f0101000100
      (by decide) ⟨835, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1361,1,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block11 (.nil))
      26 2078 0xcc12aa309861fe888acab87138b9ecde6d108d6c88c8bdf06aeb4efa29b02f2988483f501de8eb5cf9374ac8ff2cd34f192eea31fddbec2950ac9ea968709b08796b308fcf58c85039082b29102fefcaed701f081b7d76d8ca4f95c000501bb01aee1d303000901bb0198fbd503000501bb0184ff9170eec325cfc11ffdd116c9a70f000701bb01b5e302000601bb01c51ff3220cc106001a01bb01bb0101000010b102000cc72aa909861ff7a9dbe0b11394b2d0d3b708dadceabd9906b1bbc5c6bd02f3c9ce94b301def8fbd98574e3f7d39b358ac282f51fecdae8930acef3cdb109b4c6ebe509819c9da30391c2a3f70380b489e101f0f4c8e16dc0cfcf64000501b801c09ac503000901b8019bbad303000601b801bef771a4d525e1c71ffdd116d4910e000801b801b501000601b801e31ff3220cc706001a01b801b001000604c701c92aab09861ffcb4ebc7bf1397b9a6f7d908dc8eb4cdd706b2bde2a7f302f484e6ef9d01df9cbddcab74f6c4f3b53592fcb4bb1ff1e49fbd0ad0cc8abf09b686ddcb0982d3f8ad0392829f990380f1a88f01f19af98f6dd288c15a000501d301c682eb03000901d3019ca4fd03000601d301d49971b6db25e7c91ffdd116d7df0e000701d301b7fb02000501d3013eed1ff3220cc907001a01d301ad010100000513064e0a0119180e0302020101010115000804da0110a702000ccd2aaf09862086cb8b95db139dc6d3c09d08def1c8eed306b4c29beadf02f4fb98a4f101dfe3c1e2f7759bdfb3e935a3f197c71ffbf78e910ad3fd84db09b986c1970985c3aec103938295dd0381ebe4eb01f1e7d9eb6df4faa55f000501bc01d1d3b703000901bc019df9d103000501bc0185fedd71dae725f3cd1ffdd116defb0f000701bc01b98702000601bc01811ff3220ccd06001a01bc01a601020000109d02000cd32ab509862095ecbacb8513a6dad6ad8308e386a7a08d06b7c8f28f8102f6ace2b5af01e0ce87ece975d3c794b735bda0ac99208b93b48f0ad986bc8509bdc696c90989eabfdf0394c287c30383a3bff501f2daeaf560000a01b901e38ca903000901b901a0b8cf03000601b901bec37290f92685d31ffdd116e9e50e000701b901bad902000601b9019f1ff3220cd306001a01b9019c01020000000cd52ab70986209af7cab29313a9e1acd1a508e4b7f1b0cb06b8cb8ef0b702f6e7fb909901e0f1c9f08f75e694b4d135c5dadddf20909cebb90adadef99309bf8688af098ba29ae903958282e50383e0dea301f3819ba35d000a01df01e8f4cf03000901df01a1a2f903000501df0186d3e572a2ff268bd51ffdd116edb30f000701df01bb9f02000601df01a91ff3220cd506001a01df0199010100001701161e0e0b0c0202022a0a15010e0000000603011c0a0e185d1a012307061304021028000b038e01db2abd098613b2f5afbe8b08e8cccfe28506bbd1e594d902f899c5a0d701e1dc8ffa81769dfc959f35df89f2b1209fb991b70adfe8b0bd09c3c5dde1098fc9ac870396c1f4cb038598b9ad01f3f4acad50000901b30124faadc104000901b301a3e1f703000601b30193cb72d991269ddb1ffdd116f89d0e000701b301bcf102000601b301c71ff3210cdb06001901b301108f02000507eb010ce52ac7098613c296def3b508efc4c2b4bb06c0dcf4fbe702fac1c0e6e901e38dda8abf76fafeb6a13689adea8f20b8e8a6890ae8a2e28309cb8596df0996dff3b9039981dcf50387cad19301f5b49e9351000a01db0197b6ff03000901db01a7f5c903000501db0187fdf573b3af26bbe51ffdd1178aa30f000701db01bfcf02000501db013ff91ff3210ce507001a01db01ff01010000150415060614180f0435080308040101100000001d160515180f081c15010a24000a04dd010cf92adb098613e0d9bdde8908fdb4a7d9a706caf394ca8302ff91b7f38d01e5f0eeabbb78b582f8a536ddf5d9cb20ebc6cfad0af997c58f09da8488db09a58d829d039e81adc9038caf80df01f8b481df51000a01b601d1c9fb03000901b601b09ced03000501b60189d2c974e7eb26f7f91ffdd117aeaf0f000701b601c58b02000601b601dd1ff3210cf906001a01b601e1010100000fd902000cff2ae1098613e9edc0caef0981c9868ae106cdf9eaeea50380c38283cb01e6dbb4b5ad78ecead8f336f7a4ee9d20fae2f5ab0afea0fcb909dec3de8d09a9b493bb039fc19faf038de6dbe901f9a792e95a000a01d001e382ed03000901d001b2dbeb03000601d00192af759dfd2789ff1ffdd117b9990e000701d001c6dd02000501d00140fb1ff3210cff07001a01d001d8010200000c0818182a050118040f02090608010201011218000701d8010fd302000d832ae5098613effaed93b30984ac9aabdd06cffea4b1910381b9b3b99f01e7a2b8bbf979928599a7378899d1a92184f5e3ff0b81d1f6d509e1c3c1d909aca3c9cf03a0c195f3038ee198c501f9f3f3c555000a01d701eed3b903000901d701b4b0bf03000601d701bcf375c2892796831ffdd117c0b50e000701d701c7e902000601d7018f1ff3210d8306001a01d701d2010200001502122e1f1a170e09030a0000001206031d0d0630051f0e14030c20000a01ba010d852ae7098613f381c3b7d50985dde4bc9b06d180c192c70381f4cc948901e7c5fabf9f79a4d2b9c13790d482ef2189ff9ba90b83aab3e309e383b3bf09addba4d903a1819195038f9eb6f301fa9aa3f3018bc3b1c3418eb0db25f4bbdf11e181d309a6d08d05b59ae902c4dbd5018ad29575d48f279c851ffdd117c4830d8fd306b2dd03c8af01dfa574fb41991ff3210d850ad10a970983038101e701a5694d372321150f0b07050301130fcf010101b0002b0101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1361,1,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block12 (.nil))
      33 2423 0x129902000bd529b709861dd5afd6eb9311e6b69ac0a5088bd2e991cb05f7bcde95b702d99bcddb9901cf90c89d8f6cbfc4a7d131a8c1fadf1dcbc196b909eec0b29308df8d95af08afb4d5e902f584b1e502e591c7a301dfe984a365dea4ed418eb0db21f4e1cf67000901ba01ec8df903000501ba0182e56c9ec7238ad51ffdd11586b30e000701ba01989f02000601ba01a91ff3220bd506001a01ba019801020000128b02000bdb29bd09861de4d186a0bd11efca9dad8b088fe7c7c38505fac3b4b9d902dacd97ebd701cffb8ea7816cf7ac889f31c1f18fb11ddaddbcb709f3c9e9bd08e3cceae108b3dbe78702f6c4a3cb02e6c9a2ad01e0dc95ad6692cfc364000501cc01869ac103000901cc01eeccf702c4dbd57cc2cb6c9ec7239cdb1ffdd115919d16000701cc0199f102000501cc013ac71ff3220bdb07001901cc01128a01020000092e27090327051901030a1100070bff0111ef02000be729c909861e8393e58b911281f2a386d708989184a5f90680d0e1829d02ddb0ac8cd301d1d09abae56de6fbc9bb31f4cfb8d51df99688b309fddcd89108eccc95c508bcaa89c302f9c4879702e9b8d8c101e2c2b7c166fba4ef5f000501b701a98ca503000901b701f3caf302c4dbd57dc2976c9ec723c0e71ffdd115a6f116000701b7019d9502000601b701831ff3220be706001a01b701ee01020000000bf329d509861ea1d6c3f5e512949aa8e0a308a0bac188ed0686de8dcae102e093c0adcf01d3a5a6cec96ed6cb8ad732a7ade1f91e97ced4af0a87efc6e508f5cbc0a908c4f8abff02fcc3eae302eca88ed501e4a8d9d567e3fa9b61000501bb01cbfe8903000901bb01f8c8ef02c4dbd57ec1e36c9ec723e4f31ffdd115bcc516000701bb01a0b902000601bb01bf1ff3220bf306001a01bb01d30101000001070081000bfb29dd09861eb68383929d12a0b581f1ab08a680e9cae5068ae780d0b902e280a398f701d4b3aedbe16fa1808bbf32c997a8911eabf4b1d70a8ed1bb9d08fbcb87c108cad798a702fec3d7eb02ee9d888d01e5c29b8d68a9dde3418eb0db22e39fa16d000801ba0104fbf29702c4dbd57f96eb6c9ec723fcfb1ffdd115cafd17000701bb01a2d102000501bb013be71ff3220bfb07001a01bb01050de90111a902000c8729e909861ed4c5e1fcf112b2dd87caf708aeaaa6add90690f4ad98fd02e4e3b7b9f301d688baefc57090cfccdb32fbf5d1b51ecaacfdd30a98e4a9f10984cab2a508d3a5bae30381c3bbb702f18cbea101e7a8bda16992b38f5f000501bb0186918503000901bb0180f09303000601bb0196b76ce39524a1871ffdd115e0d10e000701bb01a5f502000601bb01a31ff3220c8706001a01bb01a801000501bb019d02000c8d29ef09861ee3e791b29b12bbf18ab7dd08b2bf84df930693fb83bd9f02e69581cab101d6f380f9b770c8b7ada93395a4e6871ed9c9a3d10a9dede19b09898a87d708d7cccc81038383ad9d02f2c499ab01e89bceab69c6dde55e000501bb0197c9f703000901bb0183af9103000501bb0180d69d6d99a724b38d1ffdd115ebbb0f000701bb01a7c702000601bb01c11ff3220c8d06001a01bb019c01000501bb019502000c9129f309861eedfdb180b712c1feb780a108b5a299808f0695ffbd808b02e78bb3808501d7ba85808370edd1eddd33a699c9931ee3dc92a50aa19edbb7098c89eba308dabc8295038483a3e102f3bed68701e8e8af8769e9cfc95e000501bb01a39ac303000901bb018583e503000601bb0180e16dbdb324bf911ffdd115f2d70e000701bb01a8d302000601bb01d51ff3220c9106001a01bb019401020000118902000c9729f909861efd9ee0b5e112cb92b9ed8708b9b6f7b1c906998693a4ad02e8bcfd90c301d8a4cb89f571a5b9ceab33bfc8dde51ef2f8b8a30aa6a892e10990c9c0d508dee393b30385c395c702f4f6b19101e9dbc0916a9dfa9f64000501bb01b4d3b503000901bb0187c2e303000501bb0181c0c76df3c524d1971ffdd115fdc10f000701bb01aaa502000501bb013cf31ff3220c9707001901bb01118802000504dc01f902000c9f2a8109861f91cb9fd29912d7ad92fe8f08befd9ff3c1069d8f86aa8502eaa9dffbeb01d9b2d3978d71efeecf9333e1b2a3fd1f879e95cb0aad8a87990996c987ed08e4c1ffdb0387c382cf02f6ebaac901eaf581c96ae3dde75e000501e601cbf4cd03000901e6018aec8b03000601e60195cf6ebbdd24e99f1ffdd1168bf90e000701e601acbd02000601e6019b1ff3220c9f06001a01e601f801020000190642050a041d1701020a020304020210000000080709181503230a020110081811070129000c04dc01a32a8509861f9be1bfa0b512ddbabfc6d308c1e0b494bd069f93bfecf102eba091b1bf01d9f9d79dd97295898fc733f2a787891f91b1849f0ab0bb81b50999c8ebb908e7b1b5ef0388c2f99302f7e5e7a501ebc1e2a56b86cfcb5a000501bb01d7c59903000901bb018cc0df03000501bb0182c0936edfe924f5a31ffdd11693950f000701bb01adc902000601bb01af1ff3220ca306001a01bb01f10101000010e302000cab2a8d09861fb08dfebced12e9d598d7db08c7a6dcd6b506a39cb2f2c902ed8cf49ce701db87dfaaf172dfbe90af349490cda11fa5d6e1c70ab79cf5ed099fc8b2d108ed90a297038ac2e69b02f9dae0dd01ecdba3dd6bccb39364000501bb01eee6b103000901bb018fea8703000601bb01959b6fa881258dab1ffdd116a1cd0e000701bb01afe102000601bb01d71ff3220cab06001a01bb01e20102000010db02000caf2a9109861fbaa49e8b8912efe2c5a09f08ca89f0f7b106a5a0ecb5b502ee83a5d2bb01dbcee3b1bd7384d8d0e334a585b0ad1fafe9d09b0abacdf08909a2c8969d08efffd8ab038bc2dcdf02fad59db901eda884b96befa4f7418eb0db23fab6fd6c000901e60191bedb03000501e60183bfdf6fcc8d2599af1ffdd116a8e90f000701e601b0ed02000501e6013deb1ff3220caf07001a01e601da0102000005120105140b3b18021705090604010110000000241813052708011815020102040a0603102a000a01bf010cbd2a9f09861fddf28cdceb138591a19e8d08d3e4f7eae306acb0b5dfaf02f1a1d2cea101ddc7b1c8c77486f5b29934e09e8b971fd3abd3c10ac6b99beb09ad87b2e708fa85d5f1038f82bbcd02fe81f1fb01efb4d6fb6ce9b395418eb0db24a3918711e181d309a6d08d0597a78102c4dbd50184d4cd70cab725c3bd1ffdd116c28b0d8fd306b2dd03b4d701dfa574fb3eb11ff3220cbd0ad10a970983038101e701a5694d372321150f0b070503011310c1010101b500390101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1361,1,true⟩],1429,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block13 (.nil))
      24 2226 0x19022615030a17190c010a020c000000060302010e09011d13541a08021404150f0d1223000b03a7019528f709861cb2cbdd87d31184e0d1b7e50c95d7a7f0ff07dfa0a5828b05d6f5c5e7f702cab5b780d901c6a087b3cf67ec9ca1912f99f5c99f1ca993abf909b8b18ed308af90dbef0881bdf3a902e585c9a502d5e9fbe301d69cf8e35c000601c101b4a8a120bad88f13bce88909e28ec104d1c3b902c4dbd576daa56c9ec721ca951ffdd11492f30d8fd306dbd10386df01eab974fb37e91ec5230b953b001a01c101c70101000013bb02000b9928fb09861cbce1fcd5ef118aedfe80a90c9a85b5b78b07e283b9a38705d8f9ffaae302cbabe8b6ad01c6e78bba9b6891b6e1c52faaeaacab1cb3a69acd09bbe288ef08b290bfbb0884ada9bd02e685bfe902d6e4b8bf01d6e9d9bf66000601e601cdf39520c6a8db13c3e59d09e5ceb504d3988d13000501e60184e96c9ec721d6991ffdd1149a8f0d8fd306de850387eb01eb8d74fb37fd1ff3230b9923001a01e601ba01020000061a25031701130b0105090201010e000000161b0b0d2d061005120911050c24000b0885019f298109861ccc83ac8b9911948280ed8f0ca0cac9e09d07e69897d4c105dc80d5cf8502ccddb2c6eb01c7d1d1c48d68c99ec2932fc499c0fd1cc2c2c0cb09c0ebc09908b6d094ed0888d4badb02e7c5b1cf02d89c93c901d7dceac95c000501be0147f4a3c320d7e1cd13cea0fb09eaeea304d5d78b02c4dbd577c4cf6c9ec721e89f1ffdd114a4f90d8fd306e1d30389bd01ec8b74fb389b1ff3230b9f3c001a01be01a90100060af701a7298909861ce0afeba7d111a09cd9fe970ca9a6e4ecb507ebdec096b905e089c8d4dd02ceca95b29301c8dfd9d1a56993d3c2fb2fe68387951cd6e89df309c7cdb4d108bccfdc85088eb3a78302e9c59ed702da918d8101d8f6ac815c000501c50148a7b9ab20ef82e513dc9ba309f1ee8b04d980b314000501c50199d76c9ec72280a71ffdd114b3b10d8fd306e6bb038bd501edb374fb38c31ff3230ba723001a01c501910101000001070081138702000bab298d09861ceac68af5ed11a6aa86c6db0cadd4f2b2c107eec1d4b7b505e28e8297c902cfc0c6e7e701c9a6ddd7f169b8ee83af2ff6f7eaa11ce0fb8cc709cafeaeed08bfcfbfd10891a2dd9702eac5959b02db8bc9dd01d9c38cdd6a000601c101b5c1f920fad3b112f7a9a10b000501c101dad58703000501c101c49b6c9ec7228cab1ffdd114bacd09a6a306b2dd038ce117000601c101d71ff3230bab06001a01c1018601020000138102000bad298f09861cefd19adcfb11a9b0dceafd0cafebf995c707eff39ec7f305e3909ef8ff02cffbdfc2d101c9ca9fdb9769cbbba3c92fffb29be71ce684c3f109ccd6ebfb08c18fb1b70892dab8a102eb8590bd02dbc8e88b01d9e9bd8b66000601d501c1e1cf2180bbd712fad4e70b000501d501dbbfb102c4dbd578d9bd6c9ec72292ad1ffdd114be9b09a7f506b2dd038da71f000601d501e11ff3230bad06001901d5011380010200000e0521102d040201172703080c13000807ec01f102000bb3299509861cfef2ca92a511b2c4dfd7e30cb6b18dbed907f487fcf9ad05e696f59da102d1ada9d38f01cab4e5e5896a83a384973098e1b0b91cf5a0e9ef09d1e0a3a508c5cf86e9089781c9bf02ecc582a302dd80c39501dadcce9560000501ec0145e6c0d12191f4c91384d7b90c000501ec01ddfeaf02c4dbd57999a36c9ec722a4b31ffdd114c98509aceb06b2dd038ef91f000501ec0138ff1ff3230bb307001a01ec01f0010200000401180a091d130201010514180c0109010212000000010404011d010c31350c070103020e2a000a07be010bbf29a109861d9db5a8fcf911c4ece5b1af0cc3bbb690fd07fcb1b9dca105eca4a1e5e502d490bdf48b01cc89f1f8ed6af2f2c5b330cbbfd9dd1d93d9b5eb09dbf391f908ceceb1cd089fcfebfb02efc4e5ef02dfeff9a901dcc2f0a95d000601bb01affed521b4e6ad1398dcdd0b000501bb01e2fcab02c4dbd57a98ef6c9ec722c8bf1ffdd114ded916000701bb01929d02000601bb01bb1ff3230bbf06001a01bb01cf0101000012b702000bc929ab09861db6ecf880bf11d48e94e6d90883a9acaed705f1afb1ccf302d6b8b9ba9d01cdbbbc89ab6bcff4e6b530f5e3d1bb1dad88cabd09e4adc3bf08d68deacb08a6e6b3ad02f284ce9902e2a2918f01de82e28f018bc3b1c346ed9d8321d1efeb13a9b6bb71000601b7018ffd02000501b70183996c9ec722e6c91ffdd114f0df0e000701b70194fb02000601b701ed1ff3220bc906001a01b701b601000504be010bcb29ad09861dbbf887e7cd11d794eb8afb0884daf6bf9505f2b1ceaea902d6f3d2958701cddefe8cd16be2c286cf30fe9e83811db29281e709e68680cd08d7cddcb108a89e8eb702f2c4c9bb02e2dfafbd01dea992bd658788b35b000501b701d7d89103000901b701e7faa703000501b70198bb6c9ec722eccb1ffdd114f4ad0e000701b70195c102000501b70139f71ff3220bcb07001a01b701b101010000000bcf29b109861dc68ea7b5e911dda297d3bf0887be8ae09105f4b687f19502d7ea83cadb01cea682939d6c87dcc783318f92e68d1dbca4f0bb09e9b6fae908dacdbffd08ab8dc4cb02f3c4bfff02e3d9ec9901def5f39965a9fa9761000501d001e3a8dd03000901d001e9cefb03000501d001c2ff6c9ec722f8cf1ffdd114fbc90e000701d00196cd02000601d0018b1ff3220bcf06001a01d001a70101000030042a020219021502070b0202040e14000701bf0112a302000bd129b309861dcb99b79cf711e0a8edf7e10888efd4f0cf05f5b8a4d2cb02d8a59ca5c501cec9c496c36c9aa9e79d3197cd97d31dc1aea7e509eb8fb7f708dc8db1e308acc59fd502f484bba102e4978ac701df9ca3c765bbb389418eb0db21e9918311e181d309a6d08d04eab9a502c4dbd57bd8a16c9ec722fed11ffdd114ff970d8fd306b2dd03979301dfa574fb3a951ff3220bd10ad10a970983038101e701a5694d372321150f0b070503011312a2010201b800290101000100
      (by decide) ⟨714, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1361,2,true⟩],1667,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 178 0xfd5022c1c020c0c0f04022a0b0d0405010e050fd31500054b01d302020624040701191601310c010107020210050200000fb11900050601ab0100050601a901000506019b020100000f8d020c260e0801110811050119180c0b010110050f8b020300000f892200050601fd0100050601f30100050601ed0100050601e50100050601df0100050601cb0100050601c30100050601bf0100050601bd0100050601b1020100000ea702010900430101000100
      (by decide) ⟨833, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1303component_03Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1361,2,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block15 (.nil))
      36 211 0x119f02000506019702010000118b0700050601fb0100051c01f30204072547160a0f01010d060302010e1100052801e50100050601dd0100052201c502150805012f02180f0405180e0412010108010101141700055701bd0100050601b30100050601af0100052101a9027719180c09030e08022d020102021401100510a702030000109f1c000506019b02010000109102130501011404100107290202021009180d010502020216050200001083020100000fe3020810011121015010090404080c050200000fdb02014100470101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1361,2,true⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block16 (.nil))
      36 258 0x13d10200051e01cb020404021602181e040e18240101090101101300052201bf0100052201ad021204131e010e0a090701040201300d0702010101140502000013951d00050601890201000013830700053901f30208010b0e17100504600e0912051c1601100512f11600054301d3021c17012c041106010f1a04050b080301100502000012b91900050601b50100050601ab0100051f01a5022e02131403071816040c030502010e0512a302030000129b02010000128d2000052101f1020304011a1501021c11020116170c0808100511ef1600051f01d50201000011c502030501010a040a1817555d030c010e0511c30203000011ab02012200450101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1361,1,true⟩],1667,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 174 0xfd50249010a061902051811020503090d0e050fd31500054701d3020c0f0118111f16011912050102070205080112050200000fb11b00050601ab0100050601a901000506019b020100000f8d020d1d1d5c070d050204010a050f8b020300000f891c00050601fd0100050601f30100050601ed0100050601e50100050601df0100050601cb0100050601c30100050601bf0100050601bd0100050601b1020100000ea702010900430101000100
      (by decide) ⟨833, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1361,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block18 (.nil))
      36 200 0x119f02000506019702010000118b0700050601fb0100051c01f5021002371817011701070c0e0b04011000067101e50100050601dd0100051e01c502090b030b310e04071818020708010601101300054d01bd0100050601b30100050601af0100051f01a9021a1a1401033c24030a04050101010e0510a702030000109f1a000506019b020100001093020f03030417042c1a012c05090a060e050200001083020100000fe30204030b0d14042e010116020c1507020710050200000fdb02013d00470101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1361,1,true⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block19 (.nil))
      36 253 0x13d10200051c01cb02010615132a0e0d0b18090a0302011000061c01bf0100051c01ad02150928151d0701181809070502020e0502000013951700050601890201000013850700053901f3020b07020e230311050247031303010e0512f11400054501d3020e0b1b150314040b0a020b0e080f03070f01120502000012b91b00050601b50100050601ab0100051f01a5021402101829051802180202080c010e0512a302030000129b02010000128d2000052101f1022820180f0812020203181503020f0701100511ef1600052301d70201000011c50241110e180d0b0d0402020201160218120601120511c30203000011ab02012600450101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1361,1,false⟩],1363,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block14 (.cons rankEight1155Head1303component_03Block17 (.nil)))
      18 1456 0x15a30204062a06181501020a140b140a020e05159f02030000158b1b00050601ed0100050601ad02010000148b0201000013dd02050319062e0254130b180501180b0201060512050223001a0bea01060101010e0a3e0701011948140418300d010901011813000708b401159f02000ad728b909861b94f2f38ba110a691ded3c70bd28cd5f2c507b49fab838905b7b0ca9bed03f0d9c7a69702bc8ab9818302aa82c4b0c101bdd388cdb50187bbaadbef63abc1baeb3f9bd899e72d93e3c9a51b8beef8e30983faa8a10880d4949507d4feebf302d5c6dc8702c6ffced101ccf79dd178000601d701a7df9b1f86b6f512d0d49309e18dcd05f981b702d4d59571c7876cdbd160af85208fd71ffdd113a38108e1af06b6ab02f5e501e0a36ffd35b31ec5280ad73e001a01d7019e0102000001070081000add28bf09861ba494a2c0cb10afa5e1c0ad0bd8d1ea9bd707b8b489b4c305bab7a0c08f03f2f0ce899d02bdbc8391c102aba9fbd2ab01bebdced7a7018887b899e563e3a99bb92dad92ddf71b9b8b9ee1098983dfcb088593e9c707d9a5fd9102d786cded02c8b7a9db01cdeaaedb79000501cd0144ce8fc91f97efe712db8ff109e6cbaf05fcacfd02d694c77286ed6d98db60e59720a1dd1ffdd113adeb08e6a506b9f902f7b701e1a16ffd35d11ec5270add3f001901cd01158702000506c2010ae528c709861bb8c0e1dd8310bbc0bad1b50be1ae85a7ef07bdfab1f6bb05bec093c5e703f5e4d78da502bfa8e5fce902ad899ad4e301bfcbd6e4bf64adde9ca12dcefca48f1bafb0fc89098fe5d483088b93b0df07df84e9b902d986baf502caaca39301cf83f09369000601ca0181a5b11faf90ff12e98a9909edf3870680e78502d893df72dbf56dea9361adaf20b9e51ffdd113bca308eced06bee102f9cf01e2c96ffd35f91ec5260ae53e001a01ca01e90101000014a902000af728d909861be6a4effd8110d6fcc397e70bf4fdc2a3a507cab8cd8ae905c7d496b2cd03fca9ebb6b702c3bdc4aea301c28ba9829565d595be8b2e9b89e2851bdd85ee83099f81fa810898d2b0f507ebfa9d9302ddc690a702ced3b4b101d1dda3b16c000501c40145f4b6bb1fe3bbd51388bdb309feacad068ae9d702dcd1f5749ba76fa1b162cfe520eff71ffdd113dce108fbcf06b2dd02fec501dfa56ffd36d31ec5250af73f001a01c101a801020000148702000b8128e309861bffdcbf80c710e69df2cd910bfff0e492c307d1b0bfdd9f05ccdfa699db02c5e5bff4b501c3bcf392d366b297df8d2ec5add9e31bf6b582d509a7bcabc708a091e9f307f390e4c502e085f8d102d185cc9701d39d959766000501ea0146b4b1dd2080c5931399f6a509d0cefd04c99c9502d095c57585d16c9ec7218e811ffdd113eee70d8fd306cfcd0381a301e79574fb37851ec5230b813c001901ea0114860102000003022906280830010d02020403010e000000150401011902130218032c04032409011029000a0383010b8f28f109861ca3aaadd2a910fbcccecaff0c8f9293c7ed07db8bc6d0d105d3eeefc3d502c983ecf09b01c5b5c1a9dd67b4b4c0c32f80c6b4cd1c99f785fb09b3a7d7a908aad186bd07fd96e28b02e3c5d7bf02d4b2a0d901d5a9e7d95d000601be018df7f320a99f9d13b2acab09dceed304cf84bb13000501be019abf6c9ec721b88f1ffdd11488890d8fd306d88303858d01e9bb74fb37cb1ec5230b8f23001a01be01d901000501be010b9328f509861cadc0cda0c51181d9fb93c30c93c0a18df907ddeedaf1cd05d5f3a986c102c9fa9ea5ef01c5fcc5b0a967d9cf80f72f91bb97d91ca489f4cf09b6d8d1c508add0ea89088086989f02e4c5ce8302d5acddb501d5f6c8b5018bc3b1c347a7c2e720b4efe913b9a9bf09e0aec704d0d98f02c4dbd576c5836c9ec721c4931ffdd1148fa50d8fd306dab703869901ea8f74fb37df1ec5230b930ad10a970983038101e701a5694d372321150f0b070503011313cd010101bb001f0101000100
      (by decide) ⟨681, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1327,1,true⟩],1721,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2085 0x1e03032901061101140505490c0d0008038401d302000db92af909861480e0ed86b7098bfdbd9a9906d5caf9d7bd0383ff94b3b301e8e5f2d28579f8b5fa9b37b6deabf521a0ebe7930b8af9a2b109e9e3c4e509d383e4dd03a3a196f7039bd6cc9f01fbc78de154000a01b601f7efd703000901b601b8f9d303000601b601b1f779a9ab28b8b91f97af18a1ef0e000701b601bbd902000b01b601b901001a01b601d2010005038401d102000dbb2afb09861483dde28c95098daacfbfdb06d6c9f684870384b8efeac901e988c38cdf7a8ac7dc8137befdd8af21a5e581e90b8cccaba309eb9ed0ff09d4bbbfe703a3dfc5d5039c93eacd01fbecc3b354000501ce0105038301fd9bf503000901ce01b9e1a903000501ce018bc6d579bbb128bebb1f97af18a5bd0f000701ce01bc9b02000b01ce01bb01001a01ce0105128b01200103050f04161a1304191806060c01100008079e010fc302000dc52b8509861492ceaba8eb09948caafba506dbc4e3e2f90386d9b8feb701eab5d5b2a17ae5a0c4ff37e89ab6d121bec387970b94ebd7dd09f2c68e8109dbd2879903a697afab039ec682b301fda7cfcd0188859dbd3fbe96a52497f98b62000801b50105bde7d704000501b5018caeab7a95cf28dcc51f97af18b7c30d8fd3069ea303bee518000b01b501c501001a01b501c201000501b501b902000dcd2b8d0986149ec1ffbfe30999c0f491ad06dfc0d595a10388c0a6db8f01ebc0979d897bade7cc97388997e8b921d2a7f1ef0b9bb7fba509f8b2bee909e1b0f3c103a890eaa303a0bafbeb01f9f0978d73d685db3fbe96a523d9955f001301af0181a369c4b928f4cd08000701af01949502000f01af01210dcd03001a01af01b8010005079401b102000dd32b930986099dc8ab81f306e2bdca9aff0389edb980d101eca888cd977be49cf1c938a1f5ede721e193c1f10ba0b195fb09fce3e3b709e5d884df03a9cbf6bd03a1f2d6f549000601ac0189898503001a01ac01bfbd69c4b92986d308000701ac01998b02001101ac01d301001a01ac01b001000509e6010dd92b99098609a1cfe1f2b906e5babfa0dd038b9acba69301ed8ff9fda57c9ad296fb38bad3f39521efff91f30ba5aab0d10a8195888509e9ff95fd03ab8782d703a3aab1ff46000601ac01bc8caf03001901ac018dfdd769c4b92998d909000701ac019e8102001101ac01d901001a01ac01a901010000000ddf2b9f098609a5d798e2ff06e8b7b4a6bb038cc7ddcbd501edf7ebadb37cd187bcad38d3b1f8c321feeae1f50baaa3cba70a85c6acd309eea6a79b03acc28ef103a4e28d894c000501de0174ef8fd904001901de018ebbf169c4b929aadf09000701de01a2f702001101de01df01001a01de01a101010000021b1206146211010812061b0907050110000000010401190513106e0d0b0c1e040d0404102a000501010609ad010000000df12bb1098609b1edbdb4d106f1ae93b7d50390cf94bc9b01f0afbfbddd7df4a7acc3399dcc88cd22abadd1fb0bb98f9ba90a92da9abd09fb9bdaf503b0f3b3bf03a9899ea749000601af018899d703001901af018ff6bf69c4b929e0f109000701af01b1d902001101af01f101001a01af018b010100000f8502000df72bb7098609b5f4f4a59706f4ab88bdb30391fca6e1dd01f197b0edeb7eaadcd1f539b6aa8dfb22ba99a1fd0bbe88b5ff0a978bbf8b09ffc2ec9303b2aebfd903aac0f9b14f000601af01bb9d8103001a01af01b4d969c4b929f2f708000701af01b6cf02001101af01f701001a01af0184010200000f8102000dfb2bbb098609b8cf98f09b06f6a98196c70392efddd08901f1dcd1e39f7ecf8095c139c6e8e6ef22c48bd7a90bc1aec7e30a9a81d7bf0a82b2a2a703b3ab9d9503abbbb68d4f000601a901dd9f9d03001a01a901de9569c4b929fefb08000701a901b9f302000f01a901200dfb03001901a9010f8002000501a901ff02000dfd2bbd098606f7a7fdc3910393a9b9879f01f1ffa29df97ee191f7a739cf8893a922c984f1ff0bc381d0d50a9bbce3d90a83e9fdb103b3e9cbf303abf8d4bb43000501a90176eea0ab04001901a90190f2f369c4b92a84fd09000701a901bbc502001001a9010dfd02001a01a901fe010200000ef102000e892bc9098606fda1e7cecd039683ddd2a301f3cf84fe957fcdfcc28b3a80c49e8522e6dc92830bccf486810aa49facf50a8cb89fed03b6dfe4a703aee88acf49000501a70177d4a6ff04001901a70191efa769c4b92aa98909000701a701c5b102001101a7018901001a01a701f001000503f3010e932bd3098607829cd5adbf0398a4a6e69101f4fc97a3d70180a8d5ab893aa9e0fca722ffba97b10bd593b2bb0aabc6e9f70a93cee79f03b997cdfd03b19aa2b541000501a40178a9acc504001901a40192d6fd69c4b92ac79309000701a401cdcb02000f01a4011f0e9303001a01a401e5010100000ed902000e9f2bdf0986039afecbb19501f6cbfa83f3018195bff5ed3adb9d8783239d91b7b50bdf85e7e70ab4a9b3930a9c9d89db03bc8de6b103b489d8c901bebac2ef798fb3993fbe96a551000501a801a89dad03000d01a80193d3b169c4b92aeb9f09000701a801d7b702001101a8019f01001a01a801d801020000010700810ed102000ea72be70986039ce5b98ded01f7d6bbeedb0181de86fd853afc9ab8eb23b0f6a28d0be5d28baf0aba95e3fb0aa1fbf68303be87a1a903b5fed28101bf95b2ed79d3b7d13fdcbbcf1ceddbcb11b0bee70988f0f3048fd69d02bccdab0194a6a969c4b92b83a71f97af12dae90bddff069ea302eaed01d9db728533eb1f8d1e0ea70aaf0a970983038101e701a5694d372321150f0b07050301130ed0010201ab00370101000100
      (by decide) ⟨860, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1327,1,true⟩],1615,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block22 (.nil))
      23 2034 0x11020205182c1a01010f20170c000609f2010911071230051002012f04090902010f000d07ff01d32a9309861faefd83cdfb12e8fe9be1fd08c6ff98a0f306a2ffb3f5ff02ecffddb5d101daffeba09772dbabfec934929fd0e71fa4c696f10ab6ecdcfb099f9dd6b70989eabfdf038ab4c7bd0383a3bff501ecd2de8b56000a01b901edc0d703000901b9018fd2b103000601b90190bd7290f92685d31f97af16e9e50e000701b901bad902000601b9019f1f8d220cd306001a01b901060fad010cd52a9509861fb3f7f1aced12ebfb90e7db08c8acaac6b506a3feb0a2c902edb9b8ece701dba2bbdaf172edbde0af349abefda11fa9bfb1c70ab8bfe5ed09a0d8e2d1098ba29ae9038af2f69b0383e0dea301ecf893dd57000901bc0123f39603000a0b8b0190ba8703000601bc01a59b72a2ff268bd51f97af16edb30e000701bc01bb9f02000601bc01a91f8d220cd506001a01bc01ed01000503a901e302000cdb2a9b09861fc2e8bac9c312f4f1eff8f508ccb3e1b6fb06a6fba5a8a702eee6cb92a901dc8aad8aff73a3f385e134b39d82cf1fb8ab81c90abdb980c309a58a879f098fc9ac87038cae82b5038598b9ad01ede8b4d35a000a01ed018497bf03000901ed0192f18903000501ed0183e3b572d991269ddb1f97af16f89d0f000701ed01bcf102000601ed01c71f8d220cdb06001a01ed01e2010200002906011503181818040e0617010d08041000000003020402030503540306144c120624271501122c000703a101010700810000000ce52aa509861fdbcedfa3fd1383e2b995cb08d395bcf2c506abf693879902f18794a69701ddb7bfb0c173fecbeedf34dcb9e0f11fd18986f70ac5d8acfd09acb1c4a10996dff3b9038ee5ec8b0387cad19301efa3c0ed5e000a01b601a0c402000a0bfe0196f7b703000501b60184cb8b73b3af26bbe51f97af178aa30f000707e201bfcf02000501b6013ff91f8d220ce507001a01b601d101000504f601b102000cf92ab9098613a1c3cbcef708e0d8f3e9d906b5ebeec4fd02f5c8a6cdf301e091e3fbc575b3fdc0db35aef39db52082c591d30ad69785f109bb80bea509a58d829d0393d5bfb7038caf80df01f299d9a154000a01e101d99d8503000901e1019f849303000601e1019ab774e7eb26f7f91f97af17aeaf0acfa1069ea303ab9917000b01e101f901001a01e101b001020000400205130618180f0913160702110402100000000c02041405170106127d27040e040601102a000a01df010cff2abf098613aabaaae09108e4e0aada9f06b8e8e3cadb02f6f5b8f3b501e0f9d5abd375eab2e68d35c7d1a2e32091b0e1d50adb90a0c709bfb1e2f309a9b493bb039590cbd1038de6dbe901f389fa9751000a01df01ea9e9303000901df01a1bb9503000501df0186d8d1759dfd2789ff1f97af17b9990ad497069ea303acdf18000a01df010cff02001a01df01a70101000012080502032c17052e0213050b0a010310000000131a04010c1f020101191e1002010e28000a08c2010d832ac3098613b0b494ebcd08e7bacfa5a306bae6dca3ef02f7e8efe1e101e1bef6a187768ed6a9d935d88ffbd7209ba397810adeb6b2ab09c2a7fba709aca3c9cf03968da98d038ee198c501f3d4e5bb51000a01b601f5c9c703000a01b6018ac102000601b601828d75c2892796831f97af17c0b50ad7bb069ea303ade317000b01b6018301001a01b601a101010000109f02000d852ac5098613b3b189f1ab08e8e7e1cae506bbe5d8d0b902f8a2cb98f701e1e1c6dbe176a0e88bbf35e0afa89120a09cb1d70ae089bb9d09c3e387c109addba4d90396cbd7eb038f9eb6f301f3fa9b8d5a000a01b601fb9fa103000901b601a3f29703000501b6018796eb75d48f279c851f97af17c4830ad98d069ea303aea518000b01b6018501001901b601109e02000501b601fb02000d9d2add098613d78c86b69308f985bd8cfd06c7d9ace7b102fdd794aeff01e5818c9c9977fabda18736c3a7bdc920dbcaf1df0af3eea5f509d5a899f909bef7e9d1039cb888d30394fda39b01f7bb9ee554000a01b601e8bdb103000901b601adce9f03000601b6018fd377acd727e49d1f97af17efab0e000701b601b4bd02000b01b6019d01001a01b601fa010200000ff502000da12ae1098613dd85f0c1cf08fbdfe1d88106c9d7a5c0c502fecacb9dab01e5c6ad91cd789ee0e4d336d3e696bd20e5bda78b0af794b7d909d89eb2ad09c1e79fe5039db4e68f0395f7dff701f8868a895a000a01b301f3cec503000901b301af9dcb03000601b301b98f77d0e327f0a11f97af17f6c70e000701b301b5c102000b01b301a101001a01b301f401020000000da32ae3098613e082e5c7ad08fd8cf3fdc306cad6a1ed8f02ff84a6d4c101e5e8fdcca778b0f2c6b936dc85c2f720eab6c1e10af8e7c0cb09d9d9bec709c39efaef039df394ed0396b4fea501f8abbfdb57000901b30124f9978f04000901b301b085a103000501b30189cded77e2e927f6a31f97af17fa950f000701b301b68302000b01b301a301001a01b301f101000501b3010dad2aed098613eef3aee4830983eecfb98d06cfd18fcc810381a4efe8af01e7968ff1e9798bcbafb73785a2a199218394c78f0b8186ed8509e180fbc909cab5c2a103a0aafec30398e7968b01f9e6cbf50188859dbd3fbe96a52595828111a89dad0988f0f305b48bcf02bccdab018ab5c378bd872894ad1f97af188c9b0d8fd3069ea303b8cd01d9db728533eb1f8d210dad0aaf0a970983038101e701a5694d372321150f0b07050301130fe3010101b0002d0101000100
      (by decide) ⟨807, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1303component_03Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1327,1,true⟩],1523,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block23 (.nil))
      31 2569 0xbf329b309861dc0f3f0839b11da92a9cedd088688aa989305f3b0e39a9f02d7adb8ddb101ce81d59eb76bf4d7a8a93186befb871db78c96d109e7d9b29b08d9898cd708c4f8abff02f383849d02eca88ed501dececfab65988ce55c000501d201ddaef703000901d201e8e29102bccdab7bad9d6baed923e4f31f97af15bcc509e1ab069ea303a0b91f000601d201bf1f8d220bf306001a01d201b7010100001309102c080f0202020f0c180e050501101600070aab0112a502000bfb29bb09861dd4dfa6fee311e685fde5d5088bbcf3ae9b05f7acd4ccc702d994a6ba8901cf8c97899f6cbd9eafc131a7bcacef1dcaf181a909eea5d5e308def5bdbf08cad798a702f4fcbf9502ee9d888d01dfe4a5f365dc919d3fbe96a521f485df67000901ba01ec80e903000501ba0180956bf6f123fcfb1f97af15cafd09e7f3069ea303a2d117000501ba013be71f8d220bfb07001a01ba01a401020000128902000c8729c709861df2c0b9b88f11f7f3bc88890893cbe18fa705fda6bed88302dbeecb858d01d0dbf9e9bb6daa88faa531d8f8b7cb1de8c8a1ad09f8988b8f08e7d886db08d3a5bae302f7f2d7c902f18cbea101e1c4e7df66c297f164000501b7019687fb03000901b701f0eeed02bccdab7cfcc96ce39524a1871f97af15e0d109f1df069ea303a5f51f000601b701a31f8d220c8706001901b701128802000602f5018d29cd09861e81b182d4e51280ea9b99a30897d397ffed0680a3b3dde102dd9bddaacf01d1c3eb99c96de0be9fd731f1d6bcf91df7b3f1af09fd91a5e508ec89aba908d7cccc8102f9ade3e302f2c499ab01e2b588d566f59b9b5a000501be01a7898903000901be01f3a5ef03000501be01bae36d99a724b38d1f97af15ebbb09f6d5069ea303a7c717000601be01c11f8d220c8d06001a01be01fb010103000608f50111f302000c9129d109861e8ba6de92c91286e485a4df089aadbccaf10682a1acb6f502de8f9498fb01d2898c8efd6e84e1e3a332829595ed1e81a6a6db0a80b7b7c908eeffc3dd08dabc829502faaac19f02f3bed68701e2fff3f967979db75f000501b701b2b4bd03000901b701f4f59b02bccdab7de49f6dbdb324bf911f97af15f2d709f9f9069ea303a8d31f000601b701d51f8d220c9106001a01b701f201020000000c9729d709861e9a97a7af9f128fdae4b5f9089eb4f3bbb706859ea1bcd302dfbca6bebd01d2f0fdbf8b6ebb9788d5329af39b9b1e9091f6dd0a85b0d29f08f3b0e8ab08dee393b302fbe5cdb902f4f6b19101e3f094ef67caa0e161000501b701c3b5cb03000901b701f7ac9d03000501b701a2b96df3c524d1971f97af15fdc10e000701b701aaa502000501b7013cf31f8d220c9707001a01b701e501000607bc019f29df09861eae82deaae7129bceb8ccf108a3e9bcd1bf06899a92eefb02e1a3949b9501d3fbbfa9f36f83de8fed32bbf0cd831ea3f6e1b50a8bfcf5e708f99d999308e4c1ffdb02fddf88b102f6ebaac901e585ebb7688ea5995a000501ba01da8cb303000901ba01facaf502bccdab7ef5b16ebbdd24e99f1f97af168bf916000701ba01acbd02000601ba019b1f8d220c9f06001a01ba01d501000507bd01cd02000ca329e309861eb7f8b9e8cb12a1c8a2d8ad08a6c3e19cc3068b988bc88f02e296cb89c101d4c0e09fa76fa881d3b932ccafa5f71eade996e10a8fa387cb08fc93b1c708e7b1b5ef02fedbe5ed02f7e5e7a501e5d0d6db68b0a7b55e000501d401e5b7e703000901d401fc9aa103000501d4019eed6edfe924f5a31f97af1693950e000701d401adc902000601d401af1f8d220ca306001a01d401cc010200001d020512061701052605181102050c0804011218000707cc0111bd02000cab29eb09861ecbe3f0e49312adbbf6efa508abf8aab2cb068f93fcfab702e3fdb8e69901d5cba28a8f6ff0c8dad132edacd7df1ec1ce81b90a95efab930981ffe2af08ed90a2970380d5a0e502f9dae0dd01e6e6ada368f4abed3fbe96a522fc8ecf67000801ba0104ffb8f902bccdab7ff1e56fa881258dab1f97af16a1cd17000701bb01afe102000601bb01d71f8d220cab06001a01bb01bc01000505ea01b502000caf29ef09861ed5d9cca1f712b3b5e0fae108aed2cefdcf069191f5d3cb02e4f0efd4c501d690c2ffc37094ec9e9d32fdebb0d31ecbc0b6e50a9995bcf70984f5fae308efffd8ab0381d1fea102fad59db901e7b198c76996ae895e000501bc0187ba8303000901bc018188a503000501bc01809ba16fcc8d2599af1f97af16a8e90f000701bc01b0ed02000501bc013deb1f8d220caf07001a01bc01b40102000001070081000cbd29fd09861ef8b5ccba9512c8a094a2f308b88ecf849d06988adc8bd102e884efd6df01d882f69ab97193e8cae733b7c6e7e91eee90f1bf0aa4dafb95098f93d09908fa85d5f1038586c5b302fe81f1fb01e9b790856a8db5eb65000501b801af91f903000901b80186ddff03000601b801acb370cab725c3bd1f97af16c28b0e000701b801b4d702000601b801b11f8d220cbd06001a01b8019901000604d501c12a8109861f82aba7f7f912ce99feaeaf08bae8f3cfa1069a88d4e4e502e8f8a6c58b01d8c8978fed71b88c8eb333c885c0dd1ef883a6eb0aa8818cf9099289e8cd08fcf58c85038683a2ef02fefcaed701ea81fba96aafb8875a000501bb01babdad03000901bb0188adab03000501bb0181d5ef70eec325cfc11f97af16c9a70f000701bb01b5e302000601bb01c51f8d220cc106001a01bb019101010000118702000cc72a8709861f919bf194cf12d790ddbfc908bef0aabfe7069d85c9eac302eaa5b8eacd01d9b088bffb71eec1b3e533e0e3c68b1f86eef6ed0aacfaa7cf0996bb8d9b09819c9da30387beaf890380b489e101eaf29c9f6ae2bbb164000501e201cbbebb03000901e2018ae4ad03000601e201948971a4d525e1c71f97af16d4910e000801e201b501000601e201e31f8d220cc706001a01e20186010200001104280d181303011e110206060307010101120000000d18132d070109050a010a26000a02f7010cc92a8909861f9696def3c112da8dd2c5a708c09dbce5a9069e84c6978d02eadf94a1e301d9d2d8fad57280d395cb33e982f2c51f8be891c30aaecdb0c10997f699b50982d3f8ad0387fcdde70380f1a88f01eb97d1f16af3bcbf5b000501b801d1949503000901b8018bcc8303000601b801a8e771b6db25e7c91f97af16d7df0e000701b801b7fb02000501b8013eed1f8d220cc907001901b801118302000501b8010ccd2a8d09861fa08cbab1a512e087bcd0e308c2f7e1b0ad06a082bef0a102ebd2cb908f01da97f9f08972a4f6d99733f9c1cbb91f95dac6ef0ab1f3c2a5099aecb1e90985c3aec10388f9bba30381ebe4eb01ebe2bd956b95bedb3fbe96a523dcbfc911a89dad0988f0f3058d9baf02bccdab0182d2a371dae725f3cd1f97af16defb0d8fd3069ea303b98701d9db72853f811f8d220ccd0aaf0a970983038101e701a5694d372321150f0b070503011310fb010101b500390101000100
      (by decide) ⟨761, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1327,1,true⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block24 (.nil))
      21 1882 0x100c0503182d1a0f0914050c0109010f000505bb016e0703151901190e22050c1e01010e000802830110040204041004182b0530150101010110000c059101ad28ed09861c93a7ef8a8510f1fea986830c88a3afcdb907d6dca9f78d05d0d4e3828102c7c9b8d2af01c4c5d597e966f9e9c9b72ee5f5e7991c89f9f18f09adfdfb8508a5f4e1c90892dab8a102e1fca0c302dbc8e88b01d4b0f9f560c4e5fb60000501eb0196f7a903000901eb01ccb5cf02bccdab75d7c369c4b92292ad1f97af14be9b09a7f5069ea3038da71f000601eb01e11f8d230bad06001a01eb01f5010100002102010e210114041701040e050115030d0c120000001b090e20010414140419180311050e2a000b03a601b328f309861ca298b8a6db10faf588979d0c8ed3cefea707dae3e0e7d305d3d1d887df02c8f6caf7f101c5adc6c7f767b09eeee92efed3ecc71c98e5c19109b2f795db08aaa68697089781c9bf02e3b7acdd02dd80c39501d5a19aeb60f7e9a560000501bd01a7f8b703000901bd01ceecd102bccdab7695dd69c4b922a4b31f97af14c98509aceb069ea3038ef91f000501bd0138ff1f8d230bb307001a01bd01e301000609b701bf28ff09861cbff9cae087118ce2c6b9d10c9bb48de08307e2f2cec8df05d9cbc2939b02cbd0efc2f501c6fda9a893689d89b9cd2fb08ff7a31cb6bce19509bce9cb8708b388cfb3089fcfebfb02e6adc59102dfeff9a901d781dcd761ddeff960000501e901c9fad303000901e901d3dad503000501e901929169c4b922c8bf1f97af14ded909b6d7069ea303929d17000601e901bb1f8d230bbf06001a01e901bf010100001a0801011d132c04181c090902010e0000000204010202150c7c1a08011504240b021028000b04d001c9298909861cd8dfefbac1119bd38fd6a70ca684c286e507e9d4aa84a905dec6aff28d02cdf1b8d6e301c8aabbcdd568f7e2a2cb2fd9acd5c51ccf9ae6c309c588f7c108bab08cb508a6e6b3ad02e8e5aee702e2a2918f01d8bce8f162b2f5bf60000501c001e6a79503000901c001d7e18302bccdab77f9e769c4b922e6c91f97af14f0df09bef1069ea30394fb1f000601c001ed1f8d230bc906001a01c001a301010000139f02000bcb298b09861cdddadd99b3119ed084dc850ca894ccc1df07eb81bca9eb05dfc5ac9ed702ceab948df901c8cd8c88af6989f484b12fe1cc81ff1cd494819909c6dc80b308bbeb98cf08a89e8eb702e9a3ddc502e2dfafbd01d8e29ec362c3f6cd6a000501bd01ebfcef03000901bd01d8c8d903000501bd018ec569c4b922eccb1f97af14f4ad09c0c3069ea30395c117000501bd0139f71f8d230bcb07001a01bd019e01000507d6010bcf298f09861ce7d0b8d79711a4c9eee7c10cacb4e1b7d307eddbe0f4ef05e1c3a4f7eb02cf9ecafca501c992acfde369ae97c7fd2ff28adaf31cde86b6c509ca82929708bee1b18308ab8dc4cb02eaa0bb8102e3d9ec9901d9ad89e762e5f8e961000501d301f7a8a303000a01d301988502000501d301b88169c4b922f8cf1f97af14fbc909c3e7069ea30396cd17000601d3018b1f8d230bcf06001a01d301930101000002032c1b035f10071a0e21020c12000a068a010bd1299109861ceccba6b68911a7c6e3ed9f0caec4ebf2cd07ef88f39ab105e2c2a1a4b502cfd8a6b3bb01c9b4fdb8bd69c0a9a9e32ffaaa87ad1ce2ffd19b09cbd59b8908c09cbd9d08acc59fd502eadee9df02e4978ac701d9d2bfb962f6f9f73fbe96a520fcfdfd69000901c101daffdb03000501c101ccdf69c4b922fed11f97af14ff9709c5b9069ea303979317000601c101951f8d230bd106001a01c1018d0101000001070081000bd5299509861cf6c181f3ed11adc0cdf8db0cb2e580e8c107f1e397e5b505e4c099fdc902d0cbdda1e701c9fa9eadf169e4ccedaf308ae8e0a11cecf286c709cefbaced08c392d5d108afb4d5e902ebdbc79b02e591c7a301da9daadd6398fc936b000501b70188a9b103000901b701dccf8702bccdab78f69b69c4b9238ad51f97af1586b309c8dd069ea303989f1f000601b701a91f8d230bd506001901b701138301010000000bdb299b09861d85b1cb90c311b6b7ad89f507f5eaced5fb05e7bd8f83a702d1f8efc7a901cae28fddff6a9b8292e130a3c6e5cf1cfbddd6c909d3f4c7c308c7c3fa9f08b3dbe78702ed96d3b502e6c9a2ad01db8dcbd363cbffbd62000501ce0199aabf03000901ce01df868902bccdab79b4b569d691239cdb1f97af15919d09cdd3069ea30399f11f000501ce013ac71f8d220bdb07001a01ce01f3010100003305021901141704090f1b170c12000701bf0112d502000be729a709861da392ddc9ef11c8a4ebaca907fdf9bcb78705edb6f98ee302d4d39492ad01ccb1f2be9b6b87ecddc530d582f0ab1d99b4f6cd09dde6fcef08d0a6c3bb08bcaa89c302f08cebe902e9b8d8c101dcee8dbf64b286913fbe96a521bbacdb11a89dad0988f0f304e3f48d02bccdab7ab0e96ac2b523c0e71f97af15a6f109d7bf069ea3039d9501d9db72853b831f8d220be70aaf0a970983038101e701a5694d372321150f0b070503011312d4010201b800250101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1327,1,true⟩],1369,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block25 (.nil))
      26 2249 0x10700810005000601dd011accf5c9b6b50ffaf9dfa0d30bb3a08d97a907a0cece9abd05a8fdf58af103e6b5af87e302b5c4efb3bf02a3ece984d530000601ad010184d4afdf9b06000501a7013df496a3f305006901a2012801001b01a2011697010b8f024fe6e0dca39f0add289d098601b9dcc2ebd961a4a381c72c9c8ff5891ac489c69f08ec8397b507ebb8f9b907d9a5fd9102cebdd39302c8b7a9db01c8d898a545000501d80142f2ddb71eb49399129fa58f09c79fd110000501d801cdceb96f9a936d98db60e59720a1dd1f97af13adeb08e6a506b9f902f7b701e1a1728535d11f8d1e0add2a001901d8010b8b010300000007000601dd011ae0e180b1fd1086edb3b7cb0bbbe0b7839107a68397b0c505acf9e6bd9903e9a092abdb02b7abdd909702a5c6be9a9d01bae784d6c10185b7a7f4d33c000501a1013ea2ac9ceb050069019c01280ae503001a02e801f5010b810250a2a38195f70ae528a5098661ecea88df2cbd8da6f11ad7eeb0f708f2cfbafd07f1a5aaa107df84e9b902d0b78e8b02caaca39301c9edeeed3e000505a60143a4cfcf1ecaea8112acf2e709ceaff905e2df8f02cfc7a16fed8b6dea9361adaf20b9e51f97af13bca308eced06bee102f9cf01e2c9728535f91f8d1d0ae53f001901cc010afa0103000015af02000af728b709861b8db2dc87ff10a1d1d0eb990bcef19595db07b299bc829705b5f0c5ceb303efd0b1dcc902bbb39480dd02a9b09deadf01bd9ed8e6eb639089f8f52d87a7b6fb1b84b1a0fd0981bb8aff07feb9988b07ebfa9d9302d4e8b2d902ced3b4b101ccbed1cf5cf9c88142f78abd1efdedab12a0bd850183000501e101b6c6bd02bccdab71a7d969c4b920eff71f97af13dce10d8fd306c9cb02fec501e5c3728536d31f8d250af72b001a01e101ae010200003f0917190e0a150313190414030213000c08de018128c109861ba69980e2b910b0c29a87ef0bd9c1c9bcbd07b8fb97bde105baebb3ada503f395ede9bf02bdd3dd94cb02abc0a8a5d901becbeb8cad63eae2e1f32db0c4959d1b9d8fa6ab0989dab7b90885e0d58d07f390e4c502d7a09caf02d185cc9701cdf9dde95dcecdc743b4a8eb1f9a99ed12b196e378000501f601bacceb02bccdab728faf69c4b9218e811f97af13eee70d8fd306cfcd0381a301e795728537851f8d250b812b001901f6011589010100001a08022f01181203020f071b0c01010701010101140000000c05010315030e221701160101240c2d000d09fa018f28cf09861bc8f580fad710c5accdb0810be8b292d99307c2b797c4af05c1e499e5ab03f890dbc8b102c0e7dd96e501c0be9ea7a364e9df8ebd2dea9fccb31bbfdfe18509959ff5d7088ffeaac307fd96e28b02dad4e3c102d4b2a0d901cfffd5a762000601ee018a86c51fc1f1e312c8c7cd0b000501ee01c0a2c503000501ee01a0c169c4b921b88f1f97af148889098fa7069ea303858d17000601ee01cb1f8d240b8f06001a01ee01d7010100000d0a0d1f30161f0808040a0000000e0105041b151503130202041103190f09011226000b04f5019328d309861bd2eadcb8bb10cba6b7bbbd0becd2a7cf8707c591bc8fb305c3e292bebf03f9c68d9aad02c1db94859101c183bf9cd7658e82d2892dfadea5a71bc9d296b10998c687bb0892f4c2f7088086989f02dbd1c0fd02d5acddb501d0cac0cb0188859dbd44a2c5f11fcd9d9712cf9ed973000501c601c1f1f103000501c601c9fd69c4b921c4931f97af148fa50992cb11000501c6019901000601c601df1f8d240b9306001a01c601c901000504ee01c302000b9528d509861bd7e5ca97ad10cea3acc19b0beee2b28a8107c6beceb4f505c4e18eeb8903faa0e683ab02c294efbca701c1a68fd7b165a094b3ef2e82fdd1e11bcecbb187099a9990ad0894afcf910881bdf3a902dc8fefdb02d5e9fbe301d0eff69d5ef8d8d36a000501bd01d2f2f103000901bd01c2d9c702bccdab73dedb69c4b921ca951f97af1492f309949d069ea30386df1f000601bd01e91f8d240b9506001a01bd01c201020000000b9928d909861be1dba5d59110d49d96ccd70bf382c6fff507c998f2fff905c6df87c49d02c388a6aad301c1ebb0cce565c4b7f7bb2e93bcaad51bd8bde6b3099dbfa2910897a5e7c50884ada9bd02dd8ccd9702d6e4b8bf01d1bae1c15f9adaef67000501eb01de9ea503000901eb01c4a8f303000501eb01889769c4b921d6991f97af149a8f0997c1069ea30387eb17000501eb0137fd1f8d230b9907001a01eb01b5010100001006020f0817020118151f11030d08020101120000007004010102051e0c1335011818010e2a000b0397019f28df09861bf0cbeef1e710dd93f5ddf10bf9b2e6b0e307cda0a9f0bf05c9dbfcc9fb02c4b5b8d09501c2d3a1fcf365faed9ced2eac9ab0831be7a9b6b509a2b8bce7089bd78c930888d4badb02dec7d9b102d89c93c901d2ab82b75fcdde993fbe96a51fef9fb368000901c001c6dff502bccdab74c6b169c4b921e89f1f97af14a4f9099cb7069ea30389bd1f000601c0019b1f8d230b9f06001a01c001a101010000148902000ba728e709861c84b7a5edaf10e987c9f4e90c81f3909ccb07d2d4f386c705cdd7edfca302c69ca6aced01c3dde3e7db66c3b4a4852ecd97e1eb1bfb8ea18d09a984e0af08a1c3bcfb088eb3a78302e0c194a902da918d8101d3c0d8ff6091e2d16a000501d70185f69b03000901d701c9fecd03000501d70199a969c4b92280a71f97af14b3b109a2ff069ea3038bd517000601d701c31f8d230ba706001901d701148801020000021902041307100217012d12030105011017000a01c4010bab28eb09861c8ead81ab9310ef81b480a50c8693a592bf07d5af97d1cb05cfd5e6d5b702c78fdd9b9901c4a384dd8f66e7d7e7d12eddd6badf1c8580d6b909acaaf29308a4b9d5af0891a2dd9702e1bdf1e502db8bc9dd01d48bc4a360b3e4ed3fbe96a52091a1cf11a89dad0988f0f304cbcdf902bccdab75c2e569c4b9228cab1f97af14bacd09a6a3069ea3038ce101d9db728538d71f8d230bab0aaf0a970983038101e701a5694d372321150f0b070503011313fb010101ba002b0101000100
      (by decide) ⟨684, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1327,2,true⟩],1695,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 214 0xff70200050601f30100050601e50100052101d5022201110404072948030902050202010110050fd31600051d01d30100051d01c5021105290220301605110103010c050fc3020300000fbb1800050601b30100050601ab0100050601a301000537018f021903180f01071504110402012609010c040912050f8d02160101180f0120440602080104020202010112050400000f87320005060183020100000f810700050601f30100050601e70100050601db020100000ed30218011d0f091413021817081003020e050ed102031c00430101000100
      (by decide) ⟨847, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1327,2,true⟩],1559,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block27 (.nil))
      36 249 0x11e90200050601d70100050601cf0100052101bf02480f0405181503181803050705020102100511bd1600051b01b70100051b019d0204142f010721381302040a05119b020300001195160005060189020100001185020901161519045c0812021016170c1600066d01ff0100051a01f3021a161132020f320104060c00086701f10100050601e50100053101d5021b1a050215150615330413020c0510d302050204020402010927187630020d08020101120504000010b30201000010a90201041b16012f01111706030d07050e4200051401a3020742037a010219180d0a01010c0502000010a1020100000ffd02011d00450101000100
      (by decide) ⟨779, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1327,2,true⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block28 (.nil))
      35 302 0x14a50214250f020c1e03181b020b0105060e05020000148b1800056401ff02140419010e07031602110402012808020c030701140513fd1a0005018201f902030301150630110202141d1403040e0513f7020d01021c131c1629090e08040c0504000013e7020304020a27120402541a0703300d05073900061e01c30100051e01a7020301040d0d0414042505011702250903100502000013a1190005060197020100001391020315041104160518270b021202010e05138f0203000013870209191728060101120403240d0c0513853100051f01f70100051f01d7021202030118042c151719100803010e0512d51400052301bb0201000012a702100105011a17011c14121a010201020f0701120512a502030000128b2400050601ff0201000011f502010900450101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1327,1,true⟩],1695,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 208 0xff70200050601f30100050601e50100051f01d502041a0b25110718041102041203010e050fd31400052101d30100052101c5022c16060b0d2902020316021803080a0410050fc3020300000fbb1c00050601b30100050601ab0100050601a30100052d018f0206101919022d03072207150201010e050f8d0248160d04211522110306030d0c050400000f87280005060183020100000f810700050601f30100050601e70100050601db020100000ed3021107130401171206011815031104020210050ed102031e00430101000100
      (by decide) ⟨847, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1327,1,true⟩],1559,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block30 (.nil))
      36 265 0x11e90200050601d90100050601cf0100052301bf020501180b0a0201290501010c160c02031402120511bd1800051f01b70100051f019d020a0a0418151b060f030c0a3002010e05119b0203000011951a0005060189020100001185020205030301d852080203030a1400051e01ff0100051e01f3020c080c2c0301181601010b0717100d031200065301f10100050601e50100052f01d5021a05342b0117010a070502010c0510d3020201021206181301046a180e18020710100504000010b30201000010a90219190618140411030c09072102090401104200051a01a3021102150413041904110101010414210c0301120502000010a1020100000ffd02012300450101000100
      (by decide) ⟨779, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1303component_03Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1327,1,true⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block31 (.nil))
      35 305 0x14a5020b0106080b0118021402761a28090e05020000148b1800056001ff025c2d0201110702090302050101020e0513fd140005018401f902570a250b0201020e020303010c0513f7020c070712061107121c0d2e0b1f0006730104000013e702190203011306042c11050224080d08081600061e01c30100051e01a70204021817051312043002030709030103100502000013a119000506019702010000139102104004080a0d06030331020e08010e05138f020300001387020c011305041418170130110302010101100513853500052701f70100052701d9021f010b01231911040101011814030109010702020301160512d51c00051f01bb0201000012a702130203012d2226020117041002040e0512a502030000128d2000050601ff0201000011f502010900450101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1327,1,false⟩],1329,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block26 (.cons rankEight1155Head1303component_03Block29 (.nil)))
      22 773 0x16d10200050601b702010000169b0700050601fb0100050601b302010000158d021a0306190f050418100502013009080502011205158b0203000014db02042907020108060a1104170103250b01103600051401cd021003070c2122103e020303040c0502000014c70201000014b902011d001c01010c06e70116cd020004000601fa011aaf94b6fd890fe98ca0fe9f0ba6bfceb5cd0798bfe0b9b105a3848affb503e2959a91ef24000601d60102a1a6a9a4a906000601d0010183bffbbf8706000501ca013daef5aebf05001901c50105039c010a01c00105039c010501bb0101c3ab9291050007039c018cabbb018bc3b1c308004001a7012e0ad103001a03bd01cc010ba7024f8dbda4f79b0ad12891098602b2eacae8bb01b88ce08bbd60b7b8b6e32bead3eaad1aa6b2a69b08e290e28907e2d6b09d07d0d7dad502cbc7badf02c5c7f3c701c6f7d6b95ab6b2f742a7f2931e9290fd128af0cb09bcc7955e0005029601cad99d6e9ddf6c9ec75ff8f31ffdd11f97af13989708dcb906b2dd02f49301dfa5728535951ec51f0ad12a001a03be01a60104000000060006029b011abe858099df0ff283808fb90bacefede6bb079cc797a9f705a68180859303e4a5a4cce924000601f70102a2c9c994bf06000601f10101848a95cf9106000501eb013dd1c5e99905001901e60107b8a4ceab05000a01e10102bdb6efb905000601dc01c499af9701bebac2ef018edcc2fd018c928fb513000501c8015ae9b6a1599795b956c992e142cda7e541b38fdd3fbe96a52fc9c0ff2edbafe72dacb4bf24003801a8013601001b01a80116b1010b99024fba8f80cd9d0ad72897098602b497dd8dfd01b8f4d1bbcb60ededdc952c83b1efdb1ab59df69d08e789fcdf07e787d4eb07d4feebf302cd82c6f902c6ffced101c7e7f7af0188859dbd42cda7e51ea3928b12958aed09c1f3b305e2df8f02cc93eb6edbf96cdbd160af85208fd71f97af13a38108e1af06b6ab02f5e501e0a3728535b31f8d1f0ad70aaf0a970983038101e701a5694d372321150f0b07050301130b98010301ac000b0101000100
      (by decide) ⟨664, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block34 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,false⟩],1369,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,false⟩],1329,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons hcut01 (.cons rankEight1155Head1303component_03Block10 (.cons rankEight1155Head1303component_03Block9 (.cons rankEight1155Head1303component_03Block21 (.cons rankEight1155Head1303component_03Block20 (.nil))))))
      17 122 0x15a302190204011830291d0b010b040c05159f02030000158b1900050601ed0100050601ad0100053c018b0201000013dd021b11151b040102110301021b07100e050219001c460114f50200050601d70201000014970211010428030601181601121f090107010601120502000013f5020123001b0101000100
      (by decide) ⟨664, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1321,1,true⟩],1723,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2033 0xdbb2af5098613f892818cb309888897e2dd06d2dbab84910382d887f69f01e881d1c6f979c3f3eea7379eeeeca92192c2c0ff0b869695d509e5c5ecd909d4bbbfe703a1eccef3039c93eacd01fadae2c50187b6bfcb57000501b501e8b2d303000801b50105b6cdbf04000501b5018af5f379bbb128bebb1f85a918a5bd0d8fd3069ad503bc17000c01b501bb01001a01b501dd01000502e701d102000dc52aff09861486f9fc86cd098ee5fe9aa306d7d3a9acef0384f7aa88e101e9adffd2877a9e9898d937c7f3dcd721ab929e810b8eb0dfab09ece98ca709dbd2879903a4a3848d039ec682b301f8dd9b8572cfafd53f99b7a323c4969360001101b2018bdd8d6987af28dcc509000701b2018dcd02001101b201c501001a01b201d001000606f401cd2b8709861492e6deb595099497b6c6db06dbccf4e7870386dd9297c901eab7f1a7df7ae6b5a18137e8de83af21beebcee90b94f99aa309f2d28bff09e1b0f3c103a69baed503a0bafbeb4b000601b501938cdd03001a01b501afd56987af28f4cd08000701b501949502001101b501cd01001a01b501c5010100000fbf02000dd32b8d0986149bd8a8988b09989cc0e88506dec88db2d9038889c0a2d701eb9fa6c8817b9ccb879f3881ade0b121cdced3b70b99efc6bd09f780ebe109e5d884df03a7d5cecb03a1f2d6f555000601af01c5f2c303001901af018cedcb6987af2986d309000701af01998b02000f01af01210dd303001a01af01be01000501af01b702000dd92b930986099ca1cb89af06e1c3a5feab0389b5eeade501ec86dbe8a37bd2e0edbd3899fdbdb321dcb1d8850b9ee5f2d709fbafcbc309e9ff95fd03a98feec103a3aab1ff49000501af0173f8d8a904001a01af01abc16987af2998d908000701af019e8102001101af01d901001a01af01b601000501af01af02000ddf2b99098609a0a6d5aad906e4bebec9fd038ae29cb8f301ecee9188c57c88f6d3db38b2cd9ab521eb94dcd30ba3dc9ef109ffdeaba509eea6a79b03aaca8eb703a4e28d8949000501af0174abbe8f04001901af018de9b76987af29aadf09000701af01a2f702001101af01df01001a01af01ae010200000f9902000df12bab098609acb5f48ed706edb088acf3038ee7a6da9d01efa4b0e9ab7dabb886b538fcbcb1bb2297bdeabd0bb2bfa3bf0a8ceacacb09fb9bdaf503aef8ee9903a9899ea74f000601ac01c3efc103001a01ac01a3996987af29e0f108000701ac01b1d902001101ac01f101001a01ac019801000505da010df72bb1098609b0bafeb08106f0aba0f8c5039093d4e5ab01f08be689cd7de1cdecd339958c8ebd22a6a0ef8b0bb7b5cfd90a9199aaad09ffc2ec9303b0b38e8f03aac0f9b146000501d20175f6d5a704001901d2018fe18f6987af29f2f709000701d201b6cf02001101d201f701001a01d20191010100000228021806291905180c05030c0000001b08062b062a1816011603010c22000a08b0010dfb2bb5098609b393dac69d06f2a886d5d1039186c8ecdf01f0d0def4b97e85dcb0e739a5c1a1e922b08dc7bf0bbad9ed950a948dea990a82b2a2a703b1afa3b303abbbb68d46000601b30198c3eb03001a01b3018ab36987af29fefb08000701b301b9f302001101b301fb01001a01b3018d01010000010700810f8b02000dfd2bb7098609b4c088d1ab06f3a6b9c4970391c082f0b901f0f39ba9ef7e97e3d2f139addbebbf22b583f3d90bbcabfbf30a95c88a8f0a83e9fdb103b1edae8503abf8d4bb53000501a90176a9bb8d04001901a901909f856987af2a84fd09000701a901bbc502000f01a901200dfd03001901a9010f8a02000503f901fd02000e892bc3098606f99ceadbbb039498df86d501f2c285eab37f848f9fad39defba5c322d2c9fcf50bc698d4a70a9ea5c9d30a8cb89fed03b4e1edf103aee88acf43000601a6018f86d903001901a601919af16987af2aa98909000701a601c5b102001101a6018901001a01a601fc01020000000e932bcd098606fe94e984990396b881999701f3eeb3f5c17fdeb3c9df3a888095f122eb99d9f70bceb39dfd0aa5c8e9a10a93cee79f03b798a38b03b19aa2b546000501aa0177e3db8304001a01aa01828b6987af2ac79308000701aa01cdcb02001101aa019301001a01aa01f1010100000ee502000e9f2bd9098607848b9a9bbd039990ddafb301f5bd9eb6850180cadf969b3ab99fcff52388dfe3930bd89ff6b10aaea6a8e50a9c9d89db03ba8ce2f703b489d8c901bdcca5e978c9a6cf3f99b7a357000501a4019e9adb03000d01a40192fdf76987af2aeb9f09000701a401d7b702000f01a4011f0e9f03001a01a401e4010200000edd02000ea72be10986039af6c5be9b01f6c7908bdd018192fc9ec33ada89f6cd239cb993fb0bdee8b1a90ab48fa8bd0aa1fbf68303bc858dbf03b5fed28101bea6e19b798d83d73fb7cb8951000501c901a6b7b103000d01c90193d0bf6987af2b83a709000701c901ddff02000f01c9011e0ea703001a01c901dc01020000021506290b0b0402021915030c060301010212000000010103022907051310030419060d0407060b01011430000a019c010eb72bf109860182a3b6af933b9bdec3fd23c3ebf5cb0bebf9a7990abfe1a7ed0aadb9ced303bff5e2cf03b9e8c4f101bffbceeb7a94bde73ffec4f91cdd81ed11b9e4a10983d185048da4eb02bb968d0194f5cf6987af2bb3b71f85a912cfff0beb8f069ad502e99b01d8dd71c333cd1efb1c0eb70aa90a970983038101e701a5694d372321150f0b07050301130ecb0101019200390101000100
      (by decide) ⟨861, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1321,1,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block35 (.nil))
      36 3037 0xcaf29e909861ec3f9ccf1a112a8e2c7ddc708a9e6fdd989068dcbc2c9ed02e3a2a9f38301d594ccabb56fd3f79ceb32e0aac7a51eb9e6aae30a93a28ea108ffd8b29508efffd8ab02fff2e68702fad59db901e6aba3d168d9bedf3f99b7a322f394f564000801ba0104fe95a302bb968d7fd1876fcc8d2599af1f85a916a8e917000701bb01b0ed02000501bb013deb1efb220caf07001a01bb01c501000505e601ab02000cbd29f709861ee6c1c18eb312bdc0f3ef8508b39dc0a6eb0694c0a6cfd702e6b4c08cf901d785f3a1af70d2aa8bb13399e4caff1edca2e0990a9ee0f5b30989f091cf08fa85d5f10383a5b0c502fe81f1fb01e8b083c369d081cd5e000501bb019ad5ef03000901bb0183e7d903000501bb0180e1c570cab725c3bd1f85a916c28b0d8fd312000512e401d701000601bb01b11efb220cbd06001a01bb01aa0102000011a302000cc129fb09861ef0b1bddfef12c3b7a586a908b5f69cbd870696bd8cace302e7a7b494ad01d7caec8c9b70f6b8cfc533aa99deab1ee68fb8cd0aa28592ef098ce4d1bb08fcf58c850384a1c5e902fefcaed701e8fac3bf69f1f09164000501b801a5fadb03000901b80185b68d03000601b8018ae970eec325cfc11f85a916c9a70d8fd311000512de01e301000601b801c51efb220cc106001a01b801a201000604ab01c72a8109861eff99b8da8912cca8eee99f08b9fba6deb10699b8a4f8b502e8d3e29fbb01d8b2a1acbd71acceb5e333c2e9bbad1ef4f2bd9b0aa6fbbf89099193b19d09819c9da30385dbe5df0380b489e101e9eaa3b96aa4d5f75a000501b801b6f1fd03000901b80187ebdb03000601b801c8df71a4d525e1c71f85a916d4910e000801b801b501000601b801e31efb220cc706001a01b8019701000604ac01c92a8309861f8491b782e712cfa487b4f108bba7d4e9bf069ab6d7e6fb02e98d9ca39501d8d4dde1f371bed5d7ed33cb8485831ef9e8e9b50aa8cdcde70992cdd1930982d3f8ad038699f0b10380f1a88f01ea8fc3b76ab5cd995a000501bb01bcc4b303000901bb0188d2f503000501bb0181ddb171b6db25e7c91f85a916d7df0f000701bb01b7fb02000501bb013eed1efb220cc907001a01bb019301010000118d02000ccd2a8709861f8e81b3d4a312d59ab8cc9508be80b0ffdb069cb3bdc48702ea8090aac901d999d6ccdf71e2e49c8133dbb998af1f83d5c1e90aabf1eba30995c290ff0985c3aec103879685d50381ebe4eb01eada83b36ad7bbdd64000501b901c7e99f03000901b9018aa1a903000601b90186d571dae725f3cd1f85a916defb0e000701b901b98702000601b901811efb220ccd06001a01b9018c01000604ae01d32a8d09861f9ce9aecebd12de8c82af8b08c285bba185069faed68fd902ebacbeb5d701da818bed817298fa829f33f488f5b11f92b8c6b70ab0e897bd0999f0f0e10989eabfdf0388d0a5cb0383a3bff501ebc9e3ad56000a01b901d8e002000a1199018cd6f703000601b901c4cb7290f92685d31f85a916e9e50e000701b901bad902000601b9019f1efb220cd306001901b90111810200050eac010cd52a8f09861fa1e1acf79b12e1879afadd08c3b1e9ac9306a0ad88fe9f02ebe5f8b9b101daa3c8a2b772ab81a4a933fca3bf871f97aef2d10ab2baa69b099bab90d7098ba29ae903898eb09d0383e0dea301ebef83ab57000a01bc01deb2f703000901bc018dbe9103000501bc0182d99d72a2ff268bd51f85a916edb30f00080fe0019f01000601bc01a91efb220cd506001a01bc01fd0101000010f302000cdb2a9509861fb0c9a7f1b512e9f8e4ddd308c7b6f3cdbd06a3a8a1c9f102ed92a6c4bf01db8afdc2d972e1978ac73494f39c891fa691f79f0ab7b0d2b5099fd9f0b9098fc9ac87038ac8d093038598b9ad01ecdee3a560000a0cea01efaa9903000901b9018ff3df03000601b901979372d991269ddb1f85a916f89d0e000701b901bcf102000601b901c71efb220cdb06001a01b901f20100050a85010ce52a9f09861fc9a19fbd8b12f8e0dfd7ed08ce94da858306a8a09ff2cf02efb1c8d78101dcb7abcde773bbbbb4f934bdf88cb71fbee1d4a10abfcb9c8b09a6fd90870996dff3b9038cff85ad0387cad19301ee99839b57000a01c0018bc6a703000901c00193f7e103000501c00183fead73b3af26bbe51f85a9178aa30f00070bb101bfcf02000501c0013ff91efb220ce507001a01c001e10100080bb10110c102000cf92ab309861ffad18ed4b71396b0d5cca108dbd0a6f48f06b2909cc48b02f3f08cfc8501df9087e48374f08489dd359081ed931ff0818ea50ad080afb709b5c3cfa309a58d829d0391ebefe1038caf80df01f18dc3875b000a01b601c3fec303000901b6019bffe503000501b60185cce174e7eb26f7f91f85a917aeaf0acfa1069ad503ab9918000901b601220cf903001a01b601c001000501b601b702000cff2ab90986139fa29faf9708dfd5b195b906b58bb58fdd02f59cbb879301dff7bd84a575a699effb35a8d1ca951ffee492f30ad4f6dbd109b9f2af8509a9b493bb0393a68fd7038de6dbe901f1fda38154000a01b601d4f5e503000901b6019eb5b303000601b6018ad7759dfd2789ff1f85a917b9990ad497069ad503acdf17000a01b6010cff02001a01b601b601000501b601b102000d832abd098613a598d0c6bb08e2ae8dabd506b7889aece902f68faf8ec701e0bcb5ef9175caa8b48f35b986ddc12088d0eba70ad89af98d09bce6eef109aca3c9cf0394a2a4fb038ee198c501f2c7e2fd54000a01b601e09ad103000901b601a083e703000601b601b3fb6987af2796831f85a917c0b50ad7bb069ad503ade317000b01b6018301001a01b601b001000501b601ad02000d852abf098613a893e9928d08e3dabbb6e306b886cddbaf02f6c8e992a101e0def2a4c775dcafd69935c1a1a797208dc797c10ad9ed87eb09bea18ee709addba4d90394e0afcd038f9eb6f301f2ed82fb54000905cf0124a5d6b904000901b50197d5bf03000501b50186c8cd6987af279c851f85a917c4830ad98d069ad503aea518000b01b5018501001a01b501ac01000501b5018902000d9d2ad7098613cbda909de508f3eee4bc8b06c3f3b089f702fbfaa1bed901e3fcc7a5cf77b586ef9136a3e09b9f20c8d3a9f90aedc6b8d309cfdc8def09bef7e9d1039ac9afa50394fda39b01f6ac82e36ffcdead58000501b50198c9c503000901b501a19b8703000601b501c0a56987af27e49d1f85a917efab0aece5069ad503b4bd17000b01b5019d01001a01b5018801020000108302000da12adb098613d1d0c1b58908f6c7c0d2a706c5f095e78302fced95c68d01e4c1c090bb77d995b3a536b495aecb20d2c082ad0af0ead68f09d2d0cddb09c1e79fe5039bc5c4c90395f7dff701f6f6c2df709eccf15e000501b201a39be903000901b201a2e6d303000601b201e9c96987af27f0a11f85a917f6c70af089069ad503b5c117000b01b201a101001901b2011082020005049f010da32add098613d4cbda80db08f7f3eeddb506c6eec8d5c902fda6cfc9e701e4e3fcc5f177eb9cd5af36bcaff8a120d7b6aec70af2bce4ed09d48aedd109c39efaef039c83cf9b0396b4fea501f79be2dd70afc49355000501b301a8c4fb03000901b301a3ccb903000501b30188fe9b6987af27f6a31f85a917fa950af1db069ad503b68318000b01b301a301001a01b301ff01010000000dad2ae7098613e3b3d4faf508fed1d594fb06cbe6c6fea702ffc5f1dca901e690aad0ff78c5c0ffe136e5b4e8cf20f0868bc90afad7aec309dbae8d9f09cab5c2a1039eba84b50398e7968b01f8d682d357000a01ba01c392d503000901ba01b0fb8903000501ba0189e5b578bd872894ad1f85a9188c9b0f000701ba01b8cd02000b01ba01ad01001a01ba01f101010000010700810fe102000db92af3098613f596e8c0e10986dbe9d7cf06d1dcf895cb03829ecdf2c501e7df9591c379b1eccc9d3796d4a2d3218dcc94e50b84c486f709e48bcce309d383e4dd03a1aec4a1039bd6cc9f01fab5c2c70187b6bfcb3f99b7a323e389c1119e9adb0983d18505b5e6a502bb968d018ae1a179a9ab28b8b91f85a918a1ef0d8fd3069ad503bbd901d8dd71c333cd1efb210db90aa90a970983038101e701a5694d372321150f0b07050301130fe0010201bd00450101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1321,1,true⟩],1487,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block36 (.nil))
      28 2425 0x3153b11012f010f050202010c0d000b04e601cf298909861cd6fa9dce81119ac9abaee70ca5a28cd8a507e995d9c3e905de98b98fcd02cddcc8c1a301c89df8a79568f19ab98b2fd6aef7851ccdb5e18309c4bccb8108b9ecb5f508ab8dc4cb02e8cee7a702e3d9ec9901d8afa4b162ace1ff60000501d801e4a0d503000901d801d7bbc302bb968d77f2a76987af22f8cf1f85a914fbc909c3e7069ad50396cd1f000601d8018b1efb230bcf06001a01d801a7010100003215031c0e0501161a020d040101030110160007038f0113a302000bd1298b09861cdbf29bf6df119dc4c3fab90ca7b0f9d7bb07eac287cef705df96ebfe9302ce9682c4fd01c8c0b4dccb6983a1db952fdec9c0db1cd2ac8d9d09c68ed9df08bba6d5eb08acc59fd502e98cf1f902e4978ac701d8d4c4af62bdd9a165000501bd01e9f38b03000901bd01d8a2dd03000501bd0186f96987af22fed11f85a914ff9709c5b9069ad503979317000601bd01951efb230bd106001a01bd01a2010006068201d5298f09861ce5e298c89b11a3baf591dd0cabced3d5e707ed9ae3e59305e193d1db9f02cf88f6ccb101c985adc7b769a7b09fa92feefed4871cdc98e5d109c9b2f79b08be9b95d708afb4d5e902ea89879d02e591c7a301d99f84ab62dfc7e53f99b7a320f597f768000901d101d9f19103000501d101b09d699fff238ad51f85a91586b309c8dd069ad503989f17000601d101a91efb230bd506001a01d1019701010000020b4c0602012e1104060a10000a109d010bdb299509861cf4ca93c2b511acacbef4d30cb1fb9ad3a907f19fee86bd05e48eeaa6f102d0b5a4d7bf01c9ece2e7d969ddc685c73087ceb1891ceafbea9f09cea9a3b508c2c9f5b908b3dbe78702ebc3a79302e6c9a2ad01da8ee4a56392adcb61000501ba01868f9903000901ba01dca6df02bb968d78ee9369d691239cdb1f85a915919d09cd1800050ed90199f102000501ba013ac71efb230bdb07001901ba0113870101000012e902000be729a109861d929a89b6e911be8fd2babf07f9aa82c99105ea859bbe9502d38e80eddb01cbbbcda89d6ac9f1d28330b8edeb8d1d88c1f3bb09d895fbe908cba7b4fd08bcaa89c302eeb7e6ff02e9b8d8c101dbeea49963f7f99765000501ba01a7fddd03000901ba01e191fb02bb968d79e9ff6ac2b523c0e71f85a915a6f109d7bf069ad5039d951f000601ba01831efb220be706001a01ba01e80102000012cb02000bf329ad09861dafe9ffab9d11cff2e680ab0881b4978be505effbccd5b902d5e6dd83f701cd8ab7e8e16bb69d9ebf30ea8da5911da687fcd709e282d49d08d484f4c108c4f8abff02f1aca6eb02eca88ed501ddcde48d64ddc4e364000501b701c9eca103000901b701e5fd9702bb968d7ae5eb6baed923e4f31f85a915bcc509e1ab069ad503a0b91f000601b701bf1efb220bf306001a01b701ca0100050aae010bfb29b509861dc3c9f8ce9511dbdfc8aef30886e5cfb89d05f3f5988fd102d7ccc592df01ce94a9beb96bfebaa6e7318af7cbe91db9e1adbf09e8cb8f9508d9edf49908cad798a702f3a4d1b302ee9d888d01dee2e48565a1a1eb3f99b7a321e0b5f963000901bb01e999ff02bb968d7bb8b36bf6f123fcfb1f85a915cafd09e7f3069ad503a2d11f000501bb013be71efb220bfb07001a01bb01b7010103000804c8018729c109861de199eec2c911edc2dbf4df088eefe3faf105f9ebc9a6f502daa5a1a8fb01cfe393fefd6ceae5f3a331bc9785ed1dd7a7b6db09f2b7e7c908e2cbb3dd08d3a5bae302f699919f02f18cbea101e0c2a3f96686edb75a000501b70182a4bd03000901b701ee859b03000501b701b49f6ce39524a1871f85a915e0d109f1df069ad503a5f517000601b701a31efb220c8706001a01b7019b01000508f3010c8d29c709861df081e9bce311f6b4a5d7d50892f4ee9c9b05fce6e1f2c702dbd1cfb48901d0cac99f9f6da0fbd9c131d4e6e2ef1de68abba909f7ae93e308e6fa93bf08d7cccc8102f7d3b19502f2c499ab01e1b283f366b9d39d5b000501d601939bdf03000901d601f0bae902bb968d7cf2956d99a724b38d1f85a915ebbb09f6d5069ad503a7c71f000601d601c11efb220c8d06001a01d6018d0101000004150316031302020118180203070b021000000019000701c00100128502000c9129cb09861df9f1e68e9f11fcaad6eef90895cdcab2b705fee3c7cfd302dcc4c3bbbd01d18fc28a8b6dc58a9dd531e59bf69b1deff793dd09fad2b19f08e9eed3ab08dabc829502f8cfc6b902f3bed68701e1fcc3ef66dbc1e160000501bb019ec0cb03000901bb01f2899d03000501bb019bb96dbdb324bf911f85a915f2d709f9f9069ad503a8d317000601bb01d51efb220c9106001901bb0112840102000001070081000c9729d109861e88d9e188b912859ca0d1ef0899d2d4d3e10681dee09ba502ddf0f1c6cb01d1f6f7aaad6dfba083f331fdebd39d1dfeda98ab09ffc8ddb908ee9db38d08dee393b302fa89e6af02f4f6b19101e2eca3e9678ea7c766000501ba01afb7ed03000901ba01f4beeb02bb968d7dd9af6df3c524d1971f85a915fdc109feef069ad503aaa51f000501ba013cf31efb220c9707001a01ba01f70101000011e702000c9f29d909861e9cb9daabb11291898380b7089f848d80990685d8abd5bd02dfd6d9d5b301d380e980856ec3bd8c9b329ed5f9f51e92b3c9930a869198b108f486b2e508e4c1ffdb02fc8290f702f6ebaac901e481a3e167d284cf64000501ba01c681c503000901ba01f7dbd303000501ba01abf76ebbdd24e99f1f85a9168bf90a85b7069ad503acbd17000601ba019b1efb220c9f06001a01ba01e60102000011df02000ca329dd09861ea6a9d6fced1296ffb497db08a1dce996b50687d591b2c902e0c9cddce701d3c5e1eaf16ee7cbd0af32af8b8da11e9ca0a1c70a89b5b5ed08f6faf2d108e7b1b5ef02fcfea69b02f7e5e7a501e4cbe3dd67f3f39364000501b701d1a6b103000901b701f9aa8702bb968d7ed59b6edfe924f5a31f85a91693950a88db069ad503adc91f000601b701af1efb220ca306001a01b701de01020000000cab29e509861eba89d09fe512a2ec96c6a308a78ea1c2ed068bcedcece102e2afb5ebcf01d4cfd3c0c96fafe8d8d732cff5b3f91eaff9d2af0a8ffdf0e508fce3f2a908ed90a29702fef6d0e302f9dae0dd01e5e0e3d568b7d09b3f99b7a322e7f089119e9adb0983d18504fcc6ef02bb968d7fa7e36fa881258dab1f85a916a1cd0d8fd3069ad503afe101d8dd71c33dd71efb220cab0aa90a970983038101e701a5694d372321150f0b070503011311cd010101ba00350101000100
      (by decide) ⟨743, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1321,1,true⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block37 (.nil))
      21 2053 0xe06030113040110161d021b180c010701020101140000000302180f080103080a035a31320426000806e701150103012f190e050202131a030f05061011000a119c010b9328cd09861bc2ead087fd10c1d9c9d1cb0be5e4c6f19107c0e2f2f6c505c0c8c39b9903f7a1c2a5db02c0a0fbd29701c093e3e4c164d3c0badf2de091d4f11bb9d7b2f709939d90fd088e98f8a1088086989f02da88a88b02d5acddb501cfd1e4ed5eb0e88367000501c601baf88103000901c601bfa3b703000501c601878b6987af21c4931f85a9148fa50992cb11000501c6019901000601c601df1efb240b9306001a01c601e10101000014db02000b9528cf09861bc7e2ceb0db10c4d4e29d9d0be7f3b3f0a707c28fa181d305c1c6f689df03f7fbe6d08d02c0dab5d5f101c0b6a099f764e5c7dce92de8ac9ec71bbecddf910994ef9fdb088fd398970881bdf3a902dac6b2dd02d5e9fbe301cff784eb5ec1dfa570000501c601c0cab703000901c601c08ad103000501c6019bdd6987af21ca951f85a91492f309949d069ad50386df17000601c601e91efb240b9506001a01c601da0102000014cd02000b9928d309861bd1d2cb829710cacb93b4c10bec918deed307c4e7fd97ef05c3c3dbe6eb03f9b0afa4f102c1cda9dda501c0fb9984e36589d6a0fd2df8e1b1f31bc8bab7c5099893bd970892c7d8830884ada9bd02dbc2c88102d6e4b8bf01d0c1c4e75ee3cde970000501d801cbefa303000901d801c1d98502bb968d73c5816987af21d6991f85a9149a8f0997c1069ad50387eb1f000501d80137fd1efb240b9907001a01d801cc0102000015011a185a140602020e061f0d0303031016000801e801b902000b9f28d909861be0bac5fcb110d3bcdd97b70bf2bdd4ec9507c8ed87b99905c6bef4b2bd02c2f9d7e8b301c1e2cea58565bfec879b2e91b18ef51bd79dbc93099d89e9b10896f6b7e50888d4badb02dcfce7f702d89c93c901d1b1a4e15f96b3cf64000501e801dce6c503000901e801c48ed303000501e80182f76987af21e89f1f85a914a4f9099cb7069ad50389bd17000601e8019b1efb230b9f06001a01e8010509b101050115501412090f06010a000601e8010102183016021d100110070102010e000011000801d2019f02000ba728e109861bf49abf9fa910dfa9bfc5ff0bfaf988e8ed07ce9ebfe5d105cab8bfecd502c4dfbff79b01c2ecbffadd6688898fc32eb29bb5cd1beaf6ecfb09a3d2a4a9089cdfb7bd088eb3a78302def592bf02da918d8101d2c6a4d95fda90d764000501d201f3b09d03000901d201c7abbb03000501d201d5bf6987af2280a71f85a914b3b109a2ff069ad5038bd517000601d201c31efb230ba706001a01d2019e010200001805240e130a2b0215020a10000708f901149302000bab28e509861bfe8abbf0e510e59ff0dda30bff96e2e79907d0f79bfbed05ccb5a5c9e102c5d2b3fecf01c3b1b8e5c966ac97d3d72ec2d0c8f91bf4e3c5af09a6f6c1e5089fd3f7a90891a2dd9702dff1a7e302db8bc9dd01d390e4d55ffbff9b3f99b7a31ffed5896d000901bd01c8f9ef02bb968d74fee36987af228cab1f85a914bacd09a6a3069ad5038ce11f000601bd01d71efb230bab06001a01bd019201000605f701ad28e709861c8382ba99c310e89b89a8f50c81a5cfe6af07d2a3ca86fb05cdb3d8b8a702c68bee82a901c3d3f59aff66be9ef5e12ecaeb92cf1bf9d9f1c909a8c8d0c308a18e979f0892dab8a102e0afb2b502dbc8e88b01d3b684d3608cf6bd60000501bd0184a7bf03000901bd01c9e18903000501bd0193b56987af2292ad1f85a914be9b09a7f5069ad5038da717000601bd01e11efb230bad06001901bd01148b02000601bd01b328ed09861c91eab593dd10f18cd38beb0c87d296e3f107d6a8d4a8a505d0aef183f902c7b89c8db701c4bbaabba166f4b4dbff2ee3baefd11c88bcf69709adbefcdd08a5bcf781089781c9bf02e1e9d2ab02dd80c39501d4a5e4cd60bfdca360000501bd01959ee103000901bd01cc96d702bb968d75d1ab6987af22a4b31f85a914c98509aceb069ad5038ef91f000501bd0138ff1efb230bb307001a01bd01f901000504ba010bbf28f909861cafbaab88911182efe6d1d70c94aba4def507deb2e8eaf905d6a5a29b9d02ca90f8a3d301c68a94fbe567e0e0a8bb2f94daa9d51ca682ffb309b7abd59108ae9ab6c5089fcfebfb02e4de929702dfeff9a901d685a4c161a5a7ef61000501c001b78da503000901c001d181f302bb968d76cd976987af22c8bf1f85a914ded909b6d7069ad503929d1f000601c001bb1efb230bbf06001a01c001d50101000013b902000bc9298309861cc892a2d3e71191d7e1cbf10c9ef5c5dae307e590cfa2bf05db9da0c3fb02ccb09ab69501c7b6c386f368bb84d2ed2fbddf9a831cbed2dcb509bfc69ee708b5bdd69308a6e6b3ad02e794c7b102e2a2918f01d7bfc4b761f9fc996a000501bd01d3a9b303000a01bd0185f502000501bd01b4b16987af22e6c91f85a914f0df09bef1069ad50394fb17000601bd01ed1efb230bc906001a01bd01b801020000000bcb298509861ccd8aa0fcc51194d2fa97c30ca184b2d9f907e6bcfdadcd05dc9bd3b2c102cce9d4b9ef01c7d8ffbca968cd8bf4f72fc5f9e3d91cc3c988cf09c198adc508b6f7f68908a89e8eb702e7d2d28302e2dfafbd01d7e4e4b5628af3bb3f99b7a320d8fbe9119e9adb0983d18504d5ed8f02bb968d77c9836987af22eccb1f85a914f4ad09c0c3069ad50395c101d8dd71c339f71efb230bcb0aa90a970983038101e701a5694d372321150f0b070503011313b3010101c000290101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1321,2,true⟩],1699,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 188 0x10830200050601f30100051f01e302262213020102131904020a0308020e050fe1020300000fe11a00050601d30100050601c90100050601c10100050601b90100050601b101000506019b010005060193020100000f8f021a0a300f0913050a0e1403010309030a18000549010f8d0208061306041d0f11072e010115040e050f8b020300000eff1b00050601f30100050601e70100050601df020100000ecd020d020201012906021068130401300d0c1005021b00430101000100
      (by decide) ⟨849, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1303component_03Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1321,2,true⟩],1567,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block39 (.nil))
      36 143 0x11e90200050601e10100050601d10100050601c90100050601ad0100050601a501000506019901000506019701000506018f0100050601830201000011810700050601f50100050601e50100052301c30213041b18210804030e08021102100a020101120510c10203000010b91e00050601b30100050601af01000506018b02010000108502010900450101000100
      (by decide) ⟨783, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1321,2,true⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block40 (.nil))
      35 287 0x14a3021d04025b0311051c011404010c0514a102100a13030209271502011726010502041005149f0205000014950206011602181415012d09020c0a010e05149302030000148f4700050601fd0100050601d90100050601bd0100050601b70100053c01ab02060e011603022e3218020a0203010601100513a91600051b01a50223141603040412021810011f03090c01100513a302030000139b02010000138b02040d0105153441071101030102010e0513893500052901eb0100050601cd0100050601bb0100051d019f02080c1b09012d01010d3302080c05129d0203000012910201000012870210071106021804140908062a070c010a0101120512850203000011fb02030312080240172115040a0511f902034c00450101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1321,2,false⟩],1323,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block41 (.nil))
      25 198 0x18990200050601ed0100051f01d3026a04041e11070e080a000542010b0e0516d10203000016b70201000016950211300402010e0916022e030d06020301100516910203000015cd0201000015a73200054f01f3026e030401021818180e09010e0a1501020d010704140502000014e502142a05170215020112050f0a02100601100514e3022603020d101106150417012f010d0b01100504000014df4a00050601d10201000014bd0204063018110417040421050303010e0514b902031c002f0101000100
      (by decide) ⟨661, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1321,1,true⟩],1699,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 186 0x10830200050601f30100051f01e30206040804083011110e18021006010e050fe1020300000fe11a00050601d30100050601c90100050601c10100050601b90100050601b101000506019b010005060193020100000f8f020118173c01180413040909040c050200000f8d02280d2a0401010b0d1403030e08010e050f8b020300000eff3400050601f30100050601e70100050601df020100000ecd021405060510040c24181326040301030201021205021d00430101000100
      (by decide) ⟨849, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1321,1,true⟩],1567,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block43 (.nil))
      36 143 0x11e90200050601e10100050601d10100050601c90100050601ad0100050601a501000506019b01000506019701000506018f0100050601830201000011810700050601f50100050601e50100052301c302040d0303124a022e0301010b050102020301120510c10203000010b91e00050601b30100050601af01000506018b02010000108502010900450101000100
      (by decide) ⟨783, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1321,1,true⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block44 (.nil))
      35 322 0x14a3021103160611072d250e0a0b0201010e0514a1020b01310112100701052f010109010e011005149f0205000014970220040e041a0f540805090a05149302030000148f4500050601fd0100050601d90100050601bd0100050601b70100054001ab0202020101011701111d02720501120618020e0504140513a91a00051b01a5021b052331051e01180305020a02010101100513a302030000139b02010000138b02030403020101150318780a0d0123091a0201120513893900052b01eb0100050601cd0100050601bb0100051f019f02110106111d02180c20100c0c0c010e05129d020300001291020100001289020d0b1306111f181c1201110203040e051287020b08021b0d07040c0c760230090e0101100512850205000011fb020101040202020d0804110718482f013011030401140511f902036900450101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1321,1,false⟩],1323,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block42 (.cons rankEight1155Head1303component_03Block38 (.nil)))
      22 2123 0x1893020004000601db0119cbfba493a10fadc9fc8bc70afbfdfd9ac512000c01c90103d3ffa9de9706000601c3010298e5ffb8c106000601bd017fd1a2d3ef05000501b8013bc887d1e705006801b3012801001b01b3011892010c8d024ce3f1ecb9e30aaf27e9098606fdb8f2cb89058f98d483ed02a9e8a6998301b2d896f5b55dccd592eb2ac5e0f1a519c3ba90e308c193b0a107c5b8bc9507b8a4ceab02c1e8948702bdb6efb901c18ba5d157e29cdf40aeb79b1da0def511c6ec930998f5cd0496fba302c0fd956aff8769c4b95dc68d1f97af1f85a912dae908c0c7069ea302eaed01d9db6ffd33eb1ec5210aaf019a001901da010c89020005038101e9020003000601dc011a9ff387c7df0fdff89e91b90b9ffaba8cbb0794ab8287f7059ffdb4db9303dffe93aee924000601b801029ffef282bf06000601b2010182f3ee819106000501ac013d8bb3ab9905006801a701280ad103001a03e901e8010bbf024edfd996d79d0ad1288b098602b1b980d7fd01b7a29a81cb5fffd0d6952bd1a4d5db1a9796809d08dd87aadf07de96daeb07d0d7dad502ca87c8f902c5c7f3c701c684c5af5a8288a14281c1e51e80d88b1280b4ed09b789b35e000502c201c999eb6dddf96c9ec75ff8f31ffdd11f85a913989708dcb906b2dd02f49301dfa571c335951efb1f0ad12a001a03ea01b401040000162e0315021505180e0a051102010e14000a0e84010602af011aaedb82c1f90fe8e9e7f4af0ba6a78189fd0798b08ca9a105a2f8cda6e503e28d80adff240006028b0102a1a1b3b5990600060285010183bddd989706000501ff013dadefe0cf05001901fa010503d2010a01f5010503d2010601f001c499af9704000703d20189f68b018c928fb508000603d201b4ee87599795b907000503d201a6e1e341b38fdd07000503d201adfcd92edbafe72d9295991e91cfad1ddd87931cdd81ed1cb597cf1c83cff11b8af38f23003401a8013b0ad703001a03b601cd010ba7024f8c9187c5eb0ad72891098602b2e5aee38b01b889cfa1ed60b5e6bcb32be9f4b2dd1aa5f984eb08e1fdd6f907e2c5bacd07d4feebf302cbc1e8ef02c6ffced101c6f4a5a94a000603cf01a6e1e31e91cfad128ac99b09bcb2c50f0005028e01cad3cd6e9bef6cdbd160af85208fd71f85a913a38108e1af06b6ab02f5e501e0a371c335b31efb1f0ad72a001a03cf01a6010300000006000602ac011abdc2fdbc930ff1dbb1d7a50bacd3c887bf079cb596cacb05a5f3e5f2b703e49bedad9524000602880102a2c3f4e7f3060006028201018487ccaf9d06000501fc013dd0ac968505001901f70107b3fdbd8d05000a01f20102bbff94af05000601ed01c587cc9d01bdcca5e9018ed9df99018ce0eda713000501d9015ae7d3ed59c9a2d3569785c742cc81e141d7eedf3f99b7a32fc8cab31c003801c101340add03001a03b401b301250404021109060113020407100d0302010202020202010101011a054fb8c8f8b4b90add2897098602b491dcee9901b8f184c28f60ebfca2d12c82c48fdf1ab4dc89b908e6f4839307e6f49aaf07d9a5fd9102ccfc88e502c8b7a9db01c7e485a363000601f301cc81e11ea2c6cf1294ddc909c1dbd70f000501f301cc8daf6ed9e56d98db60e59720a1dd1f85a913adeb08e6a506b9f902f7b701e1a171c335d11efb1f0add2a001a0395019901030000062f020d2014070313120b010c12000506cd01010700810000169102000a000601dd011ad1a2f6df8b0ffdc89485ed0bb58efc849707a1e6cef78305a9edb1accf03e784fed6dd02b5f7c4fd8102a49ccc80eb30000601ad010184ea8ba3a506000501a7013dfea7b2cd05006901a2012801001b01a2011690010b8f024ff3e8e49da10ae5289f098601b9faf697e761b499aaf92ca3aeb6b71ac8b5baa108edbcbe8b07ecdd9a8707df84e9b902cef4b3ad02caaca39301c8f9859b0187b6bfcb42fdd7891eb990a712a2a3b109c8e7ef05dfb3c902ce85876facad6dea9361adaf20b9e51f85a913bca308eced06bee102f9cf01e2c971c335f91efb1e0ae50189001901d2010b880104000015c902000af728b109861afddae7cdd910989cf1aecf0bc894d0fcdd07adf5eddb8105b2defb8fc503edb1c5d49f02b9fccf9eab02a8849098f901bcb195f8cd0186c7d8e8b762d6daddd32ced9dcdbd1af4dec88b08fc9fc2d907f9e9b9ad07ebfa9d9302d3a3938f02ced3b4b101cbc8a5895cc3e2a742f78abd1eebf68d12a0bd850189000501cc01b3fecb02bb968d70e68f6987af20eff71f85a913dce10d8fd306c9cb02fec501e5c371c336d31efb260af72b001a01cc01c80102000015a302000b8128bb09861b96b2df99af10a784eca8e90bd2def1f8cb07b4d3d492c705b7d6f9b8a303f0f4fba89902bc9bf1b0ed02aa92fd988f01bdddc483db63b0ff88852d96a2bdeb1b8daea58d0984ba8caf08818cd8fb07f390e4c502d5d9c8a902d185cc9701cd82c4ff5d98b6d143b4a8eb1f88929b12b196e30182000501f301b882cd02bb968d71cda96987af218e811f85a913eee70983e9069ad50381a31f000601f301851efb250b8106001901f30115a20102000023030a1305182b03010118180d0103040202120000001a220e01090315150219180312020101102d000a01ca010b8f28c909861bb8fad3b6c110bbe398baa70be1c6ecf2e507be8a96e0a905becbddbe8d03f5ecf9d0f702bfae87cae301bfceeaf9d564afb1f6cb2dcfdcc1c51bafeadac3098ff8f3c1088ba4b8b507fd96e28b02d98c92e702d4b2a0d901cf87a4f15e8ef9bf3f99b7a31fafd395119e9adb0983d18504bdd58302bb968d72dde76987af21b88f1f85a9148889098fa7069ad503858d01d8dd71c337cb1efb240b8f0aa90a970983038101e701a5694d372321150f0b070503011314ef010101c000230101000100
      (by decide) ⟨661, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,false⟩,⟨1321,1,false⟩],1323,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block46 (.cons rankEight1155Head1303component_03Block45 (.nil)))
      26 200 0x18990200050601ed0100052101d3020b081707120e210403111d020a060702100516d10203000016b9020100001695020601121e2207050113040217050508010601120516910203000015cd0201000015a74500054901f302140b01114d1701021a07080403010e0502000014e502120b010212060b0b171a191a0f080e0514e3021601022e14100d0111051a02070106010701120504000014df4400050601d10201000014bd020a0c1802110729042c040309010803010201120514b902032000310101000100
      (by decide) ⟨661, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1303component_03Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1319,1,true⟩],1725,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 1925 0xfd502000dc52afd0986148388c1d0c3098d83efa4cd06d6adc0c5c10384abfab6ef01e980e387a97a86c089f737bd91bed921a4d7a5cf0b8c9d8cc509eaf4e18909dbd2879903a3d1cb83039ec682b350000601b501b994bb3f8d97cd23c496930b001101b5018bc28368f38128dcc509000701b5018dcd02001101b501c501001a01b501d4010200000fcb02000dcd2b850986148ef2fe86fb0992b4a2839506daa6aa82a9038691b6818701ea8aba80d17acecf92cf37ddf5b78121b8acede70b92e4a4cd09f0dcd0b109e1b0f3c103a5c9c5bb03a0bafbeb55000501b90172fce4b304001a01b90194bb68f38128f4cd08000701b901949502001101b901cd01001a01b901ca0100080e82010fc302000dd32b8b09861497e2ebafe50996b8c88a8b06dda0f98ff70387bdc2d8d901eaf1db9bcf7b84dab99137f6c0b19f21c78d83f90b97d9d6d309f58ac3ef09e5d884df03a783c1a503a1f2d6f550000601c701afc0ad03001901c7018cd2a568f3812986d309000701c701998b02000f01c701210dd303001a01c701c20102000020011a1801180f040301060b08131d01101600070383010fbb02000dd92b910986099abcee918106e09bc89dc50388e9cfb0ab01ebd8fcb6cd7bbae5dfd3388f8babbd21d5ed9a8b0b9ccf88d909f9b8b7ad09e9ff95fd03a8bdbd8f03a3aab1ff4a000501ac0173e29ca704001a01ac01908f68f3812998d908000701ac019e8102001101ac01d901001a01ac01ba01000604b101df2b970986099ec19497f706e39697ab93038a95dc87fd01ecc09dd1cb7bf0f1869538a7d6a5db21e4cdb09d0ba1c4badf09fde6aaeb09eea6a79b03a9f7b8f903a4e28d8945000501d6017494f8a104001901d6018dcdf968f38129aadf09000701d601a2f702001101d601df01001a01d601b30101000002030e021a3501181602110403120005120119292e021e12010303060a0101010e0f000a0b8a010df12ba9098609aace86acd906ec8684d3fd038e9a828ef301eef681a2c57d9392f9db38f1b794b52290edf2d30bb0a4d0f10a8af085a509fb9bdaf503aea5acb703a9899ea746000601af01ad8c8f03001a01af0187b768f38129e0f108000701af01b1d902001101af01f101001a01af019d01000502db019702000df72baf098609aed2acb3cf06ef80d3e1cb038fc68ee6c501efdda2bdc37dc99ea09d398a828ed3229fce88e50bb59a82f70a8f9df8e309ffc2ec9303afdfa8a103aac0f9b149000501ac0175dfe88904001a01ac01c5a168f38129f2f708000701ac01b6cf02001101ac01f701001a01ac019601000502db010dfb2bb3098609b1aac5e2f306f0fd88bfff0390b8eccbd101f0a28dfa977deda5e4c9399ab48ae722a9b8ecf10bb8bdcefb0a9291f0b70a82b2a2a703b0dba5bd03abbbb68d46000601af0181d08503001901af018feebd68f38129fefb09000701af01b9f302001101af01fb01001a01af0191010100000f8f02000dfd2bb5098609b2d6d2bac506f1fba2ef990390f29bbe9701f0c4c3d8c17dffa9c6df39a2cd88f122aeae9ef70bba8fb4fd0a93cbeca10a83e9fdb103b199a48b03abf8d4bb4f000601a60192c48303001a01a601838b68f3812a84fd08000701a601bbc502000f01a601200dfd03001a01a6018e01020000000e892bc1098606f7f0c18ab50393cab4edbb01f293868ebd7eebc093e339d3e2fdad22cbeecb9b0bc3fa99890a9ca7d39d0a8cb89fed03b48d9bdf03aee88acf46000501a60176f7fbf704001901a60190fedf68f3812aa98909000701a601c5b102001101a6018901001901a6010f8102000505c9010e932bcb098606fce7c4f6b70395e99faa9901f3bf92e68f7fc5d2fed139fcdff3df22e4b9c5b90bcc9397930aa3c9beaf0a93cee79f03b6c394e503b19aa2b540000501aa0177ccbfed04001901aa0191e5e568f3812ac79309000701aa01cdcb02001101aa019301001a01aa01f5010100000ee902000e9f2bd709860782dce391d30398c1b8d9bd01f58dd59c8b0180b1e9cbd53aadf5e89b2381f9f1dd0bd5fdfb9f0aaca5a5ab0a9c9d89db03b9b78cb903b489d8c901bda7c6e778b1f7e13f8d97cd57000501a8019aef9503000d01a80192e1b968f3812aeb9f09000701a801d7b702000f01a8011f0e9f03001a01a801e801020000010700810ee102000ea72bdf0986039aa6f4a3d501f697ac95b30180f9f8d4ad3aced9e0c32395cfb9f50bdcc593a70ab28d94d30aa1fbf68303bbaf86f103b5fed28101be81f0d578f5c7d93faba5c755000501d101a38a9f03000d01d10193b3f168f3812b83a709000501d101b10bddff0699bb07000501d101b301000601d1011e0ea703001a01d101e0010200001d022c0201010401181303011f0908010501120114000000190a13130401170113030101181601010c0406031432000a01a2010eb72bef098601f8aada888301828a96e5dd3b90a1d19323bcfacaa50be9d3c3b70abddcf3a30aadb9ced303bf9efbe103b9e8c4f101bfd6b58579fce7c93ff291d71cd7b9a311b6b3af0981f18b048cbf8502bad9830194d8e168f3812bb3b71effa712ccf30beb8f0699d102e8d501d8b971ad33c31ef51d0eb70aa70a970983038101e701a5694d372321150f0b07050301130ecf0101019800370101000100
      (by decide) ⟨862, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1319,1,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block48 (.nil))
      33 2880 0x11a902000cc129f909861eeab3c582c112bfebdccea708b4a5aa8ca90695a3f49a8d02e6e1e3aee301d7a188b5d570e0c7bacb33a0a0bdc51ee093bec30aa086bfc1098b82f4b508fcf58c850383d6a6e702fefcaed701e8cdb0f169ddadbf5f000501bb019f8f9503000901bb0184b98303000501bb0180f1e770eec325cfc11effa716c9a70d8fd312000512f001e301000601bb01c51ef5220cc106001a01bb01a801000501bb019d02000cc729ff09861ef998d0c6c712c8dbc9f79108b8a9d0939f06989ec3a7db02e88df086b501d888a9d0d37196d2e18d33b8ebb7e31eeef3d4d50aa4fbf1c7098fb0e7f309819c9da3038590a2d10380b489e101e9bcfb976a9089b95e000501bb01b0839303000901bb0186ee9503000601bb01afd171a4d525e1c71effa716d4910e000801bb01b501000601bb01e31ef5220cc706001a01bb019c01020000119902000cc92a8109861efe8fd4b2c912cbd69984df08b9d5dceaf106999cddd6f502e8c79ef8fb01d8aadfaefd71a8d6c3a333c184b5ed1ef3e986db0aa6cdd7c90990eae3dd0982d3f8ad0385cea19f0380f1a88f01e9e293f96aa0fdb764000501b801b5d4bd03000901b80187d59b03000601b801c49f71b6db25e7c91effa716d7df0e000701b801b7fb02000501b8013eed1ef5220cc907001a01b8019801000607c001cd2a8509861f87fddc8acd12d1cbb79ffb08bcadf69a95069b9992b5a902e9b9fcde8701d8efcaebd171ccde87cf33d1b6b2811efdd3eae70aa9f1a3cd0993dedbb10985c3aec10386ca9ebb0381ebe4eb01eaacc5bd6ac2e5b35a000501bc01c0f79103000901bc0189a3a703000501bc0181edbb71dae725f3cd1effa716defb0f000701bc01b98702000601bc01811ef5220ccd06001a01bc019101010000118702000cd32a8b09861f96e2e7ced312dabba4c8e508c0b29ca18b069e93e1c2f702eae689b5d901d9d6ec86cf7282e9ae9133ea81ac9f1f8cb480f90aaee6d5d309988cceef0989eabfdf0388849aa50383a3bff501eb9c8fe360000a01d401d1eb02000a11ac018bd8b903000601d401aba57290f92685d31effa716e9e50e000701d401bad902000601d4019f1ef5220cd306001a01d401860100050ebf01040604020108461206551d024e060d1010000712cf01118302000cd52a8d09861f9bd9ebbad512ddb5f3d6b308c1dea8f8dd069f91fbf29102eb9fb8a89f01d9f9a1e4f97294ed90a733f29aaaa91f91a9b2ff0ab0b8bbd50999c6cad9098ba29ae90388c298f30383e0dea301ebc1a8c55b000a01bc01d7bc02000a08ce018cbfbf03000601bc01bff372a2ff268bd51effa716edb30e00080fd8019f01000601bc01a91ef5220cd506001901bc01118202000501bc01f902000cdb2a9309861faabef6fedb12e6a5e0ff9d08c5e2ceffd306a28ccaffdf02eccbc4fff101dae0c2fff772caf8b6e9348ae5a4c71fa089c9910ab5adeddb099df4be97098fc9ac870389fc94dd038598b9ad01ecb0f2eb5a000a0ce901e8b0b703000901bc018ef4d103000501bc0182fddd72d991269ddb1effa716f89d0f00080fd201f101000601bc01c71ef5220cdb06001a01bc01f80102000010e702000ce52a9d09861fc3928a9ae512f58aecc3a308ccbf8eb5ed06a783ceebe102eeeaafbccf01dc8ccfd7c973a58ba1d734b3e29af91fb8d4c3af0abdc6ebe509a596a9a90996dff3b9038cb28de30387cad19301edeaeed560000a01b90184c78903000901b90192f7ef03000501b90183e4e373b3af26bbe51effa7178aa30f00070bad01bfcf02000501b9013ff91ef5220ce507001a01b901e60100050bad010cf92ab109861ff4b8b0d2f91392d583cbaf08d9f88da2a106b0f1d6c3e502f3a884b68b01dee4e986ed74d9b0f7b33585dc87dd1fe9eab7eb0acdf8e7f909b3d9ffcd09a58d829d03919dffef038caf80df01f0dee6a957000a01b301bcf4ad03000901b3019afeab03000601b301b2ef74e7eb26f7f91effa717aeaf0acfa10699bb03ab9917000901b301220cf903001a01b301c501000501b3010cff2ab70986139bc4f0f49908ddfcb3a99706b3eca5d1b302f4d4918ddd01dfcc8aa1eb758fbc9df5359ea781fb1ff8cacdfd0ad2ee99ff09b887f38b09a9b493bb0392d7fbd9038de6dbe901f1ceb0cf51000a01b301cde8ab03000901b3019db3bd03000501b30185f0d968f3812789ff1effa717b9990ad4970699bb03acdf18000a01b3010cff02001a01b301bb01000602ea01832abb098613a1ba8f8fb508e0d4ccd8bb06b5e8daafe702f5c6eef2e901e090f5debf75b3c3e2a135aed8fe8f2082b5b2890ad691e68309bafbeadf09aca3c9cf0393d3f8f5038ee198c501f298e29350000a01b701d98aff03000901b7019f81c903000601b70199f568f3812796831effa717c0b50ad7bb0699bb03ade317000b01b7018301001a01b701b5010008049b01000d852abd098613a4b4de9d8308e280d9b08d06b6e6f4df8102f6809de5af01e0b3abbce975c5c7c4b735b6f1fc992087aae48f0ad7e3cc8509bcb5e6c909addba4d9039491f7c3038f9eb6f301f2bdfaf552000905d70124a5d6b904000901b20197d5bf03000501b20186aec368f381279c851effa717c4830ad98d0699bb03aea518000b01b2018501001a01b201b101000601b2019d2ad5098613c7f493c0ab08f291f1cbe506c2d1b195b902fbb0d0c3f701e3d0b0a8e1779df4debf36999de59120c2abbcd70aebb9949d09cdedb4c109bef7e9d10399f9e6eb0394fda39b01f5fca48d6fe784e354000501b20191e0cb03000901b201a19b8703000601b201a5eb68f38127e49d1effa717efab0aece50699bb03b4bd17000b01b2019d01001a01b2018d01010000000da12ad9098613cde9b1dbc708f4ea8afb8906c4cde5f3ed02fca3aea98301e4959be5b577c1fca2eb36a9cfe1a520cc96a0e30aeedce0a109d0e1ac9509c1e79fe5039af5e4870395f7dff701f6c6d5d17088ecdf5b000501b9019cb0e703000902f301a2e6d303000601b901cf8768f38127f0a11effa717f6c70af0890699bb03b5c117000b01b901a101001a01b90187010103000601b901108502000da32adb098613d0e480e99508f69697d2db06c5cc80a38702fcdcdd9bc901e4b7d1c3df77d480858136b1e8dfaf20d18bd2e90af0aec6a309d29ba7ff09c39efaef039bb3e2d50396b4fea501f3eccbe37099e0dd59000501ba01a1d8f503000801ba01048cbf8504000501ba0188e3d568f38127f6a31effa717fa950af1db0699bb03b68318000b01ba01a301001901ba01108401020000010700810ff702000dad2ae5098613dfc98cad9b08fcf2d788f506cac3848f8902fefbc7d8a701e5e3de9bb178ae92efef36dae5d5e120e9d6cd870af8c7c4ad09d9bd939109cab5c2a1039de9dbdb0398e7968b01f8a5ea9d5f000a01b301bca1bb03000901b301aff5c703000501b30189cadb78bd872894ad1effa7188c9b0f000701b301b8cd02000b01b301ad01001a01b301f601000502e9010db92af1098613f1a8e6feef0984fba396e106d0b8a2aaa50381d3e187cb01e7b2a0d1ad799aa9bcf3378bfbca9d218796f9ab0b82b2a8b909e298fa8d09d383e4dd03a0ddd3af039bd6cc9f01fa84fee951000a01b601dc928f03000901b601b4dfeb03000601b601c6af79a9ab28b8b91effa718a1ef0e000701b601bbd902000b01b601b901001a01b601e5010100000fe302000dbb2af3098613f4a3b68cbd0986a7afeeb306d1b6bcd9bf03828d8ffa9101e7d4d6afd779acad9f89379494c8a7218c8cabb10b84848ebb09e3d2f5f709d4bbbfe703a19bd1fd039c93eacd01faaa97cb01879ca0a53f8d97cd23e1ba9d119aef950981f18b05b5c6f102bad983018adafd79bbb128bebb1effa718a5bd0d8fd30699bb03bc9b01d8b371ad33c31ef5210dbb0aa70a970983038101e701a5694d372321150f0b07050301130fe2010201b9003f0101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1319,1,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block49 (.nil))
      31 2391 0x139f02000bd5298d09861ce097f5b9d511a08eacefb30ca99cc4cfc907ebd7fd8fdd05e084e4a59102cec7ff859f01c8deb2cff96992fc85a72fe5dba5a91cd6d0afff09c7c5bad508bcc8d5d908afb4d5e902e9c2f1f302e591c7a301d8f4f7c562ccb6ab65000501d801eee7b903000901d801d8fcbf03000501d80198f3699fff238ad51effa71586b309c8dd0699bb03989f17000601d801a91ef5230bd506001a01d8019e010200000f05051d1002051417012a05120403011016000710a101138f02000bdb299309861ceefd80fddb11a8fe9a989d0cafc7ee91a707efdca396d305e2ffb3b2df02cff48bdcf101c9c5d3eaf769c987abe92ffea69fc71ce5b0c69109ccbaecdb08c0f6c99708b3dbe78702eafceddd02e6c9a2ad01d9e4c1eb62ff92a53f8d97cd20ffdbb76d000901bb01dbb1d102bad98378d6dd69d691239cdb1effa715919d09cd1800050eb70199f102000501bb013ac71ef5230bdb07001901bb01138e010204000704a9010be7299f09861d8cc79885e711baddf4e9f107f7e4efa4bf05e8f4d1cdfb02d2cca58c9501cb9496a0f36ab59df8ed30afbc94831d82f0f2b509d6a5d0e708c9d2b09308bcaa89c302edf0e5b102e9b8d8c101dbc3d6b763e4ca995b000501b701a1c3b303000901b701e09bf502bad98379d2b16ac2b523c0e71effa715a6f109d7bf0699bb039d951f000601b701831ef5220be706001a01b701ef01000601b701f329ab09861daa91af8df311ccbdcfbbc507ffedbbb2ab05eee9efe99702d5a4bebbb901cce2d8d6ef6ba1b4c5f130e0d288bf1da0b19ed909e090b4f308d2ae978f08c4f8abff02f0e4dd8502eca88ed501dda2eb8364ca828d5a000501b701c3abaf03000901b701e5869902bad9837ace856baed923e4f31effa715bcc509e1ab0699bb03a0b91f000601b701bf1ef5220bf306001a01b701d101000505e3010bfb29b309861dbdedbebdfb11d8a88bf1fd08859dee90f305f2e2d9a5ff02d789fa85d101cdecafd0976be9c3cec93181b680e71db486e6f109e6d7ccfb08d89686b708cad798a702f2dcd7bd02ee9d888d01deb7ce8b658dd2855b000501bb01d9f0d703000901bb01e8a2b102bad9837ba0bd6bf6f123fcfb1effa715cafd09e7f30699bb03a2d11f000501bb013be71ef5220bfb07001a01bb01bd0101000001070081000c8729bf09861ddbb7d5c68711ea87e6c3d1088da6ba9edf05f8d7f7c19b02d9e293b4f501cfbaf286936cd5da9bcd31b2cbf5a31dd1c7939509f0c2b18708e0f1edb308d3a5bae302f5d0cf9102f18cbea101e096e2d765f389f93f8d97cd21fbd8d36d000901ba01ed8cd503000501ba019c916ce39524a1871effa715e0d109f1df0699bb03a5f517000601ba01a31ef5220c8706001a01ba01a101010000129502000c8d29c509861dea9ce18a8d11f2f7d3ecbb0891aae0a5d505fbd2c6cee902db8ea08cc701d0a293a1916d8be5c28f31cb96efc11de0a7a9a709f5b7e38d08e59fe0f108d7cccc8102f78acafb02f2c499ab01e186acfd66a5e5f364000501b7018cccd103000901b701efc1e702bad9837cd9fb6d99a724b38d1effa715ebbb09f6d50699bb03a7c71f000601b701c11ef5220c8d06001a01b7019401000605e2019129c909861df48ae8e29111f8ecf287d7089482f9d4f905fdcefbad9d02dc80fdf1d301d0e6fedde56dafed86bb31dbc8ebd51dea928db309f8dbaf9108e893d8c508dabc829502f886c89702f3bed68701e1d0dec166c7cdef5a000501b70197efa503000901b701f18ff303000501b70183976dbdb324bf911effa715f2d709f9f90699bb03a8d317000601b701d51ef5220c9106001901b701128b02000607c5019729cf09861e82eff4a6971281dcdfb0c10898879fdbef0680c9cabaeb02ddad8ac9a501d1ce9ff8e36de5f8acfd31f493e5f31df8f2a3c509fdd0e19708ecc1cc8308dee393b302f9c0c48102f4f6b19101e2c0a8e766faa9e95a000501ba01a8e3a303000901ba01f3c58502bad9837dc1816df3c524d1971effa715fdc109feef0699bb03aaa51f000501ba013cf31ef5220c9707001a01ba01fd0101000011ed02000c9f29d709861e96cc83d69f128dc79be6f9089db7d2bab70684c2b3f7d302df92c693bd01d2d7f6f28b6eae87b5d53294f7de9b1e8cc7ebdd0a8497f99f08f2a9bbab08e4c1ffdb02fbb8beb902f6ebaac901e3d58bef67bdf9e164000501ba01bfa8cb03000901ba01f6e19d03000501ba0193b96ebbdd24e99f1effa7168bf90a85b70699bb03acbd17000601ba019b1ef5220c9f06001a01ba01ec0102000011e502000ca329db09861ea0ba8baea31293bcba829508a08febe9db0686bee8d68702e085a3f8c901d39ce2aedf6ed28efa8132a5a9daaf1e96b2cfe90a87bbc5a308f59db2ff08e7b1b5ef02fcb4bbd502f7e5e7a501e49fbdb367dfe1dd64000501b701cacb9f03000901b701f8afa902bad9837ebcd56edfe924f5a31effa71693950a88db0699bb03adc91f000601b701af1ef5220ca306001a01b701e401020000000cab29e309861eb4969adeab129fa6f6b8cd08a5c09ec8a3068ab7d292ef02e1eadfc2e101d4a6b9a8876f9a9e82d932c68dd2d71eaa8898810a8e82ddab08fb85a2a708ed90a29702feacb68d02f9dae0dd01e5b4a0bb68a3b1d561000501e301e190c703000901e301fbcbc103000501e3018f8d6fa881258dab1effa716a1cd0e000701e301afe102000601e301d71ef5220cab06001a01e301d3010100000e020201010f0914701e06161a030c060103120000001f02010e0438090f181813060c28000a02f6010caf29e709861ebe84a2b6af12a59c94d3e908a898b7f7c7068cb486f1a302e2ddbda7ed01d4eba4e4db6fbea5c78532d6bfceeb1eb3f2fc8d0a91a6a9af08fdf999fb08efffd8ab02ffa8b3a902fad59db901e5fed1ff68c599d13f8d97cd22ecb39b63000801b70104fd99cd02bad9837fb8a96fcc8d2599af1effa716a8e917000701b801b0ed02000501b8013deb1ef5220caf07001a01b801cb01000501b8010cbd29f509861ee0c5bdaabd12b9f6beb38b08b1cd90dd850693a7bfbbd902e5ef85c9d701d6dc9cf98170bcbff69f338feec1b11ed6a8dab70a9ce2f3bd09888efce108fa85d5f10382daa9cb02fe81f1fb01e882ffad69bbc5c33f8d97cd2393ecc1119aef950981f18b0582eaf702bad9830180c8cb70cab725c3bd1effa716c28b0d8fd30699bb03b4d701d8b371ad3eb11ef5220cbd0aa70a970983038101e701a5694d372321150f0b070503011311af010101b500390101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1319,1,true⟩],1423,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block50 (.nil))
      28 2557 0x1070081000b8f28c709861bb3d1eef58f10b8cadc93890bdfa38afbab07bcd0c194a705bdc3c9b18303f58bd8feb902bef095dc8d01bfa9d9eabb649bf899a52dc6f0e8cb1baac3d8ad098e96c88f0889dbe7db07fd96e28b02d8c9a2c902d4b2a0d901cedf94df5dfcdaf16c000501c301a9c8fb03000901c301bce5ed03000501c301c7c968f38121b88f1effa7148889098fa70699bb03858d17000601c301cb1ef5240b8f06001a01c301f701000514cd010b9328cb09861bbdbff6cd9310bebffaaea50be3bffbfcbf07bfa8dac3cb05bfbffe8fb703f6bffed49502bfe2f3c19901bfeec5a78f64bfffddd12dd7a2e4df1bb4aebcb90991ba9493088ccfdfaf088086989f02d9c59fe502d5acddb501cfa9c6a35e9ec2ed67000501dc01b4ebcf03000901dc01beb3f902bad98372f0e568f38121c4931effa7148fa50992cb19000501dc019901000601dc01df1ef5240b9306001a01dc01e9010100000401160611070f670743020a09040e14000801e001e302000b9528cd09861bc2b6fab99510c1bac9bbf30be5ceb4bd8907c0d4e79b9d05c0be98bed103f79a91bf8302c09ca2b3df01c090fb85b964d283bfe72ddfbbe2e91bb9a3eebf09938bfa95088e89db990881bdf3a902da839eb302d5e9fbe301cfcedf855eafb6eb6a000501e001babcf903000901e001bf9aff03000501e00185b368f38121ca951effa71492f309949d0699bb0386df17000601e001e91ef5240b9506001a01e001e201020000020514170116110202030101140319191016000906b30114d502000b9928d109861bcca582919910c7afe7d78f0be9eba5be9d07c3ad80cac105c2bacd9d8503f8ceb794df02c18f8098eb01c0d5e6c28d64f68b84932defeddefd1bc38ed2cb0996afc6990890fdd2ed0884ada9bd02daff9bcf02d6e4b8bf01d09990c95ed19ee76b000501c001c5dfcd03000901c001c0e98b03000501c001aecf68f38121d6991effa7149a8f0997c10699bb0387eb17000501c00137fd1ef5240b9907001a01c001d401000501c001c102000b9f28d709861bdb8a8dd59f10d09fd4fff90bf096cefffb07c7b1a6d1b705c5b59caad302c2bb8cf0bd01c1bd87dd8b65ac96aad52e88b8d99b1bd1eee8dd099ba4f89f0895abc6ab0888d4badb02dcb997b902d89c93c901d188daef5f83fae164000501c001d6d3cb03000901c001c39e9d02bad98373ecb968f38121e89f1effa714a4f9099cb70699bb0389bd1f000601c0019b1ef5230b9f06001a01c001c00102000014a702000ba728df09861beee69d85a710dc8a91b6b10bf8d0b182a307cce1d9afff05c9ae85e7bb02c4a0c8bad501c2c6ded6b365f4a5b3ad2ea99cd1c31be5c4b0f509a1ec90a7089b93b5d3088eb3a78302deb191f102da918d8101d29dbdf75fc7cad96a000501bd01ed98f303000901bd01c6bab503000501bd01bef168f3812280a71effa714b3b109a2ff0699bb038bd517000601bd01c31ef5230ba706001a01bd01a601000606aa01ab28e309861bf8d4a4ddab10e1ffafd1cd0bfceda283b707cfb9f2dfa305cbaabac5ef02c593a69fe101c38bca93876698acf7d92eb9cecdd71befaf958109a58fdcab089e87ada70891a2dd9702dfad8f8d02db8bc9dd01d2e7efbb5fe9b2d560000501ed01f8bbc703000a01ed0188c102000501ed01e88d68f381228cab1effa714bacd09a6a30699bb038ce117000601ed01d71ef5230bab06001a01ed019901000501ed010701020e0a172a06011416050e0b01100000000c08060301151307011008170112061404191226000b09a401ad28e509861bfdcba8c9ad10e4f9fedf9b0bfefbdac48107d0e5ffb6f505cca8d4f58902c5ccd592a701c3adfff1b166aab0d9ef2ec1e7cbe11bf4a4c78709a6e1c2ad089fc1a9910892dab8a102dfeb8ddb02dbc8e88b01d38d889d5ffaa6d33f8d97cd1ffe8cf168000901c001c8efc702bad98374fcdb68f3812292ad1effa714be9b09a7f50699bb038da71f000601c001e11ef5230bad06001a01c0019301010000148102000bb328eb09861c8cb0b48db310ede9ec88850c85a78485df07d4eaa5bdeb05cfa3a482d702c6f8e1e9f901c495a18caf66e0bc80b12edab2c5ff1c8384dd9909abd6f4b308a3ef9ccf089781c9bf02e1a589c502dd80c39501d3fcd2c360ad82cd6a000501c0018f80ef03000901c001cba4d902bad98375bac568f38122a4b31effa714c98509aceb0699bb038ef91f000501c00138ff1ef5230bb307001901c001148002000504bd01dd02000bbf28f709861ca9facb95bf10ffc9c6d9d90c91fdd7899b07dcf2f1cbd705d598c29df302c9d0fb999d01c5e3e3c2ab67ccd2cdb52f8bc8babb1ca0c589bd09b5c1d8bf08accb83cb089fcfebfb02e499819902dfeff9a901d5dbe78f6192bac164000501bd01b0e8eb03000901bd01d08efd02bad98376b69968f38122c8bf1effa714ded909b6d70699bb03929d1f000601bd01bb1ef5230bbf06001a01bd01dc01020000000bc9298109861cc2cddeb1c9118eaed29ddf0c9cc5f1cc8d07e3cfb181f105da8fc689f502cbefe5d5fb01c78ff099fd68a6e5b8a32fb4c5b0ed1cb99083db09bddad6c908b3eceedd08a6e6b3ad02e6cefa9f02e2a2918f01d795e2f961e6feb767000501c001ccffbd03000a01c001929b02000501c0019d9f68f38122e6c91effa714f0df09bef10699bb0394fb17000601c001ed1ef5230bc906001a01c001bf0101000013bb02000bcb298309861cc7c4e29dcb1191a9a1abad0c9ed4aa8cd707e4fbbdd9c305db8de0b98f02cca994c8c101c7b2a5f8a768b8e99ab92fbcdeaef71cbe85b5e109bfacbccb08b5a6eac708a89e8eb702e78cf8ed02e2dfafbd01d7bafbdb61f7f2b56a000501c001d2d0e703000901c001d4f9a103000501c001b1ed68f38122eccb1effa714f4ad09c0c30699bb0395c117000501c00139f71ef5230bcb07001a01c001ba0102000013af02000bcf298709861cd1b2e9f5cf11979ebfc6c90ca2f19b8deb07e7d3d788e705dd8a9597c302cd9bf2adcd01c7f791b4fb68dcf0dee52fcd90ab8b1cc7f099ed09c2d088cf08b89ae29b08ab8dc4cb02e888f68902e3d9ec9901d885ad9f6299dab16a000501e701ddf3bb03000901e701d6c7ad03000501e701db8968f38122f8cf1effa714fbc909c3e70699bb0396cd17000601e7018b1ef5230bcf06001a01e701ae010200000130150605130f20010d030503010e0000000105033016081002061201180c0d0e26000a01c4010bd1298909861cd6a9ede1d1119a998ed4970ca4ffd3ceb507e8ffe3e0b905de88afc6dd02cdd5a1a09301c899c793a568eef4c0fb2fd5a9a9951ccce5cbf309c4a1eed108b9d4de8508acc59fd502e8c6f4d702e4978ac701d8aac68162aaceaf3f8d97cd20e3c4e5119aef950981f18b04d7aeb302bad98377efd768fbf322fed11effa714ff9709c5b90699bb03979301d8b371ad3a951ef5230bd10aa70a970983038101e701a5694d372321150f0b070503011313a9010101ba002f0101000100
      (by decide) ⟨711, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1319,2,true⟩],1699,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 255 0x10870269080501191818041102012b0401040d02020301140510851b00051901f9020508040102174d541d03243a02010e050ff71400053101e70100050601e50100050601d70100050601cd0100053801c5020a08021d1404180f04050a120d200e050fc31400051901bd0204020103301301621a0e21040d090e050fbb020300000fb51a000522019f02760101110333120202021910050304090406010114050200000f991d0005060193010005060191020100000f830700050601f70100050601eb020100000ee30205141008370f0118180115040c050ee1020300000ed1021105042c01031305110403210c030c0106061205023400430101000100
      (by decide) ⟨849, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1319,2,true⟩],1567,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block52 (.nil))
      36 176 0x11ef0200050601e70100050601d70100051e01cf0203080631185e190113031a0d01080201100502000011b31900050601ab01000506019f01000506019b0100050601950100050601055e01118502300a0e100107181106010d0407010e0511831500053901fb0100050601e90100050601c70100050601bf0100050601b70100052101b502071206181c0f02010101181701120502100510b302030000108f02010000108902012400450101000100
      (by decide) ⟨783, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1319,2,true⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block53 (.nil))
      35 206 0x14ab02000506019d020100001497020301060f25141503160217010d050304100502000014851f00050601e10100050601c30100050601bd0100050601b30100052101ad020804010b0c02018f130502160212060c010b01120502000013a102010000139102180f25110549041302010a05138f3100051701f30202040315060f173a181701010c0512f11200052701d50100050601c10100052101a502130103113a090806012b031302010401100512a30203000012971c000506018f02010000128102010900450101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1319,1,true⟩],1321,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block51 (.nil))
      19 2318 0x1d080d02012b042e051303010c0d00090a9a0118bf0200040006029f0119b89baaf0a90fa1dd99dcff0af3c2c99ded12000c028d0103d19698b4cf06000602870102978da89fc90600060281017eeee3dfe705000501fc013b9a8cb59f05001901f7010503cd010a01f2010503cd010501ed0101bdcca5e90500060a9801898bad9b0187b6bfcb0900050a9801579ebfd7569785c75686abe93ffce1f33f99b7a33f8d97cd18003801c401330aa903001a03a401be0101020406012009014609020202010e11030f12054ca8d280d0fb0aa927e1098606f887ba9ed1058b9f88c9d502a882be8a9b01b1cea59fdd5d84b88ac32aa4f6cacd19afe0dffb08bacaf5a907bfcfbcbd07b3fdbd8d02bfefe9bf02bbff94af01bff6a5d9579ebfd73ffce1f31d8a959d11b9a6ab0991e9b50493debb02bf85bd6aacbf6987af5d8ffb1f85a91effa712cfff08bbd1069ad502e99b01d8dd6ffd33cd1ec5210aa901aa001a0393019f010400000006000601e50119c780b6b4af0faacd8785e90af9edf2dfcb12000c01d30103d3a4d0f59906000601cd010298afca938f06000601c7017fb8c4cec105000501c2013bbcc293c905001901bd010506cb010a01b8010506cb014501b3012a01001b01b301189d010c91024cd581a39d8d0aaf27e7098606fc8be0a5c7058e99d7d7a302a9aecae1ed01b2b5c6badb5dbac3b1852abdc1c4eb19bec0f68d08bfc0a7af07c3fdaffb07b8a4ceab02c1a9e5a902bdb6efb901c0e5efff57d19bd140a1fad51d9b899b11c3b8dd099791c3049693cd02c0befb6aeaa969c4b95dc68d1f97af1effa712dae908c0c7069ea302eaed01d9db6ffd33eb1ec5210aaf019a001901da010c8e0103000016f302000a000601dc011a9ae7f7e0d10fdcf1c7ed970b9de3b3a9b50792f9b7f7b918000601c40103dfa1918de706000601be01029fc78aa1f106000601b8010182dabeecbf06000501b2013cffc7ffb705006801ad01280ad103001a03f301f2010bbf024ed0b7e7a1f30ad128890986059efb97f9dd02b0fde7fd9301b6fed7fea55fed83b5fb2bc8eaa4951a928cc8f308dbaeedd107dcd6e98507d0d7dad502c9c7cdd702c5c7f3c701c5de958159f0cfaf41f4dcab1dfaefe511fcf6a309b59fbd64000502c601c8da856dc8d76c9ec75ff8f31ffdd11effa713989708dcb906b2dd02f49301dfa571ad35951ef5200ad12a001a03fd01b9010400001401200d071813051602180d030403021000000006010801031203470412421d282403110401122c000a0def010602aa011aa9cd83a4d70fe5e1b596810ba48edceb930796fdddfeaf05a1f5e787ab03e1afc9ceb124000602860102a0e9ac95b70600060280010183a49fdb9906000501fa013da1fddde105001901f5010503ea010a01f0010503ea010601eb01c499af9704000603ea018deeb1e5018c928fb509000603ea01a3aba9599795b907000503ea0199f58d41b38fdd3f8d97cd2fa4e5f72edbafe72d89b5b717003801b701360ad703001a03d601d701010204170d020109050242071106130e10054efce789ee850ad7288f098602b2a9f4d4e501b7e5f999a360a38edcbd2be1b59eb31aa0ecdf8508e0a49fd707e184dcc307d4feebf302cb81c9c102c6ffced101c6cddfa759000603c70199f58d1e8be3e3128788d509bac7cb0f0005029f01ca93c36e86c16cdbd160af85208fd71effa713a38108e1af06b6ab02f5e501e0a371ad35b31ef51f0ad72a001a03c701ab010300001f0201160417190e0513031d0216020110000018000803c501bd02000300060287011ab8b28ee8dd0feed1a2beeb0baaba86acf1079b828485a505a4f0b694f903e3be828efb24000601e30102a28bce88fd06000601dd010183ee80c9f306000501d7013dc4b3bc8b05001901d2010503c5010a01cd010503c5010601c801c587cc9d01bda7c6e7018ebe8bb7018ce0eda713000501b4015ad687a359c9a2d35686abe90c003c01a801310add03001a03a501bc010b9f024fa996acba970add2895098602b3d681acb701b8cd9ab4a160d99a82ff2bfa8098d11aafccf59708e599d1dd07e5b2d08107d9a5fd9102ccbbc5ab02c8b7a9db01c7bda9cd4a000601fd01bf8def1e9cd7e112919b8709bfefd90f000501fd01cbcd816ec4ab6d98db60e59720a1dd1effa713adeb08e6a506b9f902f7b701e1a171ad35d11ef51f0add2a001a039f019e01040000010402031501072b5e1901141c020c0b1016000704ef01169b020004000601e7011acc8e9e98e50ffabbdef5a30bb2f3e8af9907a0b2b6e3ed05a8e99fd1e103e6a6cdbab302b5bbbcf6cf02a3e3fba38530000601b7010184d0acb2eb06000501b1013df2a5e4c305001901ac0107b2c5e28305000a01a70102bbc1f68105004601a2012a01001b01a201169a010b8f024fe4aadacaaf0ae5289d098601b9d6f1adc961a1a98bd72c9ae490f91ac3a2bdaf08ebe0e9e507eb9abfa907df84e9b902ceb3bfe302caaca39301c8d28cd545000503b80142f0d9c71eb39d89129ede9f09c6fac105dea58702cdc4a96f96e36dea9361adaf20b9e51effa713bca308eced06bee102f9cf01e2c971ad35f91ef51e0ae53f001901d2010b8d0104000015d102000af728af09861af8bdc0e4f710958ba6efe10bc5f5e4f4b307acbfa8f8cf05b1d98cfacb03ecd1f6fc9102b9bfe2fdc502a7cae0fdd701bc8cd4fec30186adcefef962c3caff9d2ce4c4ffd31aefc2ffe508fac0fff707f8a499e307ebfa9d9302d2e1b3a102ced3b4b101cba0ebc75cb1eb8942f78abd1ee5f98312a0bd850189000501e301b391a502bad98370d0a168f38120eff71effa713dce10d8fd306c9cb02fec501e5c371ad36d31ef5260af72b001a01e301d00102000001151509181715041803090705010e14000701d20115ab02000b8128b909861b9190d4818110a3f0b2b3e70bd0bdffb7a507b39be8aee905b6d090e6cd03f094d592b702bbdecdbaa302a9d999bea101bdb8e1d695639dddea8b2d8dc1f6851b888dfa830982d9fe8107ffc684f507f390e4c502d597aca702d185cc9701ccdae7b101879ca0a543b4a8eb1f828fd512b196e30981f18b04b794c302bad98371b7a768f381218e811effa713eee70983e90699bb0381a301d8b371ad37851ef5250b810aa70a970983038101e701a5694d372321150f0b070503011315aa010201cb00210101000100
      (by decide) ⟨660, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1303component_03Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1319,1,true⟩],1699,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 249 0x108702170b020c242201012e0103020c010602100510851700051b01f902120303490d060203121e040c0601010110050ff71600052f01e70100050601e50100050601d70100050601cd0100053801c502351f0d1003290c02020809040c050fc31200051b01bd0206080c0a1a0c181601250804030d010810050fbb020300000fb51c00051e019f021714101a04020201012a020509030c0110050200000f99190005060193010005060191020100000f830700050601f90100050601eb020100000ee30213010b010725042a05012f011007010110050ee1020300000ed1020c0505021c1430182104040204020e05023400430101000100
      (by decide) ⟨849, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1319,1,true⟩],1567,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block56 (.nil))
      36 172 0x11ef0200050601e70100050601d70100051c01cf02070217100e171918170a040404040e0502000011b31700050601ab01000506019f01000506019b0100050601950100050601055c011185020105070a22040405050b0a0511831100053b01fb0100050601e90100050601c70100050601bf0100050601b70100052301b502040204010a0e305f0d080314031a11040103120510b302030000108f02010000108902012600450101000100
      (by decide) ⟨783, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1319,1,true⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block57 (.nil))
      35 212 0x14ab02000506019d020100001497020418170112100b050205070601020e0502000014851d00050601e10100050601c30100050601bd0100050601b30100051e01ad02070605141304192e020c150404030401100502000013a3020100001391020202010b0a03018e0c0c022c070d0107011005138f3500051901f302010501170118176d05051e1e06090e0512f11400052901d50100050601c10100052301a5020a0304040114060a0e0a0d75041818150301120512a30203000012971e000506018f02010000128102010900450101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1319,1,false⟩],1321,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block55 (.cons rankEight1155Head1303component_03Block54 (.nil)))
      27 226 0x18c50270010105271b070c0537020c03010304100518c10203000018a31d00050601f70201000016dd0202010e0304010248181501040a0105030301120502000016c10201022e020e0406111d021503020a0c01100516bf02030000169f02163301022706020117011510040104031005169b0203000015d50201000015af0204031b2816221104030c010407010e0515ab7000052501fb0100050601ed0201000014e7020413012f0f0916020115280803010e0514e31a00051b01d9020602010612063f07100406481432280b100514d70203000014c502011e00330101000100
      (by decide) ⟨660, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,false⟩,⟨1319,1,false⟩],1321,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block59 (.cons rankEight1155Head1303component_03Block58 (.nil)))
      27 243 0x18c50211072a06160f04040d26020808030301100518c10203000018a31d00050601f70201000016dd026c0900065c012906010a0e1802070801030301140502000016c10220160211060b1f190618020e05020101100516bf02030000169f020802010102110403180a0e3048181809080601011405169b0203000015d50201000015af020209011a0a0d0118110713040121080302010101140515ab6d00052901fb0100050601ed0201000014e7020b0b0217023a0b02010a0c02120609090403120514e31e00051d01d9021c0d1d02150318180a08061501020b070601120514d70203000014c502012000330101000100
      (by decide) ⟨660, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1307,1,true⟩],1725,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2039 0xdc52af1098613ebdfe38c870982b795e2c906cecacbd9ad0380e7dccbc301e6f1b7c6f578f8afb1ab36fcc48ae520fdf5d3a30affa79be109dfbaddd509dbd28799039fe8f4c7039ec682b34d000601b501b3f19f03001a01b5019fc767f8ed28dcc508000701b5018dcd02001101b501c501001a01b501f1010005078401e702000dcd2af9098613f7bcbbf1df0987e1a6edf106d2bee9a5f50382cb8cf9fb01e7f9ee95fd79bfeabca3379d81eced2191b4a7db0b85e6e2c909e59beadd09e1b0f3c103a1dece9f03a0bafbeb4f000501b50171f6f2b704001901b5018af19f67f8ed28f4cd09000701b501949502001101b501cd01001a01b501e601000501b501df02000dd32aff09861480a1febe81098be0f3d6af06d5b5ffbfab0383f5d19ce501e8e09791a379f5b6e4bd37b5b096b321a083a7850b8ad6b7d709e9c4d4c309e5d884df03a396f1c103a1f2d6f54f000601b501a993a903001a01b501aec167f8ed2986d308000701b501998b02001101b501d301001a01b501de010200000fd702000dd92b850986148987c18aa3098fe0c0beed06d8ad95d8e10385a095bfcf01e9c6c08cc97aab838cd737cddebff921aed2a6af0b8fc68ce509ededbea909e9ff95fd03a4cf94e303a3aab1ff55000501b90172dbb49b04001901b9018bebe367f8ed2998d909000701b9019e8102001101b901d901001a01b901d601020000010700810fcf02000ddf2b8b09861491ed83d6c50993e08da7ab06dba4abf2970386cad9e2b901eaace987ef7ae0cfb4f137e68ce9bf21bda1a5d90b94b5e1f309f296a88f09eea6a79b03a687b88503a4e28d8959000501ac01738dd58d04001901ac018ca98567f8ed29aadf09000701ac01a2f702000f01ac01210ddf03001a01ac01ce01000602db01f12b9d0986099fdef3e0e506e489eebeb9038acaa6caf701ecdfe3f9e17c81b4adbf38af97e69121e98ea3d70ba384e19d09ff90e5c109fb9bdaf503aab0a1eb03a9899ea745000601af01a4b7e303001901af018de0eb67f8ed29e0f109000701af01b1d902001101af01f101001a01af01b701000506d901b102000df72ba3098609a3dec0c9a306e78184d7ef038bf4eaede101edc68cf5877cb780d5d938c7c68fd721f7dda3810ba7f4b6ab0a83b9cfa709ffc2ec9303abe8c58d03aac0f9b149000601ac01d6d8d503001a01ac019e8d67f8ed29f2f708000701ac01b6cf02001101ac01f701001a01ac01b001000509c9010dfb2ba7098609a6b3c98ef706e8fb93be93038ce6c384fd01ee8aa89ccb7cdade9b9538d7e580db2281bccd9d0bab9499df0a86aa95eb0a82b2a2a703ace3b1f903abbbb68d46000501ac0174f899a104001a01ac01c6f967f8ed29fefb08000701ac01b9f302001101ac01fb01001a01ac01ab01000501ac010dfd2ba9098609a7de8db1e106e9f89af1a5038d9faf90cb01eeacb5f0ad7cecccfdf338dff4b99d2286aca2ab0bace48bb90a87e2b98d0a83e9fdb103ada0e8af03abf8d4bb46000601ac0188f9c703001901ac018edbaf67f8ed2a84fd09000701ac01bbc502001001ac010dfd02001a01ac01a901000601ac01892bb5098609afdda782dd06efe6c7a491038ff4b7d69f01eff987e6f97dd7e5cea73990d18ca922a3caa0ff0bb6c3b5d50a90b48cd90a8cb89fed03b091aef303aee88acf45000501a60175edbbab04001901a6018fd5f367f8ed2aa98909000701a601c5b102000f01a601200e8903001a01a6019b01010000000e932bbf098606f4d7eca3eb039290d490a501f1a3cc89e37eb18fbbfd39b99ea6f322bbf8cac50bbed2ee970a97cdbd8337000601a901b2c4bf8104000a01a90176c19ce904001901a90190bc8167f8ed2ac79309000701a901cdcb02001101a9019301001a01a9018f010100000f8302000e9f2bcb098606fac698d6d70394e5dcd5f901f2f09e80af7f9ca88cb139e9faf9ff22d996c9990bc8b298b30aa09f90cf3a000601d201b5b585c504000601d201bbcb8cdb77a5decd3ec3d9c90c000501d20186e9f103000d01d20191b6c567f8ed2aeb9f1edb9b12b6dd0bd7b706929f15000501d201b701000801d2019f01001901d2010f82010200001f0401051327091501010118060c061910000000060a02061d0c1c1a19050a0814060e29000a048e010ea72bd3098606febab6a39f0396c98d84b101f3f8d4cfb77fe3e397a93a8ab8dc8722ecd59dd10bcef1df9b0aa6809dd731000601a401b7aadf9d04000601a401bca4cdb177e8dfe53ee1c4bb0c000501a4018efbb303000d01a40192889d67f8ed2b83a71edb9b12b8a30bddff0692e102e5b101d6c91b000601a4011f0ea703001a01a401f901000502b901e902000eb72be30986039a8fede1a101f689c1edc70180f2d9ad993acbb4a0972393d2c6c10bdbf0eceb0ab1c2b7e72f0006019501bb9692cd040006019501bdf79aa178eee2953fa7de8b0c0005019501a28e8303000d01950193abcd67f8ed2bb3b71edb9b12ccf30beb8f0699d102e5b101d8b91b00060195011e0eb703001a019501e801020000000ec52bf109860181efe0e0ab3b84a0abe523b5e09aa30be7a088e10abbccaed507a9f7bfc703bec48fc702b8d2bfed01bfafbdc379e4849f3fe594c11cb685e711b2eea908f7b1af0487dca102b7eac70194bac767f8ed2bddc51edb9b12def90bf6cd069fd302e5b101da8b70a933871ed11c0ec50a9b0a970983038101e701a5694d372321150f0b07050301130ed9010100000ed30202100f13013f3a0401030a050ed1021110094b0b010c0103100e0101010e050ecf020501c0003f0101000100
      (by decide) ⟨862, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1307,1,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block61 (.nil))
      29 2545 0x6068401c929f509861eda8584d19512b68382e3f308afea8cf39d06928180f6d102e5a3aefbdf01d6aee8fdb970a4dbc7e7338586dae91ecfeab6bf0a9ace9295098699d3990982d3f8ad038288c6b30380f1a88f01e7d1f78569a59eeb5a000501b8018cb4f903000901b80181e2ff03000601b801adb371b6db25e7c91edb9b16d7df0aa7f106929f03b7fb17000501b8013eed1ed1220cc907001a01b801bb010006068501cd29f909861ee3e7ced0c912bbf1af96df08b2bf95b8f10693fb8fdcf502e6958792fb01d6f384a4fd70c8b98da33395a5cbed1ed9c9e0db0a9dedf5c909898a99dd0985c3aec1038383b39f0381ebe4eb01e89bd1f969c6dfb75a000501bc0197cabd03000901bc0183af9b03000501bc0180d69f71dae725f3cd1edb9b16defb0f000701bc01b98702000601bc01811ed1220ccd06001a01bc01b30101000011a902000cd329ff09861ef2bbbdcfd712c4d6f1e38108b6bee2a1af0696f2a5f6ab02e7bfcbb5e501d7d9ada0a370fe85b5bd33add3f5b31ee898e0850aa2ddcad7098db383c30989eabfdf0384bbd6c10383a3bff501e98a9aa760000a01d401a8aae303000901d40185e1c503000601d40193c17290f92685d31edb9b16e9e50e000701d401bad902000601d4019f1ed1220cd306001a01d401a801020000020101011811050205720514100701311016000709800111a502000cd52a8109861ef7ace2cfb112c7ce87fcb708b7e9a6c4990697efada9bd02e7f8b7c1b301d7fbbaf485718ff4989b33b5e3adf51eed88b5930aa4adbcb1098eeba6e5098ba29ae90384f98cf70383e0dea301e9af87e15b000a01bd01adf5c503000901bd0186c7d303000601bd01a7f772a2ff268bd51edb9b16edb30d8fd306929f03bb9f17000601bd01a91ed1220cd506001a01bd01a401020300060be401000cdb2a8709861f8680d1cebf12d0b3cac8d908bbe8f3acd7069ae6c3c2f302e9a2fbe49d01d8e1e3efab71c5c0c0b533ce91d7bb1efbd7b4bd0aa99d91bf09939490cb098fc9ac870386b1b099038598b9ad01ea9dd08f58000a01b901bed5eb03000901b90188f9fd03000501b90181e59972d991269ddb1edb9b16f89d0d94e706929f03bcf118000501b9013fc71ed1220cdb07001a01b9019901000508f5010ce52a9109861f9eb78acd8112df87b9c7e708c2bdc8dae9069fd7e8c2cd02ebbf989ea301da8ca89295729eeaae8b33f6def2851f9485de830ab1acca81099aadc0f50996dff3b90388e4c0a70387cad19301ebd5f3b157000501bc01050bd901dacbd503000901bc018cf8c303000501bc0182cba773b3af26bbe51edb9b178aa30abeed06929f03a68518000b01bc01e501001901bc0111870200050bd901e502000cf92aa509861fcfa3fcca8512fcaf97c68308cfe6f3b78d06a9bab2c28102eff7d192af01dce1b0d7e973d1be89b734c7f9a7991fc4e2b18f0ac1cbbb8509a8e0a1c909a58d829d038dcae0c3038caf80df01eec6b9f55a000a01bc0192b7a903000901bc0194f5cf03000601bc0197c367f8ed26f7f91edb9b17aeaf0acfa106929f03ab9917000b01bc01f901001a01bc01e401000501bc01db02000cff2aab09861fddf7ebc993138594da92a508d3e6c09fcb06acb1c8dbb702f1a295b59901ddc7d9d38f74878ab1d134e0a7d0df1fd3b1b0b90ac6bb909309ad898baf09a9b493bb038f8383e5038de6dbe901efb582a35a000a01bc01a397cf03000901bc0197a7f903000601bc01d4e567f8ed2789ff1edb9b17b9990ad49706929f03acdf17000a01bc010cff02001a01bc01da0102000010d502000d832aaf09861fe7dab5c8c7138b8386c59108d6bbc8e59f06aeabd7c1db02f293edccb501de8bf4fad374aae7f78d34f0c6c1e31fdd90dad50ac9daf3c709aff9d1f309aca3c9cf038ffdf0d1038ee198c501effedd9760000a01d601aead9303000901d60198f49503000501d60184fdd167f8ed2796831edb9b17c0b50ad7bb06929f03ade318000b01d6018301001a01d601d4010200000b0404010e0a1403011502611502311303031218000709f70110d102000d852ab109861feccbdac8a1138dfa9cdec708d7e68d888906afa8def4ed02f2ccd9d88301deae82ceb574bcd6d9eb34f8d5faa51fe280afe30acbaae5a109b1b1f59509addba4d90390bba787038f9eb6f301f0a3cad10185fee4c13ec3d9c924a5d6b968000801b2010599daa304000501b20185928767f8ed279c851edb9b17c4830ad98d06929f03aea518000901b201220d8503001a01b201d0010006049d019d2ac9098613b190a78fcf08e7e4c0aa8106bb85b7dac502f7f6eae3ab01e1c7a6bbcd769387fad335da8fa0bd209cbcad8b0adee9b9d909c2d59cad09bef7e9d103969cb48f0394fda39b01f2feaedd6ee4eba754000501b201e8eaef03001201b201878f67f8ed27e49d08000701b201ece506929f03b4bd08000b01b2019d01001a01b201ab0100050784010da12acd098613b6fed3c2bb08eab9c8efd506bcffc6c0e902f8e8c2fac701e28bc1e39176b6e5c08f35eaae91c120a69bd7a70ae2899d8d09c5c5e2f109c1e79fe5039797a0fb0395f7dff701f3c7ece16f86abf355000501b901f3aedb03001201b901affb67f8ed27f0a108000701b901f08906929f03b5c108000b01b901a101001a01b901a5010100000107008110a302000da32acf098613b9f5e9dbf108ebe48d92bf06bdfccdf3fb02f9a1af869501e2adcfb6f376c8d4a2ed35f2bdca8320ab8bacb50ae3d98ee709c6fe869309c39efaef0397d4d7b10396b4fea501f3eccbe36f978c993ec3d9c922f8d0d16a001101b20187c4b167f8ed27f6a309000701b201f1db06929f03b68308000b01b201a301001a01b201a201000602e701ad2ad9098613c8c9d8daff08f2b8e2c0d106c2edf2f3d502fbbdcbc09b01e3d893d9dd77a1fe90c3369b8ae4cd20c3b9d5fb0aebe8c7a909ce97b6bd09cab5c2a1039a87e7bf0398e7968b4b000501b5016feaedd73ec3d9c92392fa9f0c001101b50188aabf67f8ed2894ad09000601b5010af9f506929f03b8cd09000b01b501ad01001a01b5019301010000108302000db92ae5098613da94ddf3c308fab7fc91cd06c8dc9fa6c102fe92d485ef01e5a4e5d0a9788d96e0f736cbe7b7d920e0d7d4cf0af5c7f1c509d6e98a8909d383e4dd039cf8ae83039bd6cc9f55000601b201cfafbb03001a01b201a58367f8ed28b8b908000701b20183e102001101b201b901001901b201108201020000000dbb2ae7098613dd8bf48cf908fbe2c0b4b706c9d9a6d9d302fecbc091bd01e5c6f3a48b789f85c3d536d3f6f09b20e5c7a9dd0af797e39f09d8a1adab09d4bbbfe7039db5e4b9039c93eacd01bbcb8cdb70e08fe13ec3d9c91cb685e71186e9f108f7b1af0487dca102b7eac70189b9b967f8ed28bebb1edb9b12b6dd0b85b306929f02e5b101d6b770a933871ed1210dbb0a9b0a970983038101e701a5694d372321150f0b07050301130fff010101b600370101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1307,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block62 (.nil))
      27 1987 0x132c0602012d1a12070513010c000804d40112c902000c8729b309861db8eabfdafb11d5a6a69cfd0883eebff5f305f1e28cdeff02d6cfbffcd101cdc9a6b1976bd7948dc930f98991e71daf85bdf109e581e9fb08d6d8c7b708d3a5bae302f29dc2bd02f18cbea101de91db8b64fcb5855f000501ba01d491d703000901ba01e7b9b103000501ba018bbd6ce39524a1871edb9b15e0d109f1df06929f03a5f517000601ba01a31ed1220c8706001a01ba01c801000501ba01bb02000c8d29b909861dc7beaeda8911de8be8e99f0887ee8cdeb105f4d9a2f8b502d7fa849fbb01ceafcfacbd6c8ce0b5e33191b7bbad1dbdd4bd9b09e9f1bf8908db81b19d08d7cccc8102f3d5e5df02f2c499ab01df80a3b965aed5f75e000501ba01e4f1fd03000901ba01e9ebdb03000501ba01c8df6d99a724b38d1edb9b15ebbb09f6d506929f03a7c717000601ba01c11ed1220c8d06001a01ba01ba0102000012b102000c9129bd09861dd1a0f8d9bd11e3fa959c8b088ac395a48505f6d3b1ded902d8ebdcb6d701cef3ead4816cb0bdfb9f31a1d6acb11dc7b3e7b709ed91a2bd08ddf1f7e108dabc829502f4d0d2cb02f3bed68701dfc9fead65d096c33ec3d9c921f087c16c000901e301ebb7f702b7eac77bf1cb6dbdb324bf911edb9b15f2d709f9f906929f03a8d31f000601e301d51ed1220c9106001a01e301b001020000050604022c03166347050f050112000506a4010f36031702161914041101080c0d000501010704ae0100000c9729c309861ddff4e7d8cb11ecdfd7e8ad088ec2e28cc305f9cac7f88f02da96a0d9c101cfda93cfa76ce68aa3b931ba84d5f71dd682e6e109f280f7cb08e29ae1c708dee393b302f688f5ed02f4f6b19101e0b8c6db6682b7b55d000501b70180e7e703000901b701edeaa102b7eac77caeed6df3c524d1971edb9b15fdc109feef06929f03aaa51f000501b7013cf31ed1220c9707001a01b701a30100050af7010c9f29cb09861df3b9fbd7b311f8bcb0ce850893ecf397eb05fdbee5c4d702dbf9d187f901d0e2ca9eaf6dadc5aeb131dac2b7ff1de9c1bb9909f8c0beb308e7fbeecf08e4c1ffdb02f7fecfc502f6ebaac901e1cbfcc366c5b8cd5b000501ba019792ef03000901ba01f182d903000501ba0180c56ebbdd24e99f1edb9b168bf90a85b706929f03acbd17000601ba019b1ed1220c9f06001a01ba019101010000128902000ca329cf09861dfd9cc5d6e711feaadd80f10896c1fbddbf05ffb8f4aafb02dceba99f9501d1a6e5c5f36dd1a2f3ed31eae1a9831df3a0e5b509fbe0a1e708eaecb59308e7b1b5ef02f8f9bcb102f7e5e7a501e295d7b766e6f99964000501bb01a2a8b303000901bb01f2cef503000501bb01a9b16edfe924f5a31edb9b1693950a88db06929f03adc917000601bb01af1ed1220ca306001901bb01128802000506a901070081000cab29d709861e90e1d9d5cf128a87b5e6c9089bec8ce8e70683ad91f7c302deced9cdcd01d2af9c94fb6e98ddfee5328b9f8b8b1e86dfb9ed0a829fe8cf08f0cdc29b08ed90a29702faef968902f9dae0dd01e3a98d9f67a9fab15f000501e401b8d3bb03000901e401f5e7ad02b7eac77dfb896fa881258dab1edb9b16a1cd0a8fa306929f03afe11f000601e401d71ed1220cab06001a01e401f7010100000218070e06018b020201181a0a07020202100000000a180e01081801150230110503010e29000b04e601af29db09861e9ac4a3d583128ff5e299b5089ec195aebb0685a7a0dde702dfc0b1e4e901d2f3b7bcbf6ebcbbc4a1329bbdfc8f1e90bee4890a85bfcc8308f3be88df08efffd8ab02fbea82f502fad59db901e3f2e89367cbbafd5a000501ba01c3e8ff03000901ba01f7b3c902b7eac77ea3f56fcc8d2599af1edb9b16a8e90a92c706929f03b0ed1f000501ba013deb1ed1220caf07001a01ba01ef0101000011d302000cbd29e909861ebcdda6d2f912a4b7fdcbaf08a7eaf3a2a1068c92d4c3e502e2cea6b68b01d4e29786ed6fb9c2f7b332d4aa87dd1eb2ccb7eb0a90eee7f908fdc7ffcd08fa85d5f102ff97ffef02fe81f1fb01e5f4e6a968c0dd8764000501d001eaf4ad03000901d001fcfeab03000501d001b2ef70cab725c3bd1edb9b16c28b0a9e8506929f03b4d717000601d001b11ed1220cbd06001a01d001d2010200001a020201041916133724030701020e14000701dd0111cb02000cc129ed09861ec6bff0d2ad12aaa6a9fe9b08aabffbe7f5068e8ce3aa8902e3bffecda701d5a6b2aeb16fdda0bcef32e4c8f8e11ebcabe2870a948ecbad0980b8c69108fcf58c85038092ecdb02fefcaed701e6bec19d68e29dd33ec3d9c922f689f167000801dc0104fecac702b7eac77fdbdb70eec325cfc11edb9b16c9a70aa1a906929f03b5e320000601dd01c51ed1220cc106001a01dd01ca0102000001042a019306060809011a0e090c00000019300e1e010d0e1501030a21000a01bf010cc729f309861ed593dfd1bb12b38beccabd08aebfc8d0b3069183f9c3bf02e4eac2f09101d68cdba9d77092ece58932fcf7a2a71ecafae1b10a98fea0bb0984e1aff709819c9da30381cb8ffd0380b489e101e7ad89cb6994bec53ec3d9c92386ea971186e9f108f7b1af0580fcf102b7eac7018098fd71a4d525e1c71edb9b16d4910aa69f06929f03b7b501d6b770a93ee31ed1220cc70a9b0a970983038101e701a5694d372321150f0b070503011311bf010101b5002d0101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1303component_03Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1307,1,true⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block63 (.nil))
      25 2299 0x200301141a02180e0702130625080301100000000f05014b0e0412071418090120000c039301ab28d709861bd88f99e8cf10cebca98bc90beef49daceb07c6c9fbb3e705c4e9b8aec302c298d3e6cd01c1a8b2a3fb65a1accfe52e83c2ea8b1bcef4f2ed099aa6fbcf0894bbf19b0891a2dd9702dc93fb8902db8bc9dd01d0f2b09f5ef9e7b160000501c001d3a2bb03000901c001c2e0ad03000501c001e08967f8ed228cab1edb9b14bacd09a6a306929f038ce117000601c001d71ed1230bab06001a01c001050cad0114c302000bad28d909861bdd80bee8a910d1b3bfa4ff0bf1809af5ed07c7f4bfd6d105c5e6bfe1d502c2d1bff29b01c1cabff7dd65b39bb2c32e8bd2a2cd1bd3e4c7fb099bf6eda90895f494bd0892dab8a102dcd1b1bf02dbc8e88b01d1979dd95f8ac7d765000501d301d8ed9d03000901d301c3c6bb02b7eac773f4bf67f8ed2292ad1edb9b14be9b09a7f506929f038da71f000601d301e11ed1230bad06001a01d301c2010200001a06197616041816021003060c12000b03a001b328df09861bebd4ade7b710da9981f1a10bf7a493d0f307cbf48cbf8f05c8ddd5fb8b02c3fc84958501c2b0e8f38365e8e7dadd2ea480cc931be2b3c7a509a0e6c2b7089a9cfea3089781c9bf02de89d4e102dd80c39501d285e6875fbce8c93ec3d9c91fe9cdc368000901bd01c5f8e502b7eac774b1e167f8ed22a4b31edb9b14c98509aceb06929f038ef91f000501bd0138ff1ed1230bb307001a01bd01af01000603a001bf28eb09861c88fc8be5d310ebe48789e50c83ec8586ff07d3f3a6908b05cecc82adf702c6d18cdad901c3fdbae9cf66d480ab912ed4dd9f9f1bffd1c5f909aac5ecd308a2eed1ef089fcfebfb02e0fa9ba502dfeff9a901d3e2f6e360a1aaad60000501e3018b8e8f03000901e301caddb902b7eac775aca567f8ed22c8bf1edb9b14ded909b6d706929f03929d1f000601e301bb1ed1230bbf06001901e30114890101000006161c013611190d0b010a000000030c0404194106010315131a01030e23000a0dac010bc928f509861ca1b2c4e49510fab7f688f30c8ea7f8f48907dac7fbbe9d05d3bda7add102c8eda994df01c5a7ff8cb967adaa98e72efdaab9e91c97ffefbf09b2d5a59508aa88829908a6e6b3ad02e3adabb302e2a2918f01d59b9a8560f58beb61000501bd01a783f903000901bd01cedbff03000501bd0192b368b3db22e6c91edb9b14f0df09bef106929f0394fb17000601bd01ed1ed1230bc906001a01bd01eb0100060ab101cb28f709861ca6a3e9e3ef10fdaf8ca2a90c90b3f6bd8b07dbf2bfe18705d4baaee0e302c9a695a0ad01c5ca8ce09b67bf98fbc52f85b9f2ab1c9cefc4cd09b4a596ef08abc0a5bb08a89e8eb702e3eae1e902e2dfafbd01d5c087bf6185ec9160000501c001accedb03000901c001cfc28d03000501c001a6e968c5e122eccb1edb9b14f4ad09c0c306929f0395c117000501c00139f71ed1230bcb07001a01c001e501000504bd01db02000bcf28fb09861cb086b3e3a311839db8d5950c94cbf1cf8f07dec7c8a6db05d6b4bdc78702ca97edb7c901c68ea887df67e2f6c1812f95d8e3af1ca6ceeee909b7c4faa308aeb0ebff08ab8dc4cb02e4e5ced502e3d9ec9901d689e2b361a7acdd64000501c001b7e49f03000a01c0018ea902000501c001cfd568e9ed22f8cf1edb9b14fbc909c3e706929f0396cd17000601c0018b1ed1230bcf06001a01c001da01000504bd01d502000bd128fd09861cb4f7d8e2fd118694ceeecb0c96d7ef989107dff28cc9c505d7b1c4fa9902cad0d9c39701c6b0b5dbc167f4e5a3df2f9de89bf11cabbec3f709b994ebfd08afe98fa108acc59fd502e5a3858b02e4978ac701d6aecfed61b88d8364000501bd01bdaf8103000901bd01d1f4b702b7eac776e48b68fbf322fed11edb9b14ff9709c5b906929f0397931f000601bd01951ed1230bd106001a01bd01d401000604bd01d5298109861cbedaa2e2b1118c82fba1b70c9aefeaaa9507e2c7958f9905d9abd3e0bd02cbc2b1dab301c6f4d183856898c2e99b2fae878cf51cb59dee9309bcb4cfb108b2d9d5e508afb4d5e902e69df1f702e591c7a301d6f8aae161d9cdcf60000501c001c8c4c503000901c001d3c0d303000501c0018cf7699fff238ad51edb9b1586b309c8dd06929f03989f17000601c001a91ed1230bd506001a01c001c90101000013b902000bdb298709861ccdae91e1bf1194e8bdedd90ca193e3859b07e6c6e1f7d705dca2e9f9f302ccecf5fd9d01c7daf9feab68ce8f91b52fc6b5b6bb1cc3ecedbd09c1a4a4bf08b782bfcb08b3dbe78702e7d6959902e6c9a2ad01d7e6f38f628beec16a000501c001d9a4eb03000901c001d5f2fd02b7eac777ca9969d691239cdb1edb9b15919d09cdd306929f0399f11f000501c0013ac71ed1230bdb07001a01c001b801020000139902000be7299309861cead5efdfdb11a6b3c3869d0caddbd4bba707eec5fbc8d305e29196acdf02cfc1fec2f101c9a7cbf4f769b9a7e1e92ff79289c71ce18aec9109cb83cedb08bfd4939708bcaa89c302eac6dbdd02e9b8d8c101d9c483eb62f0b0a53ec3d9c920fae5b772000901b701dad7d102b7eac778c4dd6ac2b523c0e71edb9b15a6f109d7bf06929f039d951f000601b701831ed1230be706001901b701139801020000000bf3299f09861d87fdcdddf711b7fec89ee107f6c59599cf05e7ffc2dfcb02d2978788c501caf49debc36aa4c0b29d30a7eedcd31cfea8eae509d4e2f8f708c8a5e6e308c4f8abff02edb7a2a102eca88ed501dba194c763d4f28962000501b7019ca68303000901b701dfbca502b7eac779bfa16baed923e4f31edb9b15bcc509e1ab06929f03a0b91f000601b701bf1ed1220bf306001a01b701f901000501b7010bfb29a709861d9bc2e1dcdf11c3dba184b907fbefa6a4f705ebf3e0ac9302d3fab7b6fd01cbfcd4bacb6aebfbbd9530c8acbedb1d91e7bf9d09dba2bfdf08ce86f3eb08cad798a702efacfbf902ee9d888d01dcb4caaf6497f3a13ec3d9c921b2d18b1186e9f108f7b1af04e2d4dd02b7eac77a90f96bf6f123fcfb1edb9b15cafd09e7f306929f03a2d101d6b770a93be71ed1220bfb0a9b0a970983038101e701a5694d372321150f0b070503011312e5010101b4002f0101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1307,1,true⟩],1323,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block64 (.nil))
      29 3005 0x18e3020004000601db0119a99fa3fb830f98dfc8e3b50aed8db3fdef12000c01c90103cf84bbffa506000601c3010295e98ab2e306000601bd017ea490aead05000501b8013af7a19e9505006801b3012801001b01b30118e2010cbd024bfbddebf1890aaf27db098606f3fcf2c4bb05889fedcbe702a6d4a696e901b0e5e3dabf5ccdd8e6a12a8c85ba8f19a0e9d68908b5cdf28307bb9ae6df07b8a4ceab02beb3ccf502bdb6efb901bf85ae9356eb94fd3fd78fb11cf986ff11af8499098cb9870491a5c902bdc9df69edf569c4b95dc68d1f97af1edb9b12dae908c0c7069ea302eaed01d9db70a933eb1ed1210aaf019a001901dc010cb1010400000007000601e10119fca598f5fd0fcac9c293cb0b90d98ad791078acffb94c518000601c90103daf383c7db06000601c301029cf89bde9d06000601bd010181c2a3f0d306000501b7013cb8c3f8eb05001901b2010503b9014f01ad01290ad103001a03eb01af010bdb024df4efcae1f70ad127fd09860598edebb19902ae9ad3dc9701b5a9cbeac15efdb3f4df2b968bfaf119f3d3fcf708d19bfefd07d3d7bea107d0d7dad502c6c7ea8b02c5c7f3c701c3f7f2ed5987fa8341a7fbcf1dd7fe8111e7fee709aaa3f964000502be01c5dba16cc98b6c9ec75ff8f31ffdd11edb9b13989708dcb906b2dd02f49301dfa570a935951ed1200ad12a001a048301d70103000013012a0a2d030e06021901060601090310000000140116011915035d0614010e01071a100801122c000a1893010602aa011a8af987f58b0fd3af84dfed0b96fd83b297078ecfc7fd8318000602920103dcff8190dd060006028c01029e9980d6eb06000602860101828baeeda50600050280013cdad1cccd05001901fb010506d3010a01f6010506d3010601f101c499af9704000606d3018cc99881018c928fb509000501dd0159ba9af5599795b955a291b541cce98941b38fdd3ec3d9c92eedddab1c003801c5013401001b01c5011793010d04060c151302040302010a10050103060103010101010118054ea0eb97dfa10ad728830986059be581cacf02afc597ff8101b68ff4e5e75fb3809cf92baebaa4b71a82a2fca108d68bd48b07d880a88707d4feebf302c8808dad02c6ffced101c4e6bb9b0185fee4c141cce9891de8dea711f285b109afc5ef05d7cdfb02c793876d86ad6cdbd160af85208fd71edb9b13a38108e1af06b6ab02f5e501e0a370a935b31ed1200ad701ac001a02fc01c901000902fc010601d9011a99ccf6f4990fdc94c7ac8f0b9da0fc8d9d0792cf94e5c1059edc97e48503df8afed9df24000601b501029fb9e5cfb906000601af010182d4b9e9f706000501a9013cfcdfa0af05006501a401270add03001a039501f7010bbf024ecce6e4dccb0add2889098602b0efdca1eb01b6f69de18d5fe8ccc5932bc6e8cdfd1a90f1fbcb08dafba99907dca991ed07d9a5fd9102c9b8b0cf02c8b7a9db01c5d583c959ecbbe741f1d6c31df9becd11fc8bfb5a000501f101a3d28b02b7eac76dc3cf67f8ed20a1dd1edb9b13adeb08e6a506b9f902f7b701e1a170a935d11ed11e0add2b001a039501bb010303000709b1010601f2011aad928af3810fe7f1a091e70ba5d0f2b1a50797f9a5f0e905a2d0b5b0cd03e1f0a690b724000601ce0102a19096f0a106000601c8010183b5f3908f06000501c2013daa9c908705001901bd0107a9f7bfc705000a01b80102b8d2bfed05000501b30101c69ac8a501bbcb8cdb018e81bba30f003d01a4012c0ae503001a02f801d3010bab024f87b6a0d9830ae52891098602b2d38cd0a301b7fed4b09560b087d08b2be7a6b0851aa4b0d08308e1baf08107e28a9ef507df84e9b902cbae8aa702caaca39301c6e8b9b15aafbcff42a2e8bb1e8fe9d51289bfb35a000501d401a6eac302b7eac76e95a767f8ed20b9e51edb9b13bca308eced06bee102f9cf01e2c970a935f91ed11e0ae52b001a02e701a901000502e7010601d9011ad98dd7f0ab1082a1e7f6cd0bb8bcdcc2b707a3f88caaa305abb5f7fcef03e8949eebbd02b6d2d9b8e102a4f2c5da8b01bab1cfa28701859194868561d0ecc8d93e90c58bad4600650193012701001b0193011687010b8f02508ba987d1810af728a309862cb0b1acd71ad09dce8108f089efab07ef84dca707ebfa9d9302cfd6f48d02ced3b4b101c9b492bb5bc69fd53e000501cf01c28ac703000901cf01ae81c102b7eac76fcd8d67f8ed20eff71edb9b13dce108fbcf06929f02fec51f000501cf0136d31ed11b0af707001901cf010b8301030000000b8128ad09861af1c490eeed1090f5d6f5db0bc2f8d0afc107aacce1d8b505b0a79cfcc903ebd2f08feb02b8eef5f2e702a6fec3a38d01bbdc93c4f101868afbd5e362aa96b6af2cd8fec7a11ae8cbf7c708f899a7ed07f69e8cd107f390e4c502d28a849b02d185cc9701caecb5dd5c9a81933ec3d9c91ede80b10182000901e601b2808702b7eac770b39b67f8ed218e811edb9b13eee70983e906929f0381a31f000601e601851ed1260b8106001a01e601df010100001f0220120114040c04030202010e0a1a16011218000803a901ab02000b8f28bb09861b93dd93ece310a5b7f2a7d50bd1ccbfaecf07b3f6bfcc9b05b792d0e2c703f0c4958fc502bbfceac48902a9f5d9bcc301bdcaf38f9f63a79de9c12d91ead2ef1b8ad9cba90983c8c3e30880a883bf07fd96e28b02d5b8819502d4b2a0d901cceeb3f35d8fa39d70000501c701858bdf03000901c701b7cae903000501c701c29567f8ed21b88f1edb9b148889098fa706929f03858d17000601c701cb1ed1250b8f06001a01c701aa0102000001070081000b9328bf09861b9dbfddec9710aba69edac10bd5e4bac0d307b6cbc891ef05b98cdfc8eb03f1f6e8eaf102bceec2dba501be8f8eb6e363cafbaefd2da289c3f31b94b8f5c50986e8a797088398ca83088086989f02d6b2ee8102d5acddb501cdb88ee75db0e3e971000501dc0190a1a303000a01dc01978502000501dc01eb8167f8ed21c4931edb9b148fa50992cb11000501dc019901000601dc01df1ed1240b9306001a01dc019b010100000812400d0e031927050401010c12000906b601159502000b9528c109861ba2b182ebf110ae9db4f3f70bd7f0b889d507b7f68cb4d905ba89e6fbfd03f2d092d8c702bda7aee6f301beb19c8ac563dcea91db2daa98fcb51b99a8cad30988b898f10884d0eda50881bdf3a902d6f0a4b702d5e9fbe301cddcfca15dc1c48f6b000501c60195ec8503000901c601b9fd9302b7eac771ffb767f8ed21ca951edb9b1492f309949d06929f0386df1f000601c601e91ed1240b9506001a01c6019401020000158702000b9928c509861bac93cceba510b48be1a6e30bdc88b39bd907bacb94faad05bc83f5e2a103f482e6b3f302be9986fe8f01bef5b7b2896480c7d7972dbab7edb91ba387f4ef098bd7fca50887c1b3e90884ada9bd02d7eb91a302d6e4b8bf01cea6d7955de384db70000501c301a181c903000901c301bbc9af03000501c301a8a367f8ed21d6991edb9b149a8f0997c106929f0387eb17000501c30137fd1ed1240b9907001901c301158602000503a3010b9f28cb09861bbae7bbeab310bcf1a3f3850be2acabf6df07becae1e2eb05befb8bfbd703f68ee3fcf502bfc3cba0f901bfdbe0adaf64b693ffb12dd2e696ff1bb1d6f4990990c7d1b3088bea9dcf0888d4badb02d9a3b4c502d89c93c901cf959fc35e95a5cd67000501e001b1e1ef03000901e001bdfbd902b7eac772e5c567f8ed21e89f1edb9b14a4f9099cb706929f0389bd1f000601e0019b1ed1240b9f06001a01e001f1010100001008150514030116140104011818020c0a011218000701cb0114d702000ba728d309861bceaccfe99b10c8cdfcd8dd0beadca29ae707c3f4f2ee9305c2efa9c89f03f8f48bb3cd02c1a6fbcfb101c0e496fcb764fdcf8aa92df3a3f9871bc595c8d1099787989b0891cbaad7088eb3a78302db998e9d02da918d8101d0a8d5ab5ed8a6e53ec3d9c91fc88cf71186e9f108f7b1af04c1949102b7eac773b79d67f8ed2280a71edb9b14b3b109a2ff06929f038bd501d6b770a938c31ed1240ba70a9b0a970983038101e701a5694d372321150f0b070503011314d6010201c400330101000100
      (by decide) ⟨661, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block66 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1307,2,true⟩],1711,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 149 0x100100055f0110810200050601f30100050601e90100050601e10100050601d90100051d01d10203262215032808030f0501010c050fcf020300000fbb1800050601b30100050601af0100050601ab01000506019d010005060191020100000f850700051e01fb0205110201270405141b0118131101040810050200000eeb1900050601db020100000ed502010900450101000100
      (by decide) ⟨855, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block67 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1307,2,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block66 (.nil))
      36 299 0x11fb0203041704131d150304111b0c06070e0511f91500053b01f3021d011e0e091801110205121d010d0408101300053901d50100055201cd020113061602164a270801180e170107010201120511cb1800052f01c30201021902101d621a0f0108250b010e0502000011bf020101010e4b041506160b080502010e0511bd2a00052301b70100050601ab0201000011a702180e0a1602300427080f03040c0511a518000521019d020601010202193f080112064502010f080130181404011605119b02030000118b2200050601e70100050601dd0100050601d70100051f01d3021231011854370c0f020c010506010e0510d11400052701ad0100050601a70201000010a5020d06280801111d010112061601011702100510a302030000109502012400450101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block68 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1307,2,true⟩],1451,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block67 (.nil))
      36 239 0x14cd0211050228180811031a020f0904090b01100502000014c70201000014b302021206180e0718031107180216010e0514b102030000148d3900052001ef0205031703301601010e040512090b05040102120502000013e91b00050601df0100050601d90100050601cd0100050601053701139b0200050601fd0100050601e90100052501cb020f091817011701040f02030e0a1305020a070501140512c90203000012bd2000050601b50100053301a7021b080116020f03150816020110082e03100512a5020403300f0504040d0304151b0d0605011005040000129502010000128b02013600450101000100
      (by decide) ⟨725, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block69 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1307,2,false⟩],1309,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block68 (.nil))
      30 306 0x19970210180919111819030101270901010e0519950212062f1a11061727020205030c05199102050000198b026e04060e07031107181105020e1f030e040201010102160519890203000018e74d00050601b5020100001799020b08041301041a1401190131020b0804100502000016fd026e0711070318181601011204021502010e0303020201160516fb3a00051701d90210071122181314051b0110090c0516110005018401168b0200050601e50201000015af0210040616192905030e220c0101070202100515ab1c00051701a10202180e1e04110106042c15040c05159f1200051f01990271041b110716130403150317010e0201040102011405159702030000158b2000050601f50201000014db021b012904021915140102030125010a01100514d702031e003b0101000100
      (by decide) ⟨654, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block70 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1307,1,true⟩],1711,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 149 0x10010005630110810200050601f30100050601e90100050601e10100050601d90100052101d1022c24121009020201181601040d07010110050fcf020300000fbb1c00050601b30100050601af0100050601ab01000506019d010005060191020100000f850700051a01fb02380915040c0b3309040407010c050200000eeb1500050601db020100000ed502010900450101000100
      (by decide) ⟨855, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block71 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1307,1,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block70 (.nil))
      36 300 0x11fb0204020404010115380e170747550c1603100511f91700053901f302060116090e03181104031503210706010101121500053701d50100054e01cd02164b110402140f0c010a030408010e0511cb1400052f01c302010204141c760c08060b00050187010404100502000011bf021b331a040d010501133401010c0511bd1a00052501b70100050601ab0201000011a7022d1b0118041201013003030a01080e0511a51a00051b019d02053013011813030101181305110301041005119b02030000118b1c00050601e70100050601dd0100050601d70100052101d30218181104012b05010118180907010701100510d11600052901ad0100050601a70201000010a5020c070304180c0c0b2002032e010110070101120510a302030000109502012600450101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1303component_03Block72 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1307,1,true⟩],1451,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block71 (.nil))
      36 231 0x14cd02120204010a0e172a07170b0e090b010101021500053d0114c70201000014b302100a1c2a18101008080501010c0514b102030000148d1f00052001ef02080501220d012b0401151b02070108030103120502000013e91b00050601df0100050601d90100050601cd0100050601053101139b0200050601fd0100050601e90100051f01cb02130805230c3111130b01021402010e0512c90203000012bd1a00050601b50100053101a70205025b010118171507010a0512a5022907180b0a0201160211060111041b09090303011405040000129502010000128b02013400450101000100
      (by decide) ⟨725, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block73 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,false⟩,⟨1307,1,false⟩],1309,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block72 (.nil))
      30 304 0x1997020a0404120a19010a0c0c071f18190e0519950206010a0b01430418190b010f0c05199102050000198b020e040c02121b181a120601180a0602030103120519890203000018e74900050601b50201000017990204080302181308126316030a080616021207120502000016fd020b0d15040a0e1829041b100206010e0516fb3400051d01d9020b0b01130712063012040217010a07010403120516170005018601168d0200050601e50201000015af02120d010a241a43030204050801070e0515ab1a00051d01a102161a12050116020a07070b070617011204031205159f1800051f01990219060116021106012906010623071002030101021405159702030000158b2000050601f50201000014db021a0501131d231e071809090401020e0514d702031c003b0101000100
      (by decide) ⟨654, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_03Block74 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,false⟩],1369,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,false⟩],1305,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_03Block60 (.cons rankEight1155Head1303component_03Block47 (.cons (rankEight1155Head1303component_03Block34 hcut01) (.cons rankEight1155Head1303component_03Block33 (.cons rankEight1155Head1303component_03Block32 (.cons rankEight1155Head1303component_03Block73 (.cons rankEight1155Head1303component_03Block69 (.cons rankEight1155Head1303component_03Block65 (.nil)))))))))
      29 816 0x13020102130517010e08021814032603040202011415000516011a201106031818180a0e0e040401010110000013000a03d3019102000300060286011995da8ffc9b0f8d82effddd0ae4ddbdd9e712000c01f40103cc9f94c8cd06000601ee01029492d991fb06000601e8017dc2d7889505000501e3013ac9e4aebd05001901de0107a9f7bfc705000a01d90102b8d2bfed05000501d40101bda7c6e701bbcb8cdb0187d1b1b101879ca0a50185fee4c156a893e55686abe955a291b525003c01b301310aa703001a03a80190010cc9024bc18eaff4d10aa727d3098606eed2e1b9930584abcfff9f02a4f0f5e8b101afddad8bb75c869ddba929ebc7d887198dab81d108af8eab9b07b5b9d9d707b2c5e28302bcbdf39d02bbc1f68101bdf1f8ab56a893e53fa5fdb91ce2dbf711a1d0e10985b6bf048e8d9102bbd4d7699c9d68f3815cfdf51effa71edb9b12ccb108b9ff0699bb02e8d501d8b370a933c31ec5210aa70199001a03a801c8010400001407020114121e0215020218012402050501121800090393011985020004000601db01199acbb4fbf50f8ffa8697930ae6e9bba2e912000c01c90103ccf8beb6a306000601c3010294c8a5ba9506000601bd017ddb85b1db05000501b8013ad593cab305006801b3012801001b01b3011984010cc7024bcfe29ef3df0aa927d5098606effda5dbfd0585a8d7b2b102a5a9e1f3ff01afffbadf995c988cbe8729f3d790c919929ad6df08b0de9cf507b6f1fcf907b3fdbd8d02bcfba9d302bbff94af01be96e5e556b8f48b3fb2a1f71ce8a6d911a4fdcf09879791048ef39f02bc91f969b0d36987af5d8ffb1f85a91edb9b12cfff08bbd1069ad502e99b01d8dd70a933cd1ec5210aa90a9b0a970983038101e701a5694d372321150f0b07050301130cc2010401b7000c01950116d10200050601b702010000169d021a0501290105012805020118220f0e05169b0203000015fb2000050601b302010000158d020101151b700f0b06131b0202080d01011005158b0203000014db02090402020301bb03020a08050121010b020101123700051801cd0203020117011802080c02710401191220100502000014c70201000014b902012100370101000100
      (by decide) ⟨652, rfl⟩ (by decide +kernel)
end

theorem rankEight1155Head1303component_03_closed (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,false⟩],1369,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,false⟩],1305,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankEight1155Head1303component_03Block74 hcut01)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H4_R1_H1_R2.H1 := by
  change (rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1303,1,false)] 1369 3 (10^21)) → rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1303,1,false)] 1305 3 (10^21)
  intro hcuts
  have hcut01 := box_closedBelow_iff_raw.mpr hcuts
  exact box_closedBelow_iff_raw.mp (rankEight1155Head1303component_03_closed hcut01)
