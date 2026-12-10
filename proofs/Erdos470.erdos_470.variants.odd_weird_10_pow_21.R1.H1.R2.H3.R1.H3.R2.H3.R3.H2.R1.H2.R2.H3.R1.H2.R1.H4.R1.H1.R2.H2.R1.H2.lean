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
  private theorem rankEight1155Head1303component_01Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,false⟩,⟨1613,1,false⟩],1615,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      11 657 0xd3701870209010433281d02010d2003010c050d85020300000cfd18001226010d8f02000506018d020100000d85020109000504810101010011059a010cd32cb1098603bbd4f8b3b3028a99aed285018bb7f9fa9b3fb0daabf52683cfe7930cd6c5a2b10b9e9fc4e50989eabfdf03dfb596f70383a3bff5029fd38de10182dffacf4dbaa6b1298befd7158ff3990b88aa870583e4c90382a2df019fb1f77290f92685d325f3cd16e9e56d000701a201bad902000601a2019f1ec51e0cd306001a01a2018d01010000000cd52cb3098603bc9b8bfff5028ac3bab393018bce808ecd3fbadd92a32689d1be950cd8c5ea870ba082fab3098ba29ae903e080fe910383e0dea302a080cbd70182f4d0f94dc6c6872992afb115939edf0b8a8a810584caaf0382dfe9019fcb9172a2ff268bd525f3cd16edb373000701a901bb9f02000601a901a91ec51e0cd506001a01a9018b01010000010700810d8502000cdb2cb9098603bdedc6e5bb028bc1ddd6bd018c9092cbe33fd8e5c5ad269bd6c39b0cdec7c1890ba5ad9b9d098fc9ac8703e1e4b3df038598b9ad02a18985b90183b2d3f74deba58929a5eebf159da1b10b8fa9ef0586fbe10384978701a096df72d991269ddb25f3cd16f89d7a0007019f01bcf1020006019f01c71ec51e0cdb060019019f010d84010200000cfb02000ce52cc30986028d9498bc83018cfeb1b1dd408af3c59326b9def6a50ce8caa7b70bae9ea7a30996dff3b903e4dfb7e10387cad19302a2ecbb8701849a83c94ea8c3b729c6ad8115adfb8f0b9889d1058af8df0386c8b901a194e173b3af26bbe525f3cd178aa30d8fd3068feb03bfcf01d5e36ffd3ff91ec51d0ce50ccd0a970983038101e701a5694d372321150f0b07050301130cfa010201a300130101000100
      (by decide) ⟨807, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,false⟩,⟨1609,1,false⟩],1611,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      13 816 0x14430105310181021105011119171b021b25030302040e050cff0203160016300105060193010005060191020100000d8b020100000cff02010f001406cc010d9902000ccd2ca7098607ca83fe8de703b8f696b4e90288c6f3ecbf018ac9db94a13efeccac8f25e5c7b4890cccc2bc830b95aeb8df0985c3aec103dcba92f50381ebe4eb029defd8930181f8cafd4d95c7af28ebb1951585f0c70b838a990581b3970380ebc1019eb3f571dae725f3cd25e7c916defb0aab95068feb03b9870180000601a801811ec51f0ccd06001a01a80198010005058f010cd32cad098607cdd1ecbdf903bac88eb3b70289c4ef85a1018b8bd8d1ff3f9ccb99d125f7c6dc970cd2c29edd0b9ad781810989eabfdf03de9d80ab0383a3bff5029ef7e6cd0182b6baa34dbaa6b128feea8b158ff3990b88aa870583e4c90382a2df019effab7290f92685d325e7c916e9e573000701a201bad902000601a2019f1ec51f0cd306001a01a2019101000601a201d52caf098603bb8e8bddd10289eeedb897018ba1d7e6c93fa6cae8e725fdc6bef10cd4c294fb0b9cb9eeb7098ba29ae903dee8cfbd0383e0dea3029fa5968b0182cb8a854dc6c6872985a7dd15939edf0b8a8a810584caaf0382dfe9019f98bd72a2ff268bd525e7c916edb36c000701a201bb9f02000601a201a91ec51e0cd506001a01a2018f01010000000cdb2cb5098603bce083dc9f028aece8d0f9018be3d5a4a73fc4c9d6a9268fc5e6ff0cdac1f7d50ba1e2b6d9098fc9ac8703e0cbbcf3038598b9ad02a0ada4c5018388f9ab4deba5892998e0d3159da1b10b8fa9ef0586fbe103849787019fe3f372d991269ddb25e7c916f89d73000701a301bcf102000601a301c71ec51e0cdb06001901a3010d8901010000010700810cff02000ce52cbf0986028cbee0cfc7018cd1d18b993ff6c7e29726adc4d4c10ce4c1c6eb0baad0d9e70996dff3b903e3c5c8cd0387cad19302a29091fb0183f088954ea8c3b729b994ed15adfb8f0b9889d1058af8df0386c8b901a0e1cd73b3af26bbe525e7c9178aa30d8fd3068feb03bfcf01d5e36ffd3ff91ec51d0ce50cc90a970983038101e701a5694d372321150f0b07050301130cfe010201a700170101000100
      (by decide) ⟨805, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,false⟩,⟨1607,1,false⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      14 962 0xda102000506019d01001738018301001a38010506019b01000506019501000506019301000506018d0202000606e2010101001607fb010d9f02000cc92ca1098607c6b68fddd503b7a49eb69b0287c8f8d3dd018a87ddd6c33ee0cdbecd25d3c88bfb0cc6c2d9a90b9085f0bd0982d3f8ad03dad7a5bf0380f1a88f029ce7c9d90181badbd74cfd888328d7f89f14ff99bb0affcaa504ffe7cb02fff1ad019de8bf71b6db25e7c925e1c716d7df0aa7f1068feb03b7fb0180000501ab013eed1ec51f0cc907001a01ab019e010200000d9b02000ccd2ca5098607c8e9d2ff8903b8b082e8a702889ce88bb1018ab3d4ffef3ef4c9c5e125dfc5dd870ccac1f4ad0b93cb83910985c3aec103dbeeabdb0381ebe4eb029dc29a9d0181e3f4d34d95c7af28e4f1bb1585f0c70b838a990581b3970380ebc1019e9adb71dae725f3cd25e1c716defb0aab95068feb03b9870185000601a801811ec51f0ccd06001a01a8019a0100050591010cd32cab098607ccb6f7f19703ba81d9b3b902899acf9eef018af5c7fdf13f92c3d0bf25f1c296d90cd0c0dcf30b98f2df8f0989eabfdf03ddd0f5850383a3bff5029eca93830182a1da8d4dbaa6b128f8a7a5158ff3990b88aa870583e4c90382a2df019ee6857290f92685d325e1c716e9e573000701a801bad902000601a8019f1ec51f0cd306001a01a8019301000601a801d52cad098607cdd0d9c1f103bac7cbccbf0289c4c6fad9018b8bc3d2c73f9cc1d48925f7c0ff9f0cd2c0aab50b9ad5a8b9098ba29ae903de9cb8930383e0dea3029ef7bba50182b6a6cb4dc6c68728fee3f315939edf0b8a8a810584caaf0382dfe9019eff9372a2ff268bd525e1c716edb372000701a201bb9f02000601a201a91ec51f0cd506001a01a2019101010000000cdb2cb3098603bc99a297d1028ac2ae8e97018bcdb6d0c93fbabbdee72689bdb8f10cd8bf92fb0b9ffd84b7098fc9ac8703dfff81bd038598b9ad029fffb48b0182f48c854deba589299299dd159da1b10b8fa9ef0586fbe103849787019fcabd72d991269ddb25e1c716f89d730007019f01bcf1020006019f01c71ec51e0cdb06001a019f018b010100000d8102000ce52cbd0986028c9484d9a9018cbba0f7f73fecb1f0d926a7b7c3cf0ce2bd96c50ba8e9f3890996dff3b903e2f8d1830387cad19302a1e1fdb50183db8abb4ea8c3b729b2c8e315adfb8f0b9889d1058af8df0386c8b901a0c88373b3af26bbe525e1c7178aa30d8fd3068feb03bfcf01d5e36ffd3ff91ec51d0ce50cc70a970983038101e701a5694d372321150f0b07050301130d80010201a200190101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1601,1,false⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      15 1161 0xda90200050601a70100052201a302240c18090501020501190b010c0c02010204030114050200000d9b1d0005060199010005060193020100000d890208001209d0010b02fc01c72c99098607c1cf899aed03b58cd5d2830286a199e4b50189afef83eb3eb8d5b0a525bbcce9e30cbec4a3a10b88fbcb9509819c9da303d8a999870380b489e1029bb2a8d10180e8a9df4cf0e8ad2af88df514fbedf50afdeaab04ff81e502ffb4a3019d848771a4d525e1c725cfc116d4910aa69f75000501a801b501000601a801e31ec51f0cc706001a01a801a701000606f401c92c9b098607c2e8a1adc303b5d2a6b7cd0286cafdbafb0189c5e098e53ec2ced18b25c1c8e3ed0cc0c2f6cf0b8adda89b0982d3f8ad03d8f4b8890380f1a88f029bdfbb9f0180fcecb14cfd88832afef9bb14ff99bb0affcaa504ffe7cb02fff1ad019d9d8971b6db25e7c925cfc116d7df0aa7f1068feb03b7fb7b000501d4013eed1ec51f0cc907001a01d401a5010100001c01140430010e0104280d080704020410000000170d18093a20120201090c0101020e28000a06c3010ccd2c9f098607c59ad1d2ef03b6ddc882e102879ec4e8870189f1c2c2d93ed6c192d725cdc0d8810cc4c09dab0b8ea0e2a70985c3aec103da8af68d0381ebe4eb029cb9e0bb0181a5f1d54d95c7af2b8cd0c71585f0c70b838a990581b3970380ebc1019dcf8d71dae725f3cd25cfc116defb0aab95068feb03b9877c000601ab01811ec51f0ccd06001a01ab01a1010100000d9b02000cd32ca5098607c8e69a8af103b8aebab3bf02889befebd9018ab39681c73ef4acf58925dfb4c69f0ccabc97b50b93c5f9b90989eabfdf03dbecd3930383a3bff5029dc198a50181e3b9cb4dbaa6b12ba19399158ff3990b88aa870583e4c90382a2df019e9a937290f92685d325cfc116e9e57c000701ab01bad902000601ab019f1ec51f0cd306001a01ab019a010200000d9902000cd52ca7098607c9ffb29dc703b8f48b99890288c5d3c29f018ac98796c13efea695ef25e5b0c0a90cccbaeae30b95a7d6bf098ba29ae903dcb7f2950383e0dea3029deeaaf34f000601a201c6c6872ba7fedf15939edf0b8a8a810584caaf0382dfe9019eb39572a2ff268bd525cfc116edb327000701a201bb9f02000601a201a91ec51f0cd506001a01a2019801020000000cdb2cad098603bac4fdc9e70289c2fec5f1018b8adad5af3f9c91f8a125f7a4aec70cd2b6e4ed0b9accedd1098fc9ac8703de99cf9b038598b9ad029ef5e2dd460005019c014deba5892bbcc1b1159da1b10b8fa9ef0586fbe103849787019efe9b72d991269ddb25cfc116f89d280007019c01bcf1020006019c01c71ec51e0cdb06001a019c0191010005019c010ce52cb70986028b93f0f6cf018bf890be913fcdf09c9f26959090f90cdcb085d30ba3b5beef0996dff3b903e191eaa50387cad19302a0d7bfe301a490dd934ea8c3b72bdedb8f15adfb8f0b9889d1058af8df0386c8b9019ffba573b3af26bbe525cfc1178aa30d8fd3068feb03bfcf01d5e36ffd3ff91ec51d0ce50cc10a970983038101e701a5694d372321150f0b07050301130d8701010199001b0101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,false⟩],1603,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_01Block2 (.cons rankEight1155Head1303component_01Block1 (.cons rankEight1155Head1303component_01Block0 (.nil))))
      14 520 0xd8702070d3b0d0405010128080a030202070110050d85020300000d8102260b1206290202030d0b100812070e050cff020332000812010d85020100000cff08000802e8010601a9010d8502000cd52cb9098603bdeeccb3ab028bc2adebcd018c90bccad33fd8f8d0bd269be1fd8b0cdecba9d90ba5b0ccad098ba29ae903e1e5c48f0383e0dea302a189dc890183b2fba74dc6c68729a5faef15939edf0b8a8a810584caaf0382dfe901a0978f72a2ff268bd52685d316edb371000701a901bb9f02000601a901a91ec51e0cd506001901a9010d8401020000010700810cff0c000501c301bf098603bfc1ebb3a5028cc18d9ee3018cd2eec6fd3ff78fabf326adefcdc50ce4cfef970baaddb28329000601bd01e3c9e68104000701bd0192d6e70183f19be908000501bd01b9c3a103001201bd01e38102000701bd0185d302001501bd011e0cdb0cd305001801bd01fe01000801bd01130a010101000601a3010cfd02000cdb2cc10986028cebc7e1c5018ce98d9adb40819da3b526b3f7fbd30ce6d2d3f10bacc2e4a5098fc9ac8703e496a1b7038598b9ad02a2c0c7a1018486898f4deba58929c08a97159da1b10b8fa9ef0586fbe10384978701a0fcb772d991269ddb268bd516f89d0d8fd3068feb03bcf101d5e36ffd3fc71ec51d0cdb0cd50a970983038101e701a5694d372321150f0b07050301130cfc0102019d00190101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1597,1,false⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      17 1273 0xdb50200050601ad0100050601ab0100050601a70100050601a101000506019d020103000508ac010100000d8d020600200ae7010cc12c8f098607bbd190bdbf03b2b0c1d6910284d0a7b3d70188c2b99b893e86f78ca7259de187b10cb4cb82bb0b8092f9f708fcf58c8503d5b0fdfd02fefcaed70299d0cbcb018081dcc54ccc89ab2ad5f49714f1eba30af8cabd04fcd0b302fdfd85019c86fd70eec325cfc125c3bd16c9a70aa1a9068feb03b5e37c000601af01c51ec51f0cc106001a01af01b3010103000705ad01ad02000cc72c95098607bf9bc5f9b903b480f19ff70285cdaaace1018983f7dabf3ea4d9a99125afcf98d70cbac5889d0b85b6b8c109819c9da303d79292eb0380b489e1029ad7d88d0180bf90e34cf0e8ad2aeab0a114fbedf50afdeaab04ff81e502ffb4a3019cd1eb71a4d525e1c725c3bd16d4910aa69f79000501ab01b501000601ab01e31ec51f0cc706001a01ab01ac01000505ad01ab02000cc92c97098607c0b4ad8db703b4c6abe3990285f780d58f018999e1efd13eaecfb2df25b5c99eb90cbcc38a930b8797cdaf0982d3f8ad03d7dd99e50380f1a88f029b84dca30180d3cced4cfd88832af199cf14ff99bb0affcaa504ffe7cb02fff1ad019ceae571b6db25e7c925c3bd16d7df0aa7f1068feb03b7fb7f000501a8013eed1ec51f0cc907001a01a801aa01000605a701cd2c9b098607c2e5fbb5b303b5d1a0e9dd0286caada5eb0189c5b699f53ec2bbc5fb25c1bda9fd0cc0bf8dff0b8ad9f78b0985c3aec103d8f3a7d90381ebe4eb029bdee4cf0180fcc5814d95c7af2afeecab1585f0c70b838a990581b3970380ebc1019d9cd971dae725f3cd25c3bd16defb0aab95068feb03b9877b000601ab01811ec51f0ccd06001a01ab01a5010100000d9f02000cd32ca1098607c6b0b0f1ad03b7a1d0b3c30287c7b09ef5018a86f4d9ab3ee09de2e525d3abbba30cc6b993e10b8ffdb5d50989eabfdf03dad4bcc70383a3bff5029ce5f1914f000601af01baa6b12b93a8b5158ff3990b88aa870583e4c90382a2df019de7c77290f92685d325c3bd16e9e527000701af01bad902000601af019f1ec51f0cd306001a01af019e01020000010700810d9d02000cd52ca3098607c7c99885ab03b7e78af6e50287f186c7a3018a9cdeeebd3eea93ecb325d9a5c1850cc8b795d70b91decac3098ba29ae903db9fc3c10383e0dea3029d92f5a753000601a501c6c6872b9a91e315939edf0b8a8a810584caaf0382dfe9019e80c172a2ff268bd525c3bd16edb327000701a501bb9f02000601a501a91ec51f0cd506001a01a5019c010200000d9702000cdb2ca9098603b9b7bac0cb0288ee89c0ad018ade9dadf33f87f6899d25eb93d2ab0cceb19bb90b9782898d098fc9ac8703dd80d8af038598b9ad029e9a81e949000501a2014deba5892baecded159da1b10b8fa9ef0586fbe103849787019ecbaf72d991269ddb25c3bd16f89d28000701a201bcf102000601a201c71ec51e0cdb06001a01a2019601020000000ce52cb3098603bc92df90f5028abeb98a93018bcbb097cd3fb9c4b9a32688f5ef950cd8a7a5870b9fe7f1b30996dff3b903dff7fb910387cad193029ffb96d701a3dc9ec74ea8c3b72bd0dcd315adfb8f0b9889d1058af8df0386c8b9019fc89173b3af26bbe525c3bd178aa30d8fd3068feb03bfcf01d5e36ffd3ff91ec51e0ce50cbd0a970983038101e701a5694d372321150f0b07050301130d8b010101a5001f0101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1583,2,false⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      20 66 0xdc90200050601c50100050601bd0100050601bb0100050601b70100050601b10100050601ad0100050601a701000506019d020100000d8702010900250101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1583,1,false⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_01Block6 (.nil))
      21 1526 0xdc902000cbd2bfd09860a88be98ea9d07b0f1f089d103adbfb2f8df0281d99ec8b90186fdfddce73dadd0b5e924e896d3bf0ca2dcf1950af0a8be9908fa85d5f103d08dbfb302fe81f1fb0296bba6857ec9bfeb4cb3c9ff2a98bff914eb94970af58ac904fb84e702fd82f1019aa6b370cab725c3bd2599af16c28b0a9e85068feb03b4d70185000601ad01b11ec5200cbd06001a01ad01c8010006048701c12c8109860a8bdba4ada107b3a0e7bae503aec98c8f8b0282abedd5ed0187a9a188b33dc1a6a6dd24f3fdb0eb0ca6d4baf90af3e6eecd08fcf58c8503d1a2a4ef02fefcaed7029794c9a97ef28a874ccc89ab2aa683ad14f1eba30af8cabd04fcd0b302fdfd85019ad7ef70eec325cfc12599af16c9a70aa1a9068feb03b5e30180000601ab01c51ec5200cc106001a01ab01c3010005048201bd02000cc72c87098607b6e79ac4c303b097d1f0cd0283a7e4a9fb0187ea9689e53ddee7908b2585d7bced0cacc7e9cf0af984b79b09819c9da303d381bd890380b489e102989abe9f49000601af01f0e8ad2abaa8bb14fbedf50afdeaab04ff81e502ffb4a3019ba28971a4d525e1c72599af16d4910aa69f2a000501af01b501000601af01e31ec51f0cc706001a01af01bc010009048201bb02000cc92c89098607b7fed69d8d03b0dcbebbe30283d18bf0d50187ffe7dfcb3de8d288c5258bcaebc30caec3cec10afae3cfb50982d3f8ad03d3cbefe70380f1a88f0298c78ff149000501a8014cfd88832ac18a9514ff99bb0affcaa504ffe7cb02fff1ad019bbae771b6db25e7c92599af16d7df0aa7f1068feb03b7fb31000501a8013eed1ec51f0cc907001a01a801ba01000605ad01cd2c8d098607baadcdcea103b1e697d28f0284a3dafe890188ab8b8b973dfca7f9b92597b1c8ef0cb2bb98a50afea1ffe90985c3aec103d4e0d5a30381ebe4eb0299a0b39545000601ab0195c7af2acecdc91585f0c70b838a990581b3970380ebc1019beca371dae725f3cd2599af16defb0aab95068feb03b98730000601ab01811ec51f0ccd06001a01ab01b501000505a701af02000cd32c93098607bdf480d7ff03b3b4ddb3d102859fd1d2970188ec808cc93e99e8e2e725a98bd4f10cb8aec6fb0b83bfc8b70989eabfdf03d6bfedbd0383a3bff5029aa6a88b49000601af01baa6b12ae2f2d7158ff3990b88aa870583e4c90382a2df019cb6bd7290f92685d32599af16e9e527000701af01bad902000601af019f1ec51f0cd306001a01af01ae01020000010700810dad02000cd52c95098607bf8bbcb0c903b3f9c9fee70285c8f998f1018981d1e2af3ea3d3dba125aeff83c70cbaaaabed0b859ee0d1098ba29ae903d78aa09b0383e0dea3029ad2f9dd53000601ab01c6c6872ae9d4b115939edf0b8a8a810584caaf0382dfe9019ccf9b72a2ff268bd52599af16edb327000701ab01bb9f02000601ab01a91ec51f0cd506001a01ab01ac010200000da702000cdb2c9b098607c2d1efbaa703b5c88fe0a90286c4efecff0189c2c6e3e13ec194c4cf25c0d98fc90cc09ddac30b8abca99f098fc9ac8703d8e9b8b5038598b9ad029bd8eed34f000501a2014deba5892afdf9bf159da1b10b8fa9ef0586fbe103849787019d99b572d991269ddb2599af16f89d28000701a201bcf102000601a201c71ec51f0cdb06001a01a201a601000502bb010ce52ca5098603b8a0aed897028893b5cec1018aaedf90df3ef2ab9ef125de99f8f70cca88d2fd0b9398a2a10996dff3b903dbddb68b0387cad193029db886ed4000050199014ea8c3b72b9fe28115adfb8f0b9889d1058af8df0386c8b9019e958b73b3af26bbe52599af178aa3280007019901bfcf0200050199013ff91ec51e0ce507001a0199019b010100000d8702000cf92cb90986018c878feadb3fd4d8d3b526999bcbd30cdddec3f10ba4d094a509a58d829d03e1c5b1b7038caf80df02a0f6b7a101a2a4c3bd4fa380932be3b38515cfaecb0ba9c9950592f2db038bab9d01a08cb774e7eb26f7f92599af17aeaf0d8fd3068feb03c58b01d5e36ffd40dd1ec51c0cf90caf0a970983038101e701a5694d372321150f0b07050301130d860102019c00270101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1303component_01Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,false⟩],1585,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_01Block4 (.cons rankEight1155Head1303component_01Block3 (.cons rankEight1155Head1303component_01Block5 (.nil))))
      19 153 0xdb50200052301af021e01090f014302020110082302030104030112050dad1800052d01ab01000b5701a101000521019f021009070730110803020407300e08010210050d9d020300000d971c00052a018d0100225a010da90200050601a70100051e01a30220181808091b0201191105010102160110050200000d9d190005060199010005060193020100000d8902010900230101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1579,1,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      24 1746 0x60cbc01af2beb098609f9fba4fccb07a69ed6ecb703a8d3e1d49901fee5bacc8f0185bb9ed8d13cd58df9df24b388afb90c9182e5930ae0cfe4af08efffd8ab03caeff6e502fad59db90293a9c7a37d92f1ed4bddeca529dbd0cf14d3e3ad0ae8eaf304f5bc9d02f9d7ab0198c7e56fcc8d2599af258dab16a8e90a92c7068feb03b0ed0180000501db013deb1ec5200caf07001a01db01dd010100001102022112290301010101210e0117021000000020022e0418131d1003040106060a0201102a000a0dbd010cbd2bf909860a859db9d6d107aec0a1e1d503acb4bdf29b028185f1f7dd0186d2a9b2c33d99e4a2cd24dca2c7fb0c9ee0eda90aece694bd08fa85d5f103cef7b1bf02fe81f1fb0295e19dd97ea0c7d74cb3c9ff2a8aed9d14eb94970af58ac904fb84e702fd82f10199f4bf70cab725c3bd258dab16c28b0a9e85068feb03b4d70181000601b001b11ec5200cbd06001a01b001cd010005088501c902000cc12bfd09860a88b9bfcbe507b0eeb795b903adbdeac3f70281d8a6a8e10186fdbedebf3dadb3e59124e885bcd70ca2d7949d0af0a3b4c108fcf58c8503d08be6eb02fefcaed70296baa48d7ec984e34ccc89ab2a98aca114f1eba30af8cabd04fcd0b302fdfd85019aa5eb70eec325cfc1258dab16c9a70aa1a9068feb03b5e30184000601ae01c51ec5200cc106001a01ae01c8010006048501c72c8309860a8da3c8bbc307b4b3d7a38f03af8bedbec10282d3f4f2a70187be9ee0b93dcaeb88f724f9d9ebe10ca8c8cecb0af5bfa4c709819c9da303d1eab6ed0380b489e10297bfeddb4b000601a801f0e8ad2aaccae714fbedf50afdeaab04ff81e502ffb4a3019aefed71a4d525e1c7258dab16d4910aa69f2a000501a801b501000601a801e31ec5200cc706001a01a801c101000603ff01c92c85098607b5cae1fd8103afd0c3e7af0282fd8f8ae90187d3e9b6b73dd4d2ea9924ffcba68f0caac3e2850af79df4c90982d3f8ad03d2b4d1c30380f1a88f0297ecb0f545000501af014cfd88832ab3aaa914ff99bb0affcaa504ffe7cb02fff1ad019b88c371b6db25e7c9258dab16d7df0aa7f1068feb03b7fb31000501af013eed1ec51f0cc907001a01af01bf01000907e601bb02000ccd2c89098607b7f8f7b0e503b0d9f0b98b0283cfc3bbed0187fefee2b33de8a2acdd258bae9aeb0caeba88f90afadb94cd0985c3aec103d3c986ef0381ebe4eb0298c5b7a949000601a80195c7af2ac0e9ad1585f0c70b838a990581b3970380ebc1019bb9ef71dae725f3cd258dab16defb0aab95068feb03b98730000601a801811ec51f0ccd06001a01a801ba01020000000cd32c8f098607bbbe97bebb03b2a7f3b3d50284cb9285b30188bfdee4ad3e85d9d0c3259d82c9f50cb4abc3a70afff784d30989eabfdf03d5a7d6f10383a3bff50299cb80f74c000601a801baa6b12ad587f3158ff3990b88aa87068c93b50382a2df019c83f17290f92685d3258dab16e9e527000701a801bad902000601a8019f1ec51f0cd306001a01a801b301000603f901d52c91098607bcd5a298ad03b2ecc9dcc30284f4ac9df50188d5a9baab3e8fc1b1e525a2f484a30cb6a6d6e10b81d5d4d5098ba29ae903d5f1f1c70383e0dea30299f7c49145000601ab01c6c6872adbe7b515939edf0b8a8a81068d8ee30382dfe9019c9cc772a2ff268bd5258dab16edb327000701ab01bb9f02000601ab01a91ec51f0cd506001a01ab01b1010100000dab02000cdb2c97098607c09ac2a68303b4baccd78d0285effae7bb01899689bca53eacf8d5cb25b4c8b3ad0cbc98918f0b86f1c4db098fc9ac8703d7d0c1c9038598b9ad029afd8ddf4f000501a6014deba5892af085fb159da1b10b8fa9ef069080ed03849787019ce6c972d991269ddb258dab16f89d28000701a601bcf102000601a601c71ec51f0cdb06001a01a601aa010203000602bc01000ce52ca1098603b791fca3b30287bdfde285018a81feea9b3eddffbbf525d1ffd7930cc5fff2b10b8fcad4e50996dff3b903dac3c6f70387cad193029cdbdde14100050196014ea8c3b72b91e3c515adfb8f0b9889d1058af8df0386c8b9019de1f773b3af26bbe5258dab178aa3280007019601bfcf0200050196013ff91ec51e0ce507001a0196019f01010000000cf92cb50986018bd9e9c6873fc08d88c9268cee9edf0cd9cfb4f50ba0fcf4f909a58d829d03e0a9d1d3038caf80df02a098fde501a1f084f14fa380932bd59ed915cfaecb0ba9c995069ebb9f038bab9d019fd8d37dc9dd26f7f9258dab17aeaf0d8fd3068feb03c58b01d5e36ffd40dd1ec51c0cf90cab0a970983038101e701a5694d372321150f0b07050301130d8b01010000010700810d8502050c0c140c0201011010090601010e050d83020301b6002d0101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1579,1,false⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_01Block9 (.nil))
      25 123 0xddf0200052201cf022207040101190e0a240c0b0d15030c030206010114050200000dc91d00050601c30100050601c10100050601bb0100050601b50100050601b30100050601ab0100050601a101000506018d020100000d87020101180b0d180c051818070c03030102030112050d85020320002f0101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,false⟩,⟨1579,1,false⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_01Block10 (.nil))
      25 132 0xddf0200051e01cf0213070107121828082a06050f0201010110050200000dcb1900050601c30100050601c10100051d01bd020729271d01010107230601190c050dbb020300000db51800050601b30100050601ad0100050601a101000506018d020100000d87021504071f350502021b10170603010e050d8502031c002f0101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1571,1,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 2043 0xcab2bdf098609f0a7939d8f079f9496d18b03a5b7dbdf8501fcee9db9830184b9ded4dd3c9a9fb293248fdfd1a50c859ff0b70ad69884a308ed90a29703c7b2d6e102f9dae0dd02919eb4877c99bac94bc5acf929b393c314cd8ca10ae5aaff05f582e502f8dd970197b3e16fa881258dab24f5a316a1cd0a8fa3068feb03afe10182000601b001d71ec5200cab06001a01b001ed01000505c401e902000caf2be3098609f3c18df6c307a1c0e88a8f03a6c0afa7c101fdc09cb1a70184e4d881b93cade297f7249bbaf4e10c8993d1cb0ad9d383c708efffd8ab03c8c6abed02fad59db90291f780db7cc1ddb54bddeca529c0c9e714d3e3ad0ae8eaf305f6f8a102f9d7ab0197e4ed6fcc8d2599af24f5a316a8e90a92c7068feb03b0ed0184000501b1013deb1ec5200caf07001a01b101e801000509e501d702000cbd2bf1098609fedbfbafb907a9dd8591dd03aa9ed3e59301ffdf98d6a50185fb80ddfb3cf28bfc9524c4bab0f30c96e8e5d10ae5e1c18508fa85d5f103cccb95d702fe81f1fb0294ad8d814f000601b501b3c9ff29efc7e514eb94970af58ac905fdd3b302fd82f1019990d770cab725c3bd24f5a316c28b0a9e85068feb03b4d730000601b501b11ec5200cbd06001a01b501d6010009049401d302000cc12bf509860a81f5f688ed07ac89d6cae103aba7a7adcf0280b197cec90186a5fa8ad73d85cee1f924d095d4af0c9adcc6e50ae99cc0a908fcf58c8503cddeeae302fefcaed7029585d9d54f000601ae01cc89ab29fcfe8914f1eba30af8cabd05ffc8ef02fdfd850199c1e370eec325cfc124f5a316c9a70aa1a9068feb03b5e330000601ae01c51ec5200cc106001a01ae01d2010006048e01c72bfb09860a86dcee8efb07afccd0e0a703acf4a4daa90281ac9682ff0186e6b08de13da2f2facf24e1dec9c90ca0ca98c30aeeb4ff9f09819c9da303cfbcaab50380b489e102968accd34b000601b101f0e8ad2a918fbf14fbedf50afdeaab0682b98902ffb4a3019a8bb571a4d525e1c724f5a316d4910aa69f2a000501b101b501000601b101e31ec5200cc706001a01b101cb01000508a401c902000cc92bfd09860a88a9ebbbd507b0e2f9bce903adb8cebec70281d595bf910186fbece48f3dacd4adc124e7cc9ba70ca2c4898d0af092bef10982d3f8ad03d08694fb0380f1a88f0296b6f2fd4f000501af014cfd88832a97ead114ff99bb0affcaa50683b3e702fff1ad019aa3fb71b6db25e7c924f5a316d7df0aa7f1068feb03b7fb31000501af013eed1ec5200cc907001a01af01c801020000010700810dc502000ccd2c81098607b38fcaf5ed03aec1a287830282a794b7b50187a6e690eb3dc09793a524f3a7bee30ca6b7eaa10af3cdbe950985c3aec103d199ea870381ebe4eb02978fbfd153000601a80195c7af2aa5a0f51585f0c70b838a990685a9a30380ebc1019ad58771dae725f3cd24f5a316defb0aab95068feb03b98730000601a801811ec51f0ccd06001a01a801c4010006049c01d32c87098607b6d2c58bb303b08e9fb3dd0283a292ebeb0187e79c93f53dddbbabfb2584f0b3fd0caca5bbff0af8e5fd8b0989eabfdf03d2f7a9d90383a3bff5029894b2cf45000601c901baa6b12ab9b2ab158ff3990b88aa87068899bd0382a2df019b9ed97290f92685d324f5a316e9e527000701c901bad902000601c9019f1ec51f0cd306001a01c901bd010100001d0401010c0d09330502020101251a01020202010201161c000706ce010dbb02000cd52c89098607b7e8ede7f503b0d2c997fb0283cb92a7fd0187fcd8eaa33de79cdeed258ade85db0cae9facc90afac3bcdd098ba29ae903d3c1949f0383e0dea30298c0d8f94a000601ab01c6c6872ac08dbd15939edf0b8a8a810689949b0382dfe9019bb79f72a2ff268bd524f5a316edb327000701ab01bb9f02000601ab01a91ec51f0cd506001a01ab01ba010200000db502000cdb2c8f098607bbabe7fdbb03b29fc6c4d50284c690dcb30188bd8eedad3e84c0f7c3259ca6faf50cb48cfea70affdbfbd3098fc9ac8703d59ed3f1038598b9ad0299c5cbf74f000501a8014deba5892ad49ef3159da1b10b8fa9ef068c84b503849787019c80f172d991269ddb24f5a316f89d28000701a801bcf102000601a801c71ec51f0cdb06001a01a801b401000602c701e52c99098607c19bb3cc8503b4f597b9eb0286938e898d0189a8be9d933eb5a7f5fd25b9cb93cb0cbdeeb1990b88afb9ed0996dff3b903d88fe8cf0387cad193029ba38bc9450005019f014ea8c3b72af5e6cd15adfb8f0b9889d10690ea8b0386c8b9019cfbcf73b3af26bbe524f5a3178aa3280007019f01bfcf020005019f013ff91ec51f0ce507001a019f01a901000502b5019502000cf92cad09860289ad88e2c1018aff9cfcdf3f96f5f2f125f493c4f70cd1b196fd0b99d6b6a109a58d829d03ddf2928b038caf80df029ede8aed3d0006019601a380932bb8f68115cfaecb0ba9c995069ab5b7038bab9d019ef18b7cf8a526f7f924f5a317aeaf270007019601c58b020006019601dd1ec51d0cf906001a0196019401020000000cff2cb30986018bbfd2ffe93fb49a8bc72685dcba910cd79ee8db0b9eeef59709a9b493bb03dfcfd1dd038de6dbe9029fe2fdeb01a18787d94fc7df952bcd87b715d9b19d0baee983069da5d1038ce2bb019fbadd7cf8a52789ff24f5a317b9990d8fd3068feb03c6dd01d5e36ffd40fb1ec51c0cff0ca30a970983038101e701a5694d372321150f0b07050301130d8d010100000d89021004070910051803200b020101020e050201af00350101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1571,1,false⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_01Block12 (.nil))
      29 109 0xdef0200050601e90100050601d90100050601d30100050601cd0100050601c90100050601c50100050601bf0100051f01bd021b181923030102230d130a0101010e050dbb020300000db51a00050601ab01000506019501000506018f020100000d8b02010900370101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,false⟩,⟨1571,1,false⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_01Block13 (.nil))
      29 113 0xdef0200050601e90100050601d90100050601d30100050601cd0100050601cb0100050601c50100050601bf0100052301bd020f041a1d230204040219110303010d04040412050dbb020300000db51e00050601ab01000506019501000506018f020100000d8b02010900370101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1567,1,true⟩],1579,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2256 0xdf302000cab2bdb098609ed8b8da7fb079ce6819da703a4aeaf8da901fc9be987ff01848ec9a8e13c86cfefcf2483fcdcc90c81a9c9c30ad2dae49f08ed90a29703c69ea1b502f9dae0dd0290c5add37bf0fdbd4bc5acf929a5d4bf14cd8ca10ae5aaff05f38c8902f8dd97019782b56fa881258dab24e99f16a1cd0a8fa3068feb03afe10185000601ad01d71ec5200cab06001a01ad01f201000609f501af2bdf098609f0a482b3bf079f91f0d8fb03a5b6d6919501fcedcda3f30184b9b4d5ed3c9a8ca783248fd497b50c859c87e70ad694d39308efffd8ab03c7b1c6b102fad59db902919dddb77c9993994bddeca529b386b314d3e3ad0ae8eaf305f580f502f9d7ab0197b3b16fcc8d2599af24e99f16a8e90a92c7068feb03b0ed0180000501ae013deb1ec5200caf07001a01ae01ed01000601ae01bd2bed098609fbbb9c9bed07a7abb6e9e103a993dedecf01ff8bec85c90185cfacb3d73cde9fe8f924b8c6a5af0c92ece1e50ae29f97a908fa85d5f103cbb587e302fe81f1fb0293d384d54b000601ae01b3c9ff29e1f58914eb94970af58ac905fbd9ef02fd82f10198dee370cab725c3bd24e99f16c28b0a9e85068feb03b4d730000601ae01b11ec5200cbd06001a01ae01db01000601ae01c12bf1098609fed491a7b107a9d7a6a5b503aa9c85e2bb01ffddd0a1bd0185fa97e0e33cf1dca0ad24c49de09b0c96dfa0890ae5d9869d08fcf58c8503ccc8acdf02fefcaed70294abb4b94b000601ae01cc89ab29efa6fd14f1eba30af8cabd05fdcedb02fdfd8501998fdf70eec325cfc124e99f16c9a70aa1a9068feb03b5e330000601ae01c51ec5200cc106001a01ae01d701010000000cc72bf709860a83b9c0f8d707ad998dbef303abe8c0a89d0280d8a6cbab0186bab8e4b53d8ef6f3bb24d5e0f8bd0c9ccafdbf0aeaefeccb09819c9da303cea5a4990380b489e10295affc8f52000601e201f0e8ad2a83b1eb14fbedf50afdeaab0680bdfd02ffb4a30199d99971a4d525e1c724e99f16d4910aa69f2a000501e201b501000601e201e31ec5200cc706001a01e201cf010100000a01141d082008181a0a060401020e000000030102010f0a27090f01030102010118170d0403020201011830000b05e001c92bf909860a8585fbbeb907aeaf859cdd03acacd3ea9302818198d9a50186cfeebafb3d98d58f9524dbccd5f30c9ec49cd10aeccce4850982d3f8ad03ceeef6d70380f1a88f0295dc94814b000501b1014cfd88832a8a8ae514ff99bb0affcaa50681b8b302fff1ad0199f1d771b6db25e7c924e99f16d7df0aa7f1068feb03b7fb31000501b1013eed1ec5200cc907001a01b101cd01000507b201c902000ccd2bfd09860a889ef0c9fd07b0daf4d8b103adb4faedff0281d2fcf5990186fad9e8873dac91c6c924e7a490df0ca2b6daf50af086d2f90985c3aec103d0829bd30381ebe4eb0296b4c3e54f000601ab0195c7af2a97bcd91585f0c70b838a990683ad9f0380ebc1019aa2d371dae725f3cd24e99f16defb0aab95068feb03b98730000601ab01811ec5200ccd06001a01ab01c801000507a001c302000cd32c83098607b49cdbf1ef03af81b5b3e10282cdd39f870187bafaebd93dc9ac99d724f8e7a9810ca8a2b8ab0af59db9a70989eabfdf03d1df938d0383a3bff50297b98bbb49000601a801baa6b12aabc7c7158ff3990b88aa8706869cc10382a2df019aec8d7290f92685d324e99f16e9e527000701a801bad902000601a8019f1ec51f0cd306001a01a801c201000508ad010cd52c85098607b5b2d3cfd903afc5c8f5d70282f6c5ad810187d0b0c29f3dd38ab5b124fed386b70caa9bd7bd0af6fab0e1098ba29ae903d2a8e5cb0383e0dea30297e5a3ad46000601d601c6c6872ab2a0c115939edf0b8a8a81068796f70382dfe9019b84cb72a2ff268bd524e99f16edb327000701d601bb9f02000601d601a91ec51f0cd506001a01d601bf010100001d041b211b02010402010101182904020116000501d601150b010101011370010b010c07060e0f000b01d801db2c8b098607b8f4bae99703b19283bbb90283f19bd6ef018890d1c5f13df0a588bf2590969ed90cb087b4f30afc91978f098fc9ac8703d485dd85038598b9ad0298e9eb8345000501d8014deba5892ac6abaf159da1b10b8fa9ef068a869903849787019bce8572d991269ddb24e99f16f89d28000701d801bcf102000601d801c71ec51f0cdb06001a01d801b9010100000101530404030119090a04010d01060103011200000002010522061b120302310a0201090201102c000a0586010ce52c95098607bee291bea903b3e6e585870285bdd69cd10188fbddf6cf3ea0fc938125adb0f1e70cb9e5d0cd0b84e1ecb10996dff3b903d6f5f9bb0387cad193029ac6e2bd460005019f014ea8c3b72ae7e89115adfb8f0b9889d1068eeaa70386c8b9019cc8bb7ccfc926bbe524e99f178aa3280007019f01bfcf020005019f013ff91ec51f0ce507001a019f01ad010100000d9902000cf92ca909860288d6cba895018ad1f6d88b3f82aaa88525e7e698830ccda288810b968396f509a58d829d03dcd6b2a7038caf80df029e80d1b1430006019f01a380932baae1d515cfaecb0ba9c9950698b2c3038bab9d019ebda77ccfc926f7f924e99f17aeaf270007019f01c58b020006019f01dd1ec51d0cf906001a019f0198010005019f019302000cff2caf09860289d1a1d283018b9297dbdd3f9fc4fb9325f9a9b0a50cd38de5b70b9b99fda309a9b493bb03deb3a9e1038de6dbe9029f8599873d0006019901c7df952bbeecc315d9b19d0baee983069ba1e5038ce2bb019f86e17ccfc92789ff24e99f17b999270007019901c6dd02000501990140fb1ec51d0cff07001a01990192010200000d8f02000d832cb30986018bbd8388e93fb381b2c7268580eb910cd780a3db0b9ed3ec9709aca3c9cf03dfc6cedd038ee198c5029fddc8eb01a0d2c98d4fe09ec12bcc9eb715e088a90bb2a8f7069d96d1038ddccf019fb7dd7ccfc927968324e99f17c0b50d8fd3068feb03c7e901d5e36ffd418f1ec51c0d830c9f0a970983038101e701a5694d372321150f0b07050301130d8e0102019c00330101000100
      (by decide) ⟨789, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1303component_01Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1567,1,false⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_01Block15 (.nil))
      31 344 0xdfd0200050601f30100050601ef0100050601dd0100050601d90100050601d10100051c01cf020b0b035c020112051703051003010e1100052c01cb0100050601c30100050601c10100053801bb0201010102020d0903171801640d06192b0204121500051801af0227182d020115021204020109040a010110050200000d99190005060193020100000d8f020109003001010a01c201010700810dfd02000ca32bd3098615c8aae6f1fd09e6d9a390f307988ea2a5ff03a29de185d101faf8a0d0970183b8f2cec93bdfd780e723eccde6f10bf9c4ccfb0acbe786b708e7b1b5ef03c3f7d7bd02f7e5e7a5028f94ce8b7ba0d2854b94aea1298af0d714bfde890adeab9705efa2b102f6e8ef0196a0bd6edfe924f5a324e99f1693950a88db068feb03adc901d5e36ffd3daf1ec5210ca30c9f0a970983038101e701a5694d372321150f0b07050301130dfc010201b800090101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,false⟩,⟨1567,1,false⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_01Block16 (.nil))
      31 177 0xdff02090214073014010101012a030113070110050dfd020300000df31d00050601ef0100050601dd0100050601d90100050601d10100051e01cf02190711041331050101181f0208050102101300052e01cb0100050601c30100050601c10100053c01bb02240c140518140101011918020509040101010101141700051a01af0203010204040201456a0c01033a080501010112050200000d9b1b0005060195020100000d91020109003b0101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1559,1,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 2268 0x50ffb01fd02000cab2bd3098615c89d83a19d09e6d381bdd3079889d6b5df03a29bd5e9f101faf780a5f70183b89ed0e93bdfb0eac723ecb6f3910bf9bcfbdb0acbe0a49708ed90a29703c3f5b6dd02f9dae0dd028f93a0eb7ba083a54bc5acf9298ad6b714cd8ca10ae5aaff05ef9ed102f8dd9701969fdd6fa881258dab24d19716a1cd0a8fa3068feb03afe1018a000601da01d71ec5210cab06001a01da01fc010200000f0202020d1d08270104020318181814000504b901080302010101082719760d2517020e0f000b04c101af2bd7098609e9e9ebadb7079ab481f6d303a3a3a3e4bd01fbc8af898b0183e2edfed53bf2e0c59b23f886dcdd0bfdacf49f0acf97f2ab08efffd8ab03c587fbb902fad59db9028feb96ef4b000501b1014bddeca52997ffcb14d3e3ad0ae8eaf305f1929d02f9d7ab0196d0b96fcc8d2599af24d19716a8e90a92c7068feb03b0ed31000501b1013deb1ec5200caf07001a01b101f70100050a9401e702000cbd2be5098609f4f9ddf4d507a2c89a99e903a6fdf4d1c701fde592e4910184f883df8f3cb6c7c2c124a0de8ea70c8af4da8d0adb9ac3f108fa85d5f103c988ebfb02fe81f1fb02929ef3fd4f000601ae01b3c9ff29c6cfd114eb94970af58ac905f7e6e702fd82f10197fafb70cab725c3bd24d19716c28b0a9e85068feb03b4d730000601ae01b11ec5200cbd06001a01ae01e60100060a8e01c12be9098609f890c7e4b907a4f2c5dadd03a885c2cc9301feb6c1c7a50185a2d38cfb3cc9f79d9524acadf7f30c8ee4d2d10aded2928508fcf58c8503ca9bb0d702fefcaed70292f6ea814b000601e201cc89ab29d3f8e514f1eba30af8cabd05f9dab302fdfd850198abd770eec325cfc124d19716c9a70aa1a9068feb03b5e330000601e201c51ec5200cc106001a01e201e10101000021010101180501390402010218250b01100000000903020102010101012e021601552101012117050a031630000a0dbc010cc72bef098609fcf2e6cc8f07a8b286fc8b03a9d0f7c48501ffb0c7dc830185e2ca91dd3ce6fee59324bde5d6a50c94ccc7b70ae3e5c7a309819c9da303cbf797e10380b489e10293fadb874c000601ae01f0e8ad29e7f6c314fbedf50afdeaab05fcc7e502ffb4a30198f4e171a4d525e1c724d19716d4910aa69f2a000501ae01b501000601ae01e31ec5200cc706001a01ae01d901000604ab01c92bf1098609febe9bc48107a9c79cdcc503aa94dec1ab01ffd99f8dcd0185f7f1e8d33cf0d6d2bd24c3cdcb8b0c96c4c3d90ae5c1aead0982d3f8ad03ccc0ba8f0380f1a88f0294a6d6894b000501cb014cfd888329eecb8d14ff99bb0affcaa505fdc1cb02fff1ad01998d8f71b6db25e7c924d19716d7df0aa7f1068feb03b7fb31000501cb013eed1ec5200cc907001a01cb01d701010000471918180e030301020104140a0d010c0c01121800070ac4010dd302000ccd2bf509860a81d585b3e507abf1c89db903ab9cacbbf70280aacdf0e10186a2c196bf3d8486ad9124cf9db4d70c9ab4bc9d0ae8f8fcc10985c3aec103cdd2feeb0381ebe4eb0294fecc8d50000601b20195c7af29fbf4a11585f0c70b838a9905ffb5970380ebc10199bdeb71dae725f3cd24d19716defb0aab95068feb03b98730000601b201811ec5200ccd06001a01b201d2010203000605ad01000cd32bfb09860a86b7a49bbb07afb189bee703ace7e1b3e90281a4d485bf0186e2b89ba13da18df58f24e0d593890ca09cb1830aee8cb1df0989eabfdf03cfaee5f50383a3bff5029682bd934d000601a801baa6b12a8ff1ff158ff3990b88aa870682a2c90382a2df019a86f57290f92685d324d19716e9e527000701a801bad902000601a8019f1ec5200cd306001a01a801cb01000506c0010cd52bfd098607b0c69f9fa103adabc8b18f0281cdabb7890186f7dff2973daae5e2b924e6bd87ef0ca294ada50aefe898e9098ba29ae903cff888a30383e0dea30296aeb89546000601ab01c6c6872a96c6c915939edf0b8a8a8106839caf0382dfe9019a9fa372a2ff268bd524d19716edb327000701ab01bb9f02000601ab01a91ec51f0cd506001a01ab01c9010100000dc302000cdb2c83098607b485e0c0cf03aef6fda9810282c7b1cbe70187b7d6f6f93dc7edaab724f7f4e6a10ca7fca28b0af4fbce87098fc9ac8703d1d3efad038598b9ad0297b2a99b4f000501a8014deba5892aaac4a7159da1b10b8fa9ef068689e103849787019ae8ad7bfe91269ddb24d19716f89d28000701a801bcf102000601a801c71ec51f0cdb06001a01a801c201000602d101e52c8d098607b9efcda2f103b1ca809bbf028492e6c3d90188a29da9c73df8a4cd892594fcae9f0cb1d48fb50afdc6d1b90996dff3b903d4c29b930387cad19302998e90a545000501a9014ea8c3b72acbeb9915adfb8f0b9889d1068aeadf0386c8b9019be2937bfe9126bbe524d197178aa328000701a901bfcf02000501a9013ff91ec51f0ce507001a01a901b701010000010700810da302000cf92ca1098603b6f08680bb0287a9d0b3bd0189f7aa8ee33ed99392ad25cf8bbe9b0cc583ea890b8edcd89d09a58d829d03da9ef2df038caf80df029cc5deb94d0006019c01a380932b8eb8fd15cfaecb0ba9c9950694acdb038bab9d019dd5df7bfe9126f7f924d19717aeaf270007019c01c58b020006019c01dd1ec51e0cf906001a019c01a201020000000cff2ca709860288a3d6c89b018ab7a193c53ef69adaab25e0c39ccd0ccaebdeef0b93f08dbb09a9b493bb03dbfad9e9038de6dbe9029dc9cfbf400006019c01c7df952ba2b6db15d9b19d0baee98306979a8d038ce2bb019e9ee97bfe912789ff24d19717b999270007019c01c6dd020005019c0140fb1ec51d0cff07001a019c019b010005019c010d832cab09860288f585abaf018ae1f0c1b13f89cab4ff25ec9386990ccedbd7b30b97a7dbcf09aca3c9cf03dd8d9ec5038ee198c5029ea1c5c3019fe9cbf54fe09ec12bafdfef15e088a90bb2a8f706998dd9038ddccf019ecfc57bfe9127968324d19717c0b50d8fd3068feb03c7e901d5e36ffd418f1ec51d0d830c970a970983038101e701a5694d372321150f0b07050301130d970101019900350101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1559,1,false⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_01Block18 (.nil))
      33 518 0xe8d020100000e890800050601fd0100052001f9020906024f0a0902022a06010a090f00053f01120100052401e70100050601e30100051e01db0208100e240a0e152a02070c010108010210050200000dd91900052501d50275010117102d040202010101011918120102010314050dd3020300000dcd2000050601cb0100050601c30100050601b90100050601a301000506019d020100000d99020109003201010c02f6010e8d02000c9f2bc7098615b39ffbd98909dd8ec3eea707918ad3f383039f84ebfa8d01f982f3fcbb0182b8b0c7a53ba5a1dacb23c9c7b6ad0beded928f0ac1b9b9db08e4c1ffdb03c0bde8c902f6ebaac9028d8bbedf7aa890f14afbeef528e2dafb14b986fd0adaeba305e9c3ed02f5eedb01958dc96ebbdd24e99f24d197168bf90a85b7068feb03acbd018b000601b6019b1ec5210c9f06001a01b6018c010200000e8702000ca32bcb098615ba9efe9be509e0a5adde8b0793b4ffb3f703a08cb9f4d901f9d4a2dfcf0182e2fff5913bb8d1b59f23d5979ff90bf1dd8ad30ac4f187ef08e7b1b5ef03c1d0ada502f7e5e7a5028de3b4e37ad08cad4b94aea128f0848f14bfde890adeab9705ebb7b902f6e8ef0195bea56edfe924f5a324d1971693950a88db068feb03adc901d5e36ffd3daf1ec5210ca30c970a970983038101e701a5694d372321150f0b07050301130e86010201b9000b0101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,false⟩,⟨1559,1,false⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_01Block19 (.nil))
      33 178 0xe8f020100000e890800053701ff02021f180f0f0b031c230204080c050dfd1200056101f9020e0c010b1e320401010e022901030301071300072601e70100050601e30100052001db02070404032a060e0a171907100a0b0201010112050200000dd91b00052101d50204150a1816020d0406010623060f070410050dd3020300000dcd1c00050601cb0100050601c50100050601b90100050601a301000506019d020100000d99020109003f0101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1553,1,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 2287 0xe8502000cab2bcd098615bdcda2f89b09e1e8f8cdf50794c4b6a88903a0cdd2efa701f9fbb1dcb10182f7beceef3bc1f9c6e123dae2c4870bf3cbc1ad0ac6c4b49108ed90a29703c296e6db02f9dae0dd028e8dd79d56000601b401c5acf928f6b7f114cd8ca10ae5aaff05ecacc702f8dd970195d5db6fa881258dab24bf9116a1cd0a8fa3068feb03afe130000601b401d71ec5210cab06001901b4010e84020006049301af2bd1098615c4c8ecc6df09e4fe9a88f10796edceecf503a1d4de82fb01faccb8b4fd0183a1f8fda33bd59fdbed23e6acd0db0bf7b9c5c90ac9faa9dd08efffd8ab03c3a8e39f02fad59db9028ee5a1f951000501ae014bddeca52983dabd14d3e3ad0ae8eaf305ee9f9b02f9d7ab0196869f6fcc8d2599af24bf9116a8e90a92c7068feb03b0ed31000501ae013deb1ec5210caf07001a01ae01ff01000608fe01bd2bdf098609f088cf97a3079efde4ddef03a5adc587e101fce88feb870184b6c59fd93c98e5a5d7248eeffd810c84fad4ab0ad5f785a708fa85d5f103c7a7d78d02fe81f1fb029197e7bb4b000601b101b3c9ff29b293c714eb94970af58ac905f4f0c102fd82f10197b08d70cab725c3bd24bf9116c28b0a9e85068feb03b4d730000601b101b11ec5200cbd06001a01b101ed01000504c301e902000cc12be3098609f39df0d29f07a1a6fda2db03a6b4d09bb501fdb996c3d30184e0ffce8d3cac8bbae3249aba89d50c88e8d8c70ad9acfaf308fcf58c8503c8b9d3d102fefcaed70291efb2974f000601ae01cc89ab29bfb69314f1eba30af8cabd05f6e39502fdfd850197e0d170eec325cfc124bf9116c9a70aa1a9068feb03b5e330000601ae01c51ec5200cc106001a01ae01e80100060aa301c72be9098609f7fde2ead907a4e4e289fd03a7ffa0f8f301feb2e0c8c50185a0d793db3cc984dab524abe99cd30c8ecddef10adebdeba509819c9da303ca94ceb70380b489e10292f2e2a14b000601e401f0e8ad29d3aa8514fbedf50afdeaab05f9cf9302ffb4a30198a9b771a4d525e1c724bf9116d4910aa69f2a000501e401b501000601e401e31ec5200cc706001a01e401e1010100004102021b0b0d2601040202011813040b020604010101160000000b020802110918290302020c160d010c0c011232000b038d01c92beb098609f9c8b3c89707a5f9aeacb303a8c2e6c2dd01fedba3f4eb0185b5f4aaf53cd2d7e4fb24b1cea2fd0c90c4e0ff0ae098e68b0982d3f8ad03caddccd90380f1a88f02939ec7cf4b000501b1014cfd888329d9fbab14ff99bb0affcaa505fac8bd02fff1ad0198c1d971b6db25e7c924bf9116d7df0aa7f1068feb03b7fb31000501b1013eed1ec5200cc907001a01b101df01000504bb01db02000ccd2bef098609fcddd5839307a8a2c6f19f03a9c9f1d6b101ffacaacdb70185e0aed9a93ce5fdfa8724bd98afd10c94b2e59b0ae3cedbd70985c3aec103cbefc99d0381ebe4eb0293f692ab4f000601dc0195c7af29e79df71585f0c70b838a9905fcbb910380ebc10198f29d71dae725f3cd24bf9116defb0aab95068feb03b98730000601dc01811ec5200ccd06001a01dc01da01020000050102020101010c020c151b5f06100330150103140000001004012307060b0d182b15090c2a000a09bb010cd32bf509860a81bdc79bcd07abe0abd8c103ab94c2b3ef0280a5f4d2a90186a0869ef73d82f799d924cec7c2cf0c9a97ebc50ae8dfcc890989eabfdf03cdcac4830383a3bff50294f9c2b54c000601ae01baa6b129fb91e9158ff3990b88aa8705ffa78f0382a2df0199bb837bc1872685d324bf9116e9e527000701ae01bad902000601ae019f1ec5200cd306001a01ae01d301010000000cd52bf709860a838897f98b07acf4f7faf703abd887fdd90280ceb7fecf0186b5a3b6913d8ccaa49f24d4acc8f90c9c8eedd30aeabac6ef098ba29ae903ce93c2a50383e0dea30295a5a7e352000601ab01c6c6872a81e38f15939edf0b8a8a810680a0b90382dfe90199d3a57bc187268bd524bf9116edb327000701ab01bb9f02000601ab01a91ec5200cd506001a01ab01d1010100000dcb02000cdb2bfd098607b0b2dce29903ada2d8db970281c88283c10186f4fafbdf3da9c3c3f124e5dbdbf70ca1f3f3fd0aefcbb7a1098fc9ac8703cfeebd8b038598b9ad0296a8d7ed4f000501ab014deba5892a95d781159da1b10b8fa9ef06838cb703849787019a9c8b7bc187269ddb24bf9116f89d28000701ab01bcf102000601ab01c71ec51f0cdb06001a01ab01ca010005048801bf02000ce52c87098607b699da8ea703aff4b4cca9028392d2e0ff0187df8cefe13dd9e2f8cf2582d4fbc90cabc6fec30af8929d9f0996dff3b903d2dbb4b50387cad193029883d2d349000501a2014ea8c3b72ab6edbf15adfb8f0b9889d10687eb890386c8b9019b95b57bc18726bbe524bf91178aa328000701a201bfcf02000501a2013ff91ec51f0ce507001a01a201be01020000000cf92c9b098603b597ecaecd0286a7f49bfb0189b3b0d7e53ebaa1e28b25bcc7baed0cbeed93cf0b899fe99b09a58d829d03d8b5a389038caf80df029bb9c89f46000601bb01a380932af99abb15cfaecb0ba9c9950691a8ad038bab9d019d88897bc18726f7f924bf9117aeaf27000701bb01c58b02000601bb01dd1ec51e0cf906001a01bb01a901010000090108130b0d1503601241010c010e14000702cf010da302000cff2ca1098603b6e2bd8c8b0287a1bea0ed0189f3889db33ed79b81dd25cdf6cdeb0cc4d299f90b8eb0d9cd09a9b493bb03da909def038de6dbe9029cbcf8a9440006019f01c7df952b8d8ead15d9b19d0baee983069494ab038ce2bb019dd0ef7bc1872789ff24bf9117b999270007019f01c6dd020005019f0140fb1ec51e0cff07001a019f01a2010200000d9f02000d832ca509860287f2c4f9b9018a9dc2cbe73eeac196e925d9c0dabf0cc8c09e950b91e6cf9909aca3c9cf03dba29ab3038ee198c5029d94c385019f9aee834fe09ec12b9ab0f915e088a90bb2a8f7069686ff038ddccf019e81b37bc18727968324bf9117c0b50d8fd3068feb03c7e901d5e36ffd418f1ec51d0d830c910a970983038101e701a5694d372321150f0b07050301130d9e010200000107008101a800330101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1553,2,false⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      34 195 0xea102191e0a1c0102010102111b060d0a010210050200000e951a0005060191010005060185020100000e810700050601ef0100050601eb0100050601e30100052001e1026e0306091018180c0c24030207060b060101121500052601db0100052601d50202030005120101020f031e02195f16032d0310050101010118050200000dd31900050601cb0100050601c10100050601ab020100000da5021601130d11180c020102040201161a11070112050da3020300000da102012600410101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,false⟩,⟨1553,1,false⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 206 0xea102031b11071761110610260c080c050200000e97160005060191010005060187020100000e810700050601ef0100050601eb0100050601e30100051e01e10202010101184601011f0f0101090a0204101300051c01dd0100051c01d502090f0111082027190a170b0201020e050200000dd31700050601cb0100050601c10100050601ab0100052301a502010204040320097f1104020128011c02010112050da3020300000da1020100000d9f021102070e0a300b02040626030107170210050d9d02033b00430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1303component_01Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1549,1,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2295 0xe8502000caf2bcd098615bdbc86b3a309e1e18ec5ed0794bed7bbe103a0cb84eccf01f9f9e9a7c90182f6d5d1d73bc1c9eaf923dac5f3af0bf3c1fbe50ac6bbf9a908efffd8ab03c293fde302fad59db9028e8bfed556000501ae014bddeca528f6978914d3e3ad0ae8eaf305eca7ef02f9d7ab0195d4e36fcc8d2599af24b38d16a8e90a92c7068feb03b0ed31000501ae013deb1ec5210caf07001901ae010e840200060a8b01bd2bdb098609ece7f083d7079ccc96b5f303a4a2d0819d01fc94e39aab01848af0f5b53c84f992bb2482fbf1bd0c80fed0bf0ad2b4dbcb08fa85d5f103c691c99902fe81f1fb0290bddf8f4b000601b101b3c9ff29a4c0eb14eb94970af58ac905f2f6fd02fd82f10196fe9970cab725c3bd24b38d16c28b0a9e85068feb03b4d730000601b101b11ec5200cbd06001a01b101f30100050bb101ef02000cc12bdf098609effc8bf0e3079ef4ccfdaf03a5a9aed0a101fce5cf96c70184b59da4993c9898f997248ec295c10c84ebb1eb0ad5e9c0e708fcf58c8503c7a395cd02fefcaed70291958cfb4f000601b101cc89ab29b1df8714f1eba30af8cabd05f4e98102fdfd850197aecd70eec325cfc124b38d16c9a70aa1a9068feb03b5e330000601b101c51ec5200cc106001a01b101ee01000501b101e702000cc72be5098609f4dab5d4b507a2b19ee8c903a6f3bcc6e701fddef190f10184f4dfeaaf3cb588d3a1249febcbc70c8acec3ed0adaf8d8d109819c9da303c8fdc89b0380b489e102929891dd4f000601b101f0e8ad29c5ccb114fbedf50afdeaab05f7d48702ffb4a30197f79b71a4d525e1c724b38d16d4910aa69f2a000501b101b501000601b101e31ec5200cc706001a01b101e601000504ca01e502000cc92be7098609f6a4c3cafb07a3c5ba8ca703a7b6ebeea901fe87a78eff018589f681e13cbed8c6cf24a5ceddc90c8cc4f4c30adcd38b9f0982d3f8ad03c9c6aeb50380f1a88f0292c3e8d34f000501e4014cfd888329cc9bbf14ff99bb0affcaa505f8cd8902fff1ad01988fb571b6db25e7c924b38d16d7df0aa7f1068feb03b7fb31000501e4013eed1ec5200cc907001a01e401e401020000110401010d0c241d01030101240404070d04051800051801110302021009300507050201020131120202020114000b09e1010ccd2beb098609f9b8dfb88707a5edf0d3e303a8bdcabdad01fed8938b9b0185b4a2b0c53cd1f8adab24b19581cd0c90b1d5ef0ae087f0bb0985c3aec103cad7fae90381ebe4eb02939b96bf4c000601b50195c7af29d9b9db1585f0c70b838a9905fabf8d0380ebc10198bfe971dae725f3cd24b38d16defb0aab95068feb03b98730000601b501811ec5200ccd06001a01b501df010008048e010dd902000cd32bf1098609fe97899bd907a9aac2befd03aa87d8b3f301ffd1b585c50185f3e4f6db3ceee887b524c2beb7d30c9694e7f10ae59788a50989eabfdf03ccb2adb70383a3bff502949e9ba150000601b101baa6b129eda785158ff3990b88aa8705fdaa930382a2df019988b77b98ab2685d324b38d16e9e527000701b101bad902000601b1019f1ec5200cd306001a01b101d8010200000dd702000cd52bf3098609ffe197929f07aabedde2db03aacb87dbb501fff9eb83d3018688fb8e8d3cf8b7fae324c8a1c9d50c988b98c70ae6f1baf3098ba29ae903ccfb93d10383e0dea30294c9f29755000601a801c6c68729f3f69315939edf0b8a8a8105fea3950382dfe90199a0d17b98ab268bd524b38d16edb327000701a801bb9f02000601a801a91ec5200cd506001a01a801d601000603f901db2bf9098607adfbafcdf503ac9595d1fb0280f38cfdfd0186c8bdd4a33d95a7d4ed24d9caffdb0c9deeaac90aec80d2dd098fc9ac8703ced5c69f038598b9ad0295ccf6f945000501ac014deba5892a87e3bd159da1b10b8fa9ef06818e9b038497870199e99f7b98ab269ddb24b38d16f89d28000701ac01bcf102000601ac01c71ec51f0cdb06001a01ac01cf0101000001070081000ce52c83098607b3e0b880cb03aee68297c50282bd9af4c30187b2acc99d3dc5b795d324f6bad9e50ca7be9df70af4c4cfe30996dff3b903d1c1c5a10387cad1930297a7a9c750000501a5014ea8c3b72aa8ef8315adfb8f0b9889d10685eba50386c8b9019ae2a17b98ab26bbe524b38d178aa328000701a501bfcf02000501a5013ff91ec51f0ce507001a01a501c3010100000daf02000cf92c97098603b487dba2d90285d1b6e1cf0189868ab3913ea5d6979f25b09a8df90cbade84d30b85ccc9ef09a58d829d03d799c3a5038caf80df029adc8ee349000601a201a380932aeb868f15cfaecb0ba9c995068fa5b9038bab9d019cd4a57b98ab26f7f924b38d17aeaf27000701a201c58b02000601a201dd1ec51e0cf906001a01a201ae01020000000cff2c9d098603b5d1e9999f0286cad8dbf90189c5ccf9a73ec2c5f1a925c1c3c3ff0cc0c196d50b8adbe1d909a9b493bb03d8f3f5f3038de6dbe9029bdf93c546000601ce01c7df952afef3b915d9b19d0baee983069290bf038ce2bb019d9cf37b98ab2789ff24b38d17b99927000701ce01c6dd02000501ce0140fb1ec51e0cff07001a01ce01a7010100000b0a04045b0301011306090b0102100a1000000070031d11072602030201010118050d05011402032d000c01d401832ca1098602879bc4d8950189eff9a88b3ed5e5d88525cd89e8830cc4adf8810b8e90c6f509aca3c9cf03da85c2a7038ee198c5029cb6c1b139000601d401e09ec12b8c91d515e088a90bb2a8f7069482c3038ddccf019dcda77b98ab27968324b38d17c0b527000701d401c7e902000601d4018f1ec51d0d8306001a01d401a301010000050103080005010101160218090c035a150701192d0416000000090a030102021348020201180611010c070202021427000a01a3010d852ca309860287c3fad6a3018a858fbfbd3edfb5cbb325d2ecfa850cc6a4a8d70b8feaf9c309addba4d903dacea8c1038f9eb6f3029ce298a7019ee6afb74fecbe972b92e0e315e3b3ef0bb488f10694fbc5038e99d9019de5c17b98ab279c8524b38d17c4830d8fd3068feb03c8af01d5e36ffd41991ec51d0d850c8d0a970983038101e701a5694d372321150f0b07050301130da10101019900330101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1549,2,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 189 0xea502000506019b010005060195020100000e8b021e120e1902010203190a0e0c01050617000676010e870200050601f50100050601ef0100050601e90100050601e50100052201e102152d06181302020118060b060105050207020301141700053c01d90100050601d70100050601d10100050601c50100050601af0100050601a9020100000da5022201171a29030101010121070803150118000518010da3021a0101010403243506011f0e180101021005021600430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1549,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 203 0xea702000506019b010005060197020100000e8b0201020103020203101f16610c0e18210804011a00073a010e870200050601f50100050601ef0100050601e90100050601e70100053b01e1022009040201061208102907181601010907060102141700054b01db020f02070711182f012d02010e0a010e050dd9020300000dd71a00050601d10100050601c50100050601af0100050601a9020100000da502191708152c4002090101010214000514010da30208031f0c050b0123151b0a100c05021200430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,false⟩],1551,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_01Block20 (.cons rankEight1155Head1303component_01Block17 (.cons rankEight1155Head1303component_01Block14 (.cons rankEight1155Head1303component_01Block11 (.cons rankEight1155Head1303component_01Block8 (.cons rankEight1155Head1303component_01Block7 (.cons rankEight1155Head1303component_01Block23 (.cons rankEight1155Head1303component_01Block22 (.cons rankEight1155Head1303component_01Block21 (.nil))))))))))
      33 657 0x13020316261a0104030119150d05040610000000010110212b03012c0411021f00060101011202000a04a6010c972bb90986159ae3b2efc709d1fed1a7890788f6bbcfed039baa9b8d8301f6e690a1b50181a39ae6eb3ae1badda523a0f084e30be0a5aca10ab5b6e89508dee393b303bcbcf88702f4f6b191028ad7e1d1799ca0df4acaf09d28b48af514abd8e50ad3ebbb05e2efa302f3fab30193e3876df3c524d19724bf9115fdc109feef068feb03aaa50187000501b6013cf31ec5210c9707001a01b6019f010100000e9502000c9f2bc1098615a8dac68ccf09d8a9949d81078dc8ecd9c5039db8b1b4ab01f8889dd2cd0181f88fc3d33b888787bd23b8849e8b0be881b4d90abca2d3ad08e4c1ffdb03bee0f18f02f6ebaac9028c86f78979ebf0a74afbeef528ced08d14b986fd0adaeba305e6d4cb02f5eedb0194c48f6ebbdd24e99f24bf91168bf90a85b7068feb03acbd0190000601b6019b1ec5210c9f06001a01b60194010200000e8f02000ca32bc5098615afd68fdb9309dbbeb5d7fd078ff2859eb1039ebfbcc7ff01f8d9a4ab990182a2c9f2873b9bad9cc923c3ceaadf0bebefb8f50abfd8c8f908e7b1b5ef03bff2edd302f7e5e7a5028cdec1e57a93d88b4b94aea128dbf2d914bfde890adeab9705e8c79f02f6e8ef0194f4d36edfe924f5a324bf911693950a88db068feb03adc901d5e36ffd3daf1ec5210ca30c910a970983038101e701a5694d372321150f0b07050301130e8e010201b9001272010dcb0200050601c50100050601bf0100052101bd021901011306071b0e181810070110050410050dbb1600052301b70100050601b10100051d01af020b0a0136070d0410070f3a010c050dad020300000da718000506019d020100000d89020109003f0101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1543,1,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2687 0xea302000c9f2bb70986159791c28d9909d0aaefc0970787db9684b3039ae3cfeadd01f6bbe38ceb01818d8392f53ad7affcfb239ae9cafd0bdea398ff0ab3d1fe8b08e4c1ffdb03bbf0d4d902f6ebaac9028aa9ffcf7987ba814afbeef528ad93ab14b986fd0adaeba305e1f0bd02f5eedb0193c9d96ebbdd24e99f24a187168bf90a85b7068feb03acbd018b000601b7019b1ec5210c9f06001a01b701a201000502f2019d02000ca32bbb0986159e87acefb509d3bdc2f8bb078a82b9cfe7039be9ebd2e901f78ca6febf0181b79ac2a13aeac69e8f23a6aa92890be28e86830ab7858adf08e7b1b5ef03bd81d8f502f7e5e7a5028b81829355000601bb0194aea128baaaff14bfde890adeab9705e3e1c902f6e8ef0193f9f56edfe924f5a324a1871693950a88db068feb03adc930000601bb01af1ec5210ca306001a01bb019c01000804b7010e9302000cab2bc3098615abf382b3ed09d9e2e9e983078ed180e6cf039df6a3a38101f8adaee1e701828bc9a0f93b90f2e0b723bdaba0a10be9e3e08b0abdeba48708ed90a29703bfa3e1ad02f9dae0dd028caf879b56000601b701c5acf928d4daa714cd8ca10ae5aaff05e7c3e102f8dd970194daad6fa881258dab24a18716a1cd0a8fa3068feb03afe130000601b701d71ec5210cab06001a01b70192010200000e8d02000caf2bc7098615b2e8ed968909dcf5bda1a70790f8a4b283039efcbf8b8d01f8fdf2d3bb0182b5e0d0a53ba48981cb23c8ebe7ad0bedcecd8f0ac19eb0db08efffd8ab03c0b4e5c902fad59db9028d8689df5b000501c5014bddeca528e1f1fb14d3e3ad0ae8eaf305e9b4ed02f9d7ab01958ac96fcc8d2599af24a18716a8e90a92c7068feb03b0ed31000501c5013deb1ec5210caf07001901c5010e8c010200001a071a0118080a02044503190c13000711c5010dfb02000cbd2bd5098609e7f6e1a6a5079981e0f9f903a2d2a0b7b701fb97e0a1a10183c9b2b5ff3be796f5d123f18de0970bfb84cadd0acd919d8108fa85d5f103c4b0b4ab02fe81f1fb028fb6d2cd50000601b501b3c9ff299084e114eb94970af58ac905f080d702fd82f10196b3ab70cab725c3bd24a18716c28b0a9e85068feb03b4d730000601b501b11ec5200cbd06001a01b501fa01000806f6010df702000cc12bd9098609eb89b4dec9079ba984c5ad03a3d8bc9fc301fbe8a492f50183f3c9e5ab3bfaad96e523fccea7a30bfeefb7e10ad0c4a9d508fcf58c8503c5c1b8c702fefcaed702908dd59150000601b101cc89ab299d9cb514f1eba30af8cabd05f1f1e302fdfd850196e3c770eec325cfc124a18716c9a70aa1a9068feb03b5e330000601b101c51ec5200cc106001a01b101f601000501b101ef02000cc72bdf098609efe5b1f2ff079ee3f9f6bb03a5a1e5fbd501fce189fdb30184b2ececad3c978ec8c3248def91f50c84cfdba70ad5d0fcd309819c9da303c79afef10380b489e102919098f74f000601b101f0e8ad29b0fff314fbedf50afdeaab05f4dbb502ffb4a30197abf171a4d525e1c724a18716d4910aa69f2a000501b101b501000601b101e31ec5200cc706001a01b101ee0100050c8401ed02000cc92be1098609f1aedbcf91079ff7cbdc9503a5e4f3efdb01fd89abf69d0184c7f8c4833ca0d9d98d2493cfb5bb0c86c591e90ad7aac2fd0982d3f8ad03c7e3c0ff0380f1a88f0291bbda994f000501ae014cfd888329b7cbdd14ff99bb0affcaa505f5d3fb02fff1ad0197c3ff71b6db25e7c924a18716d7df0aa7f1068feb03b7fb31000501ae013eed1ec5200cc907001a01ae01ec01000605c201cd2be5098609f4c1af87b507a29eefa7c903a6eb8fd7e701fdd9efe7f10184f28ff3af3cb3effaa1249f8ffcc70c8aaffeed0adaddcfd10985c3aec103c8f4c59b0381ebe4eb029292dcdd4b000601b10195c7af29c4e3b11585f0c70b838a9905f7c5870380ebc10197f49b71dae725f3cd24a18716defb0aab95068feb03b98730000601b101811ec5200ccd06001a01b101e701000502e301e102000cd32beb098609f99dac9beb07a5d9e4d8d703a8b4b9b3f901fed2d5d2af0185b1b2fab13cd0d1abff24b0b0e7990c9090a2b30adfeaa2cf0989eabfdf03cace8bc50383a3bff5029395a0c34f000601b201baa6b129d8c6ef158ff3990b88aa8705faaed90382a2df0198bcc57adba12685d324a18716e9e527000701b201bad902000601b2019f1ec5200cd306001a01b201e00102000001070081000cd52bed098609fae6d5f7fd07a6edb6beb103a8f7c7a7ff01fefaf7cb990185c6bed2873cda9cbcc924b6918adf0c9285d8f50ae1c3e8f9098ba29ae903cb96cdd30383e0dea30293c0e1e556000601b101c6c68729df92d915939edf0b8a8a8105fba79f0382dfe90198d4d37adba1268bd524a18716edb327000701b101bb9f02000601b101a91ec5200cd506001a01b101dd010005059d01d702000cdb2bf3098609ffc2d38cb307aaa8abefbf03aac0f1849101fff3ddb5d7018685e1d9893cf6fdeea724c7b1f5b10c97e5fcbb0ae6d0bbf7098fc9ac8703ccf093fd038598b9ad0294c3a5cb4f000501a8014deba58929f2f697159da1b10b8fa9ef05fe90f10384978701999cfd7adba1269ddb24a18716f89d28000701a801bcf102000601a801c71ec5200cdb06001a01a801d601000506b6010ce52bfd098607b08ac4ec8103ad90b6c8af0281bd8791e90186ef9c8fb73da6f5c19924e493a78f0ca1b18d850aef909bc90996dff3b903cfdadec30387cad19302969cebf546000501a2014ea8c3b72a93f1a915adfb8f0b9889d10682ebcf0386c8b9019a95c37adba126bbe524a187178aa328000701a201bfcf02000501a2013ff91ec51f0ce507001a01a201cb01000601a201f92c91098603b2afc1d0eb0284cfdaca8d0188c290fc933e86e4e6fd259dd68acb0cb4c7ae990b808fdaed09a58d829d03d5aff3cf038caf80df0299cff8c93f000601a201a380932ad5e7cd15cfaecb0ba9c995068ca18b038bab9d019c86cf7adba126f7f924a18717aeaf27000701a201c58b02000601a201dd1ec51e0cf906001a01a201b501010000000cff2c97098603b3f8ebacfd0285c8c0b4cb018981b483953ea3c698db25aef6f59d0cbaa7d1df0b859cadeb09a9b493bb03d789b9f9038de6dbe9029ad2bcaf46000601a501c7df952ae9cb8b15d9b19d0baee983068f8add038ce2bb019ccef97adba12789ff24a18717b99927000701a501c6dd02000501a50140fb1ec51e0cff07001a01a501af010100000dab02000d832c9b098603b4ff87958902869984a69f0189abcbb2c13eb6dcb9ef25bab7bca90cbe92bee30b88cfbabf09aca3c9cf03d89abe95038ee198c5029ba9bef349000601a501e09ec12af6e2df15e088a90bb2a8f70690fbe9038ddccf019cff957adba127968324a18717c0b527000701a501c7e902000601a5018f1ec51e0d8306001a01a501aa010200000da902000d852c9d098603b5c295898f0286c1a69f890189c0d78a973ec0a7cab925c097dfef0cc087f5a50b8aa980e909addba4d903d8e380a3038f9eb6f3029bd58095019e97d1c54fecbe972afdaec915e3b3ef0bb488f10691f4af038e99d9019d97a37adba1279c8524a18717c4830d8fd3068feb03c8af01d5e36ffd41991ec51e0d850c870a970983038101e701a5694d372321150f0b07050301130da8010201a8003f0101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1543,2,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 133 0xeaf0200050601a301000506019f010005060193020100000e8f0700051f01fd0215020301250c06060c1105012b1f0e050dfb020300000df71a00050601ef0100050601ed0100050601e90100050601e10100050601df0100050601d90100050601cd0100050601b70100050601b10100050601ad020100000dab02010900430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1543,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 137 0xeaf0200050601a501000506019f010005060193020100000e8f0700052301fd021a050108182907300209010103010302010212050dfb020300000df71e00050601f10100050601ef0100050601e90100050601e30100050601df0100050601d90100050601cd0100050601b70100050601b10100050601ad020100000dab02010900430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1531,1,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2440 0xea302000cab2bb709861596d3c1e1e909d08ed889c70787c6c0cba3039ada9daded01f6b691cedb01818a899d853ad68498eb239a82c28d0bde80ebaf0ab3b3c3fb08ed90a29703bbe6c1a902f9dae0dd028aa3f3ff56000601b401c5acf928ac9d9b14cd8ca10ae5aaff05e1dfcd02f8dd970193c6a96fa881258dab23fcfb16a1cd0a8fa3068feb03afe130000601b401d71ec5210cab06001a01b401a20100060a8e01af2bbb0986159dc2badbd509d39e9ad89b0789ebbe9ec7039bdfb3c88901f78685ab9f0181b3f6cdc13ae987aeef23a5b7cfa90be1e7efe30ab6e39fbf08efffd8ab03bcf6b59502fad59db9028afa9ff351000501ae014bddeca528b9a7df14d3e3ad0ae8eaf305e3cee902f9d7ab0193f6956fcc8d2599af23fcfb16a8e90a92c7068feb03b0ed31000501ae013deb1ec5210caf07001a01ae019d0100051190010cbd2bc9098609de94c3ebc10791ecf68285039fb1c1a3eb01f99ddaaf8d0182c6b5b7933babd2bbfd23cdb1bdcb0bef90bf990ac2ca9fed08fa85d5f103c0ee8acf02fe81f1fb028da8b9c94c000601b101b3c9ff28e78ccd14eb94970af58ac905ea948b02fd82f101959dcf70cab725c3bd23fcfb16c28b0a9e85068feb03b4d730000601b101b11ec5200cbd06001a01b1018b010100000e8702000cc12bcd098609e1a486ba95079491f3d5a903a0b6d7be8701f9edce8bd10182f0a2e7cf3bbed5d28123d8e6cae70bf2f7c3cd0ac5f9fbb108fcf58c8503c1fdfebb02fefcaed7028dfee5bd55000601b101cc89ab28f4979114f1eba30af8cabd05ec83a702fdfd850195cdbb70eec325cfc123fcfb16c9a70aa1a9068feb03b5e330000601b101c51ec5200cc106001901b1010e8602000508da01ff02000cc72bd3098609e5fbaab0930797c9b0929f03a1feb8e5b101fae5bbd6b70183af86f0a93bdb9ab38723e9f69ed10bf8d28a9b0acb81c4d709819c9da303c3d5ec9d0380b489e1028f80a7ab4f000601b501f0e8ad2987e6f714fbedf50b000601b50181e502000601b501959d71a4d525e1c723fcfb16d4910aa69f11000501b501b501000601b501e31ec5200cc706001a01b501fe01000908d401fd02000cc92bd5098609e7c38bd7bd0798dbeefbf103a2c183f2bf01fb8db5c4d90183c3fdc8c73be4dbfe8923efd0e59f0bfac5ccb50accd9b2b90982d3f8ad03c49de6930380f1a88f028fabbda54f000501e0014cfd8883298eac9914ff99bb0abbac8f04ffe7cb14000601e001ad9371b6db25e7c923fcfb16d7df0aa7f1068feb03b7fb17000501e0013eed1ec5200cc907001a01e001fc010200001b020202030c0c0828110202032904030c040818000509f901040d0321181003052b050804090201011011000a09f7010ccd2bd9098609ead2cea691079b80eccf9503a3c69a8cdb01fbdda9a19d0183edeaf9833bf7df948d23fb85f2bb0bfeacd0e90ad0898dfd0985c3aec103c5add9ff0381ebe4eb029081e9994c000601b50195c7af299bb6dd1585f0c70abbac8f0581b39702eda3a70196dcff71dae725f3cd23fcfb16defb0aab95068feb03b98730000601b501811ec5200ccd06001a01b501f7010103000705bf01f102000cd32bdf098609efa9f29c8f079eb8a98c8b03a58dfbb48501fcd596ec830184accf81dd3c94a3f593248c95c6a50c848797b70ad590d7a30989eabfdf03c785c7e10383a3bff5029183ab874f000601ae01baa6b129af86c3158ff3990b88aa8705f4b7e50382a2df0197a4e179e18d2685d323fcfb16e9e527000701ae01bad902000601ae019f1ec5200cd306001a01ae01f001020000000cd52be1098609f0f1d3c3b9079fcae7f5dd03a5d0c6c19301fcfd90daa50184c1c5d9fb3c9de5c0952491f08cf30c85fad9d10ad6e8c585098ba29ae903c7cdc1d70383e0dea30291aec18152000601b101c6c68729b5cbe515939edf0b8a8a8105f5afb30382dfe90197bcd779e18d268bd523fcfb16edb327000701b101bb9f02000601b101a91ec5200cd506001a01b101ed010100000de702000cdb2be7098609f5c8f7b9b707a382a4b2d303a798a7e8bd01fdf4fea58b018580a9e2d53cbaaaa19b24a2ffe0dd0c8bd5a09f0adbf08eab098fc9ac8703c9a5afb9038598b9ad0292b082ef55000501ab014deba58929c99bcb159da1b10b8fa9ef05f8969d03849787019884b979e18d269ddb23fcfb16f89d28000701ab01bcf102000601ab01c71ec5200cdb06001a01ab01e601000502da01db02000ce52bf1098607a8dedec2ed03a9e59faa8301ffbcdfccb50185e8fb9beb3ce9f298a524bfc4c1e30c9596eba10ae4a7b3950996dff3b903cc8d91870387cad193029487f0d149000501af014ea8c3b729e9f5f515adfb8f0b9889d105fceca30386c8b90198fc8779e18d26bbe523fcfb178aa328000701af01bfcf02000501af013ff91ec51f0ce507001a01af01da01020000010700810dc502000cf92c85098607b497d2e3a103aeff8ead8f0282cca29b890187ba9e8e973dc98286b924f8ce83ef0ca89a81a50af595fce909a58d829d03d1dcd4a3038caf80df0297b7cc9553000601ab01a380932aabaac915cfaecb0ba9c995068698af038bab9d019aeba379e18d26f7f923fcfb17aeaf27000701ab01c58b02000601ab01dd1ec51f0cf906001a01ab01c4010200000dbf02000cff2c8b098607b7cf8fa09703b0c6efd4b90283c48fe5ef0187f98296f13de5c6e7bf2589ddd7d90cadf4c7f30afa9dc68f09a9b493bb03d3b4c285038de6dbe90298b98e834f000601d201c7df952abefaaf15d9b19d0baee9830688ff99038ce2bb019bb38579e18d2789ff23fcfb17b99927000701d201c6dd02000501d20140fb1ec51f0cff07001a01d201be0102000016010d0c4103010101011d06080203070b05010114000000180c0c48230503030204070305060e2c000a02cb010d832c8f098603b1cc85eed502849483c2b30188a2efc7ad3df8c9fdc3259592e4f50cb1dbcca70afdcda1d309aca3c9cf03d4c4b5f1038ee198c502998fb9f740000601a201e09ec12acc84f315e088a90bb2a8f7068aeeb5038ddccf019be2f179e18d27968323fcfb17c0b527000701a201c7e902000601a2018f1ec51e0d8306001a01a201b901000501a2010d852c91098603b28ed0fbe30284bbfdb0d50188b7e69fcb3e828bc8c5259aedabc30cb3cf8ec10affa58fb509addba4d903d58cafe7038f9eb6f30299bacff1019cfa95e14fecbe972ad2ca9515e3b3ef0bb488f1068be683038e99d9019bfae779e18d279c8523fcfb17c4830d8fd3068feb03c8af01d5e36ffd41991ec51e0d850bfb0a970983038101e701a5694d372321150f0b07050301130db70101019f00370101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1303component_01Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1531,2,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 152 0xebf0200050601b50100050601af0100050601a501000506019f01000506018d010005060187020100000e810700050601fd0100052201f9020808020402010c0c12062b0203300c0504010102141700053a01f10100050601ef0100050601e70100050601dd0100050601c50100050601bf020100000dbb021503241421020202190f02140a020e050200000db902011f00430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1531,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 187 0xec10200050601b50100050601af0100050601a501000506019f01000506018d010005060189020100000e810700053701ff02261a071c020403020113062c0201010110050dfd1600054901f90208141810180817260506090801071000064f01f10100050601ef0100050601e90100050601dd0100052101c7021504031701110f25032d10040302010210050dc5020300000dbf020100000dbb02041f103201021b060f0308010f010e050200000db902013a00430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,false⟩],1533,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_01Block27 (.cons rankEight1155Head1303component_01Block24 (.cons rankEight1155Head1303component_01Block25 (.cons rankEight1155Head1303component_01Block26 (.cons rankEight1155Head1303component_01Block28 (.cons rankEight1155Head1303component_01Block29 (.cons rankEight1155Head1303component_01Block30 (.nil))))))))
      21 1345 0xa14010b04bb01bd020100000eb70201000a000b0abc018d2ba5098614f7ffa1d39b09c296f882f506fdaab5f189039687d2d6a701f3d1b1cdb17fcf99fdef3a818be7e122e7878b870bcd82aead0aa4ac859108d7cccc8103b6e481db02f2c499ab0287a2b49d77d5bad34a8dd1ef27f1e8f1149aff870acb8bd905d9b3c702f1c9810191f0db6d99a724b38d24a18715ebbb09f6d5068feb03a7c70185000601b201c11ec5210c8d06001a01b201bb01000601b201912ba9098614fef58cb5b709c5a9cbbb9906ffd1d9bcbd03978deebeb301f4a1f5bf857ff9b1ad9b3a94a288f522f2c7d2930bd0ed9bb10aa7df91e53c0006038d01b7f585f7040006038d0187f9b6e177fd81cf4aa6919b27ff80c5100009038d01dba4d3030006038d01a0f7020007038d01a187020018038d011a01b301b501000501b3010c9702000601da01a5ecc8e109ca85c8cfcf07838cceedcb0398d7989ac501f59adba9c30180b8d4b49d3ab183bad32383e8bce50bd6cdbef70aacebe4e3360006039001b9cecca104000603900188fbfac778b8ac8908000503900192e483030009039001de8ea503000503900192e9a1030007039001a1870200190390018701001801da01ad01000e07d901110a01af0202000707b9010ead02000c912baf09861589aebaeb9d09ca89bdd3d307838fbea3df0398d8bf9bf101f59bbfc3f70180b988f2e93ab19ba8c72383f6e5910bd6d2a1db0aacf0829708dabc829503b9d080dd02f3bed6870288fce6eb78b8dda54aa6919b2892f4b714a1d6930acecbcd05de90d102f2c3950192e9dd6dbdb324bf9124b38d15f2d709f9f9068feb03a8d3018b000601b601d51ec5210c9106001a01b601ac010200000ea502000c972bb509861593e4b0aceb09cee7e7b7a50786cc908ef9039aa2cd92b701f694e1bea10180f8cbb8ff3ace8b82d12395a09b970bdcb5b3dd0ab1ff9a8108dee393b303bbaab3ab02f4f6b1910289ffebcd78f4a5a34acaf09d28a6e1e114abd8e50ad3ebbb05e0fbd702f3fab30193b2ab6df3c524d19724b38d15fdc109feef068feb03aaa50190000501b3013cf31ec5210c9707001a01b301a401020000000c9f2bbd098615a1d6f7d9d309d5909f91bd078b9cfd9df1039cb08ab0bf01f7b6b9b6d90181cda496c73af4cad08923acace39f0be48ef6b50ab8e8e4b908e4c1ffdb03bdcdcc9302f6ebaac9028baec7a579c3dacb4afbeef528c19e9914b986fd0adaeba305e4dfdf02f5eedb019493936ebbdd24e99f24b38d168bf90a85b7068feb03acbd018d000601b6019b1ec5210c9f06001a01b60199010100000e9502000ca32bc1098615a8d09bb08709d8a4bafec9078dc5b3e5ad039db6e8ffc301f887a5b2f50181f7d0c5ab3b87eab6e523b7f387a30be7fbd7e10abc9dc9d508e7b1b5ef03bedf98c702f7e5e7a5028c85f59179ebb59f4b94aea128cebcb514bfde890adeab9705e6d1e302f6e8ef0194c3c76edfe924f5a324b38d1693950a88db068feb03adc90190000601e001af1ec5210ca306001a01e001940102000014021a090f2b050c0c0a0b020d010606100000000701181405781305180e0c1303010e28000a01bb010cab2bc9098615b6c2e2dcef09deccf2d8e1079296a0f4a5039fc4a69dcb01f9a8fdabad0182cca9a2f33baeaa849d23ceffcfab0befd59ab90ac387948d08ed90a29703c182b1af02f9dae0dd028db4d0e9019ee6afb74bc5acf928e8f8ed14cd8ca10ae5aaff05eab5eb02f8dd970195a4af6fa881258dab24b38d16a1cd0a8fa3068feb03afe101d5e36ffd3dd71ec5210cab0c8d0a970983038101e701a5694d372321150f0b07050301130e89010101b100210101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1523,1,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2141 0xcc12bc5098615ae87b99ff309dae0bcf79d078fad938ad1039ea094a7df01f8c6bfb1b9018298de93e73b96f0cee923c0f6e2bf0beafcf6950abef3879908fcf58c8503bfd182b302fefcaed7028cca9b8553000601d801cc89ab28d8e8f914f1eba30af8cabd05e88eff13000501d80194e9b370eec325cfc123e4f316c9a70aa1a9068feb03b5e318000601d801c51ec5210cc106001a01d80191010100002a07180c1506040202011817010703040506120000000f180335340f021104020a26000b07b501c72bcb098609dfb4d083cb0792e2a9cfb7039fe6f0819901f9bddce78f0182d7989dd13bb3a2a4df23d1fafcb90bf0d3d4930ac3f79faf09819c9da303c1a7dfe50380b489e1028dcb86a34b000601ae01f0e8ad28ecabcf14fbedf50b000601ae0181e502000601ae01b0e571a4d525e1c723e4f316d4910aa69f11000501ae01b501000601ae01e31ec5200cc706001a01ae018901000607b501c92bcd098609e0fbabdd850793f486bbd903a0a98ec9d701f9e5bbf9810182ec80f69f3bbcddc1b123d7d1dab70bf2c5f3bd0ac5cdfce10982d3f8ad03c1efa9cb0380f1a88f028df5ffad4b000501b1014cfd888328f2ecc114ff99bb0ab4aca704ffe7cb14000601b101c8cb71b6db25e7c923e4f316d7df0aa7f1068feb03b7fb17000501b1013eed1ec5200cc907001a01b10187010100000e8302000ccd2bd1098609e488e38ff9079697c0949d03a1adcbdad301fab4fa9ce5018395d2a7bb3bcfd3fad523e2ff96b30bf6aab2910ac8fbb7c50985c3aec103c2febd970381ebe4eb028ecbf1c155000601cb0195c7af28ffeea51585f0c70b00050cc40181b3970300050cc40195f89771dae725f3cd23e4f316defb0aab95068feb03b98718000601cb01811ec5200ccd06001901cb010e82010200000a09040201171108290403180e1c0401010112190007038c010dfb02000cd32bd7098609e8dcf69ca70799ccd6d98303a2f4a7b48d01fbac97d2bb0183d48cb1a53bec85d0cb23f483b0ad0bfc81908f0acdffcfdb0989eabfdf03c4d59ac90383a3bff5028fccdcdf50000601b101baa6b12993b0fb158ff3990b88aa8705f0bded0382a2df0196bfc9798fd52685d323e4f316e9e527000701b101bad902000601b1019f1ec5200cd306001a01b101fa01000505e401f902000cd52bd9098609eaa3d1f5e1079adeb3c5a503a3b6c5fccb01fbd3f6e4ad0183e8f589f33bf5c0ed9d23f9da8eab0bfdf3afb90acfd6ad8d098ba29ae903c59ce4af0383e0dea3028ff7d5e94f000601da01c6c6872999f1ed15939edf0b8a8a8105f1b4eb0382dfe90196d7af798fd5268bd523e4f316edb327000701da01bb9f02000601da01a91ec5200cd506001a01da01f8010200001503011d051d1f1e01180f0306010e0000003c07270237031a0f11040601020201011028000a09bb010cdb2bdf098609eef7e5828f079e93ca8a8b03a4fda1d68501fccb949a830184a7af93dd3c91f2c393248adea8a50c83ca8db70ad4dac5a3098fc9ac8703c6f3c1e1038598b9ad0290f8c1874c000501ae014deba58929adb4c3159da1b10b8fa9ef05f499e50384978701979ee1798fd5269ddb23e4f316f89d28000701ae01bcf102000601ae01c71ec5200cdb06001a01ae01f101010000000ce52be9098609f6d9afc1b107a3ec9aa7b503a7c8bac0bb01fe91eff3bd01858fbacee33cc19ad2ad24a78ffe9b0c8d85aa890add8c989d0996dff3b903c9d9b2df0387cad1930292cf9eb952000501ab014ea8c3b729cdf8fd15adfb8f0b9889d105f8ecdb0386c8b9019895df798fd526bbe523e4f3178aa328000701ab01bfcf02000501ab013ff91ec5200ce507001a01ab01e501000505a701cf02000cf92bfd098607af9dbae28903acdeec95a702819fa7a6b10186dfd1c4ef3d9feaf0e124dff3aa870c9ffbe3ad0aedefbe9109a58d829d03cfa594db038caf80df0295fcd99d49000601ab01a380932a8f81f115cfaecb0ba9c995068292c7038bab9d019a83db798fd526f7f923e4f317aeaf27000701ab01c58b02000601ab01dd1ec51f0cf906001a01ab01ce010005059501c902000cff2c83098607b2d2d1a6ef03aea5c7eee1028296c4dc8701879e8bced93dbc9cc6d724f0f7c4810ca5d2c1ab0af2f3d6a709a9b493bb03d0fbf28d038de6dbe90296fdc4bb49000601af01c7df952aa2c4c715d9b19d0baee9830684f7c1038ce2bb019acb8d798fd52789ff23e4f317b99927000701af01c6dd02000501af0140fb1ec51f0cff07001a01af01c801020000010700810dc502000d832c87098607b4f68affb303afaa84ffdd0282e682ffeb0187c7dcfff53dcf92fffb24fca4fffd0ca9b6ffff0af6a1918b09aca3c9cf03d28b85d9038ee198c50297d3b6cf53000601a201e09ec12aafc6ab15e088a90bb2a8f70686e5bd038ddccf019afad9798fd527968323e4f317c0b527000701a201c7e902000601a2018f1ec51f0d8306001a01a201c401020000000d852c89098603afeca3c89b02838de291dd0187dcc5d8c33dd8ce9ccd2581fbddfb0caba99fa90af7f7eebd09addba4d903d2d2cfbf038f9eb6f30297feafd94600050199014fecbe972ab6879d15e3b3ef0bb488f10687dcbb038e99d9019b92bf798fd5279c8523e4f317c4830d8fd3068feb03c8af31000501990141991ec51e0d8507001a019901c1010100000da902000d9d2ca109860189d6adffeb3eca94f4a525c68cc5e30cc28497a10b8c88cf9509bef7e9d103d9adc5870394fda39b029c81dcd1019c9198c950ffba9f28c9b1e713efc8f90ab4aca705a19b8702ebaeff019db087798fd527e49d23e4f317efab0aece5068feb03b4bd01d5e36ffd3bbf1ec51c0d9d0bf30a970983038101e701a5694d372321150f0b07050301130da8010200000da5023010100d02010f010b0203030107020410050201b400330101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1523,2,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 169 0xebb0200050601af0100050601ab0100050601970100050601930100051c018b02073802010401092806070703010110000545010e89020100000e830800052301fd021305010129270903020119210b010101010112050dfb020300000df91e00051c01f30209020403180c0c070104230130190e050200000de71700050601d10100050601c90100050601c50100050601c30100050601ab020100000da702010900430101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1523,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_01Block35 (.nil))
      22 1747 0x80e012e320116110404010b010104040301120000002d0101010b0d151b0a0c0101131d021301010101142b000a01e0010bfb2aff098614b6c2a4b88109a4b5b3bcaf06e7c0e1bdab038c91e6bee501edd7bdbfa37cc08df6bd38cbd7e4b321fa9b89850ba8deadd70a8497c2c308cad798a703ac87ebc102ee9d888d0280eb8da774df9da9499fb4e926f589e313fcf7910abbac8f05c7cac502eda3a7018ea8c16bf6f123fcfb23e4f315cafd09e7f3068feb03a2d10186000501e0013be71ec5210bfb07001a01e001f3010100001b1b181813020219090109020101010704010c01140000001605040301190a160a4e16030c2a000a0ceb010c872b8b098614cb81abd4e509adddd9d58b06eeab8ec6f7038f9f9df1d901efc5f8aacf7dbd828a913984bb909f229ca3bcf90bb48be9d30a8e9ff2ef08d3a5bae303afb5a6a502f18cbea10282ece3e375d4adad49e8f2ed279c8f8f1490fcb50ac5ebeb05cd94b902f091e3018fb7a56ce39524a18723e4f315e0d109f1df068feb03a5f50186000601b501a31ec5210c8706001a01b501e1010005078d01d902000c8d2b91098614d5a0efa39709b2b1ece1b906f1e0a58bdd0390e5f9cb9301f0bd95e0a57dfbbc93fb39a0ece69522ada7d6f30bb9e2c7d10a93a48b8508d7cccc8103b18c83d702f2c499ab0283edcf81768ef5af4a8dd1ef27afd1e5149aff870acb8bd905cff9b302f1c981018ffed76d99a724b38d23e4f315ebbb09f6d5068feb03a7c70189000601b501c11ec5210c8d06001a01b501d801000502ef01d302000c912b95098614dc8b9cace309b5bfa494ad06f483dee4a10391eab6dc8f01f18cd484897ea58dc59739b3e39fb922b8d592ef0bbdc786a50a96d1c5e908dabc829503b29b97a302f3bed6870284c3c19576b5fadb4aa6919b27bcd3c914a1d6930acecbcd05d1e7af02f2c3950190aea36dbdb324bf9123e4f315f2d709f9f9068feb03a8d30189000601ba01d51ec5210c9106001a01ba01d201020000010700810ecb02000c972b9b098614e6aadffb9509ba93b7a0db06f7b8f5a9870393b192b5c901f283f1b9df7ee3c7cf8139d094f5af22c9d9ace90bc39de4a30a9bd5ddff08dee393b303b3f1f4d502f4f6b1910285c4acb35e000601b601caf09d27d0969f14abd8e50ad3ebbb05d4cca902f3fab30190f5d56df3c524d19723e4f315fdc109feef068feb03aaa530000501b6013cf31ec5210c9707001a01b601ca01000504a001bf02000c9f2ba3098614f3ffba8ead09c0aea686c306fbffe8da8f0395ba8cd7c101f3a2ee81a77fb6eab1b939f681e7f722e0b4a4e10bcae6e1cb0aa2b0d3c708e4c1ffdb03b6909bed02f6ebaac90286f090db54000501b3014afbeef527ea99e714b986fd0adaeba305d8a8a102f5eedb0191d4ed6ebbdd24e99f23e4f3168bf90a85b7068feb03acbd31000601b3019b1ec5210c9f06001a01b301be01000505d8010ca32ba7098614fae9e797f909c3bbddb9b706fea3a2b2d30396bec9e8bd01f3f2aca58b7fe0bbe2d53a88f8a19b22ebe1e0dd0bcecba09f0aa5de8eab08e7b1b5ef03b79fafb902f7e5e7a50287c682ef51000601b70194aea127f79bcb14bfde890adeab9705da969d13000601b70184b96edfe924f5a323e4f31693950a88db068feb03adc917000601b701af1ec5210ca306001a01b701b9010100000eaf02000cab2baf09861588bec1ab9109c9d6cc9f9f0782ea95e3db0398c7c48ab501f591a8ecd30180b3dec58d3aaee593e32382bcd8d50bd6949dc70aacb983f308ed90a29703b9bdd6d102f9dae0dd0288f1e7975b000601b701c5acf928919f9314cd8ca10ae5aaff05ddf29513000501b70192e3d16fa881258dab23e4f316a1cd0a8fa3068feb03afe118000601b701d71ec5210cab06001a01b701ae01000501b701a902000caf2bb30986158fa8eeb4dd09cce483d29307858dcfbc9f0399cc819bb101f5e0e790b70180ddaff6a93ac1dbcd87238dea94d10bd9f8dc9b0aafe6bed708efffd8ab03baccea9d02fad59db90289c7d9ab55000501b7014bddeca5289ea0f714d3e3ad0ae8eaf305dfe09114000501b70193939d6fcc8d2599af23e4f316a8e90a92c7068feb03b0ed18000501b7013deb1ec5210caf07001a01b701a8010200000e9702000cbd2bc1098615a79d8c96a709d7d385c4a9078d89d9b28d039d9bd796e301f7f7818dd50181ef8ce2cb3b83fa95c523b5c9a6c30be798b7c10abbc5ccb508fa85d5f103bec1eee702fe81f1fb028bf4a8f1019c9198c94cb3c9ff28cbe79514eb94970af58ac905e6a18302ebaeff0194b9e770cab725c3bd23e4f316c28b0a9e85068feb03b4d701d5e36ffd3eb11ec5210cbd0bf30a970983038101e701a5694d372321150f0b07050301130e96010201ba00290101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1523,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 175 0xebb0200050601b10100050601ab0100050601990100050601930100051e018b020f0301041a19250510040a180907070210050200000e89020100000e851f00052301fd021a0119181404150318110501040a0404030112050dfb020300000dfb1e00052001f3021302181407180d0405021818090b0101010212050200000de71b00050601d10100050601cb0100050601c50100050601c30100050601ab020100000da702010900430101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,false⟩],1525,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_01Block34 (.cons rankEight1155Head1303component_01Block31 (.cons rankEight1155Head1303component_01Block32 (.cons rankEight1155Head1303component_01Block33 (.nil)))))
      18 1110 0xed7020208260201082f010f071a09040407011014001c32010ed7020a03180c0c180f0206130f0c03021401010112050200000ecf020100000ec90223000f08f9011e04010d0c13051811020203230a0302060f0101140000001904010a0122032803010217031803140101122b000a08c0010c872b93098614d8ed81999d09b48380c5d306f2f9d5dddf0391abd5c1f101f0e7808df77e91b0e8e939aae7d2c722b3a4cb910bbbe1c3db0a95868c9708d3a5bae303b1d7aedd02f18cbea102849ae8eb76a3bba549e8f2ed27b6beb71490fcb50ac5ebeb05d0f6d102f091e3019097dd6ce39524a18723fcfb15e0d109f1df068feb03a5f50186000601b501a31ec5210c8706001a01b501d5010100000ecd02000c8d2b99098614e393b6cfff09b8daa4bbd106f6b1929ad50392f3b6e99b01f1deedd8dd7ed094f1c339c7acb3cd22c4b49efb0bc1bc8aa90a9a8dd5bd08d7cccc8103b3af9cbf02f2c499ab02859caad976deaad74a8dd1ef27ca8e9d149aff870acb8bd905d3ddbb02f1c9810190dfbf6d99a724b38d23fcfb15ebbb09f6d5068feb03a7c7018f000601b501c11ec5210c8d06001a01b501cc01000501b501c702000c912b9d098614ea82afc9eb09bbe9e78aa506f8d68fedf90393f8cd83b701f2aee1b5a17efa82a1ff39daafc9d122cfe9ac970bc5a38edd0a9dbdb18108dabc829503b4bf90ab02f3bed6870285f2d6cd7785caa34aa6919b27d798e114a1d6930acecbcd05d5ccd702f2c39501918fab6dbdb324bf9123fcfb15f2d709f9f9068feb03a8d30189000601b501d51ec5210c9106001a01b501c6010200000ebf02000c972ba3098614f4a8e580cd09c0c18b80a306fc8dccaaef0395c0aeaae101f3a6cf80877fb8e6aad939f6f4aad722e0f980810bcafdd5ab0aa2c4faa708dee393b303b696fe8d02f4f6b1910286f498bb77c0b9d54acaf09d27eae8c714abd8e50ad3ebbb05d8b3c102f3fab30191d78d6df3c524d19723fcfb15fdc109feef068feb03aaa5018f000501b4013cf31ec5210c9707001a01b401be01020000000c9f2bab0986158286d6f4a509c6e0909dcb0780d7c7d1b70397cadadf9901f4c6b6b98f01808cc18bd13a9cfad6df22f7e39ab90bd2cbde930aa9a4b1af08e4c1ffdb03b8b6e5e502f6ebaac90288a0f0a358000501b4014afbeef52884fdcf14b986fd0adaeba305dc91f902f5eedb0192b6e56ebbdd24e99f23fcfb168bf90a85b7068feb03acbd31000601b4019b1ec5210c9f06001a01b401b301000501b4010ca32baf09861588f5cfee9109c9efd2ec9f0782fcc5a4db0398cff0f9b501f596aa95d30180b6aebc8d3aaffdece3238398a7d50bd6b2e2c70aacd48cf308e7b1b5ef03b9c6d9d102f7e5e7a50288f79c97019cfa95e14b94aea12892889314bfde890adeab9705de819502f6e8ef0192e6d16edfe924f5a323fcfb1693950a88db068feb03adc901d5e36ffd3daf1ec5210ca30bfb0a970983038101e701a5694d372321150f0b07050301130ead010101b100210101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1303component_01Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1511,1,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      24 2094 0xe9902000cc92bc1098609d78fdbe5b1078cd8a9dbb5039d859eccbb01f7e9c5c7bd0181e885fae33b80dfe6ad23b3d38a9b0be6c6ae890abafcec9d0982d3f8ad03bea9cedf0380f1a88f028be5e2b950000501da014cfd888328c9ccfd14ff99bb0aa9eccb04ffe7cb14000601da01b1df71b6db25e7c923c0e716d7df0aa7f1068feb03b7fb17000501da013eed1ec5200cc907001a01da0198010200000e05030107030f180c0c17012f06131400050aac0110380628021701130302030d03060e0f000b038201cd2bc5098609da9a82aed5078ef9bdbbe9039e88d68fc701f8b8b3d691018291adad8f3b93c394c123bef58ca70beaa7848d0abea6f5f10985c3aec103bfb7d1fb0381ebe4eb028cbafdfd4b000601ae0195c7af28d6c1d11585f0c70b00050cf70181b3970300050cf70194e0fb71dae725f3cd23c0e716defb0aab95068feb03b98718000601ae01811ec5200ccd06001a01ae0193010006038201d32bcb098609dee9bc9ccb0792ab9b8cb7039fcde9b49901f9aed8ec8f0182cfa8b8d13bafd899df23cfe88fb90beff885930ac3a684af0989eabfdf03c18cd6e50383a3bff5028dbae7a34b000601d401baa6b128e9f0cf158ff3990b88aa8705eac6f90382a2df0195a7e57895c12685d323c0e716e9e527000701d401bad902000601d4019f1ec5200cd306001a01d4018b010100001b0405181d050e15032e0e0d0c000000041903152e0e0309180c020b0c22000a07ae010cd52bcd098609e0aecfc19d0793bbe4fcd103a08fc595df01f9d68ff3b90182e3fc91e73bb989f0e923d5b990bf0bf1e8b0950ac4fb8999098ba29ae903c1d3d8b30383e0dea3028de5b5854c000601ae01c6c68728f0aaf915939edf0b8a8a8105ebbcff0382dfe90195bfb37895c1268bd523c0e716edb327000701ae01bb9f02000601ae01a91ec5200cd506001a01ae018901000507a9010cdb2bd3098609e4fe89af930796edc2cd9f03a1d4d8bab101faccb589b70183a1f79da93bd59ef68723e6ac93d10bf7b9b19b0ac9fa97d7098fc9ac8703c3a8dd9d038598b9ad028ee59eab4c000501b2014deba5892983d9f7159da1b10b8fa9ef05ee9f91038497870196869d7895c1269ddb23c0e716f89d28000701b201bcf102000601b201c71ec5200cdb06001901b2010e8102000807a401000ce52bdd098609ecd7e9e6ad079cc0b3fea103a49da3a28f01fc91c8ae8901848999db973c8497a9b92482c198ef0c80eb88a50ad2a3afe90996dff3b903c68be5a30387cad1930290baa3954d000501bf014ea8c3b729a3fdc915adfb8f0b9889d105f2edaf0386c8b90196fca37895c126bbe523c0e7178aa30d8fd3068feb03bfcf3100050795013ff91ec5200ce507001a01c001f501000505f2010101144a010a22030116040c0c0008038d01df02000cf92bf1098607a7e696e0a503a9aeb8f1cb01ff9beef7ad0185d7ded6f33ce288909d24baeba3ab0c93ceb6b90ae2f5e08d09a58d829d03cbd1f5af038caf80df0293e4ace949000601b001a3809329e4c4ed15cfaecb0ba9c99505fc89eb038bab9d0198e8af7895c126f7f923c0e717aeaf27000701b001c58b02000701b001dd1ec51f0cf906001a01b001de010203000704b201d902000cff2bf7098607ab97f4b0f303aaf3cc969d028092948dab018695d9e2b53cfe9d95bb24cbdea6bd0c999fb7bf0ae7f4eecb09a9b493bb03cda6fa99038de6dbe90294e4968f49000601d901c7df9529f7f3eb15d9b19d0baee98305feebfd038ce2bb0199af997895c12789ff23c0e717b99927000701d901c6dd02000601d90140fb1ec51f0cff07001a01d901d801020000180f05471d160101030c0103030101011000000017021814041816021b1002020102070c0202122c000a06ab010d832bfb098607adb98891a703abf783d9a90280e1829bff0186bf8194e13d9180c3cf24d780a8c90c9d808dc30aeb9ef89f09aca3c9cf03ceb4fdb5038ee198c50295b9b1d346000601a901e09ec12a84e8bf15e088a90bb2a8f70680d889038ddccf0199deb57895c127968323c0e717c0b527000701a901c7e902000701a9018f1ec51f0d8306001a01a901d301000504fb010d852bfd098607aec9d281c103acb8dfbaef028188b9a3a90186d3d4edf73d9ab29ad924dcd1a9cf0c9ef0b8c50aecf3fd8909addba4d903cefbff83038f9eb6f30295e3ffb546000501a4014fecbe972a8ba2e915e3b3ef0bb488f10681ce8f038e99d90199f6837895c1279c8523c0e717c4830d8fd3078cfb03c8af01f7f30181ed41991ec51f0d853e001a01a301d101010000010700810db902000d9d2c9509860284e1cdfba10188cbc19bff3e8b86afd125a09db6970cb5b4bcdd0b80f0b78109bef7e9d103d5d092ab0394fda39b0299e3a4cd47000501990150ffba9f28a0bc8b080009019901a19b8703000601990191ab7895c127e49d23c0e717efab0aece5068feb03b4bd1700090199011d0d9d03001a019901b8010200000db502000be72c9909860188f4e8ceab3e9de9dde525abbfb8a30cb99592e10b849ac0d509c1e79fe503d6de95c70395f7dff7029ab8c0913d000601960197f9cb28acd2a7070009019601a2e6d3030006019601c0c77895c127f0a123c0e717f6c70af089068feb03b5c117000b019601a101001a019601b401020000000da32c9b0986018989bca7c13ea79bb4ef25b190b9a90cbb85bde30b85efc5bf09c39efaef03d7a597950396b4fea5029ae38df3019af3dce551a499a128b2ddb513dbc3d50aa9eccb05a3ccb902e8c0c3019cd8957895c127f6a323c0e715a6f10af1db068feb03b68301d5e36ffd3b831ec51c0da30be70a970983038101e701a5694d372321150f0b07050301130db101010199002d0101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1511,2,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 228 0xecd0212040502050d0b1a18180c2d060207011300066c01c10100050601bd0100052001a90210010112060c3601020101190e1601090102121500052801a501000506019d0100050601990100051c019502020402193906020501010f1109200e1100051e018d020100000e8b02040b021906182e0101060e041714020418000543010e830200050601f70100051f01e102030201010a0e111d561d032d1f010e050ddf020300000dd91a00051e01d502171b0a0e1e0b04031701180d0404020210050200000dd31900050601b90100050601b5020100000db302010900430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1511,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_01Block40 (.nil))
      28 2239 0xbf32aeb098621cccdc58db31494aec388850994f29ebdeb06dc8fc182d70386fbb4e9f901eaca868caf7aeff780b137ed87c5ff21c1b7dd990b95e7f4b309f3b49ccf08c4f8abff03a6bc89c502eca88ed501fdbdd2c3739c82cd48eeb69126b480ef13efc8f90ab4aca705bea4d970000501b2018cbac56baed923e4f323c0e715bcc509e1ab068feb03a0b918000601b201bf1ec5220bf306001a01b20193010005049a010bfb2af3098614a1f5b9cabd099b86ebd0b306e0d1e8c3bf038982a3f09101ebe7e2a9d77bc2c5e5893892cea2a721d7fbe1b10b9da9a0bb09fa88aff708cad798a703a8d88ffd02ee9d888d01fee889cb73e9bec5499fb4e926cdea9713fcf7910abbac8f05c1fcf169000501b5018d98fd6bf6f123fcfb23c0e715cafd09e7f3068feb03a2d118000501b5013be71ec5210bfb07001901b5010f87020005049b01f502000c872aff098614b69febae9109a4a5dfac9f06e7b5a3e4db038c8ccab9b501edd4acd5d37cbebbfc8d38caf8ace321f9e1e7d50ba8cba2c70a8486ccf308d3a5bae303ac8299d102f18cbea10280e7dc9774ddd8b949e8f2ed26f4c8931490fcb50ac5ebeb05c7c1956c000601b301a6d16ce39524a18723c0e715e0d109f1df068feb03a5f517000601b301a31ec5210c8706001a01b301f40100050f81010c8d2b85098614c0b5849ffb09a8f5999a9506eae781b5a9038dd1ddde8701eecad1ebd17cfcb787cf38e78db281228ad4eae70bae9ca3cd0a8985dbb108d7cccc8103add79ebb02f2c499ab0281e7c5bd51000601b3018dd1ef2787f791149aff870acb8bd905caa3a713000501b3018eedbb6d99a724b38d23c0e715ebbb09f6d5068feb03a7c718000601b301c11ec5210c8d06001a01b301eb01010000000c912b89098614c798bfc19709abffbfe3b906ed889595dd038ed595a19301ef99bffaa57da5deb9fb38f9f0e0952295f6ecf30bb1fcf9d10a8cafe58508dabc829503aee5a1d702f3bed6870282bce18157000601b601a6919b2794ebe514a1d6930acecbcd05cc8fb313000601b6019cd76dbdb324bf9123c0e715f2d709f9f9068feb03a8d317000601b601d51ec5210c9106001a01b601e501000504df01dd02000c972b8f098614d1add8b38109b0cef9d1af06f0b9f2e6ab03909aa8c5e501f08fe590a37de3d9c5bd399685e5b322a6e9f0850bb7cdfad70a91aef3c308dee393b303b0baa6c102f4f6b1910283bccaa754000601cc01caf09d27a89ae314abd8e50ad3ebbb05cef1c513000501cc018fe3c16df3c524d19723c0e715fdc109feef068feb03aaa518000501cc013cf31ec5210c9707001a01cc01dc01020000041702063b0202031813110a010213000806ab010ed102000c9f2b97098614def4cef5b909b6e3c6e3f706f4fc9aa7930392a197cbfd01f1adc1adcb7eb6a8aa9539bbccc1db22bdadf49d0bbf8fa6df0a988386eb08e4c1ffdb03b2d6acf902f6ebaac90284e781af55000501dd014afbeef527c2848b14b986fd0adaeba305d2c9dd14000601dd01c1f96ebbdd24e99f23c0e7168bf90a85b7068feb03acbd17000601dd019b1ec5210c9f06001a01dd01d0010200000f0405180e0917130202020118220906100000000a0c051515181732021102060c26000b04cd01a32b9b098614e5d88a96d509b9ededad9b06f79dae87c70393a4cf8f8901f1fcafbc9f7edfcfdcc139ceafefef22c8cff6a90bc2effce30a9bad90bf08e7b1b5ef03b3e4b09502f7e5e7a50285bc9cf350000601b60194aea127cef8df14bfde890adeab9705d4b5e913000501b60190f1956edfe924f5a323c0e71693950a88db068feb03adc918000601b601af1ec5210ca306001a01b601cb01000504ce01c102000cab2ba3098614f39f80d98d09c082babfe306fbdfd5c8af0395abbe95a101f39a8bd9c77fb29ec19939f3f6cc9722df93fac10bcab1a8eb0aa281a3e708ed90a29703b680b6cd02f9dae0dd0286e6d3fb54000601b601c5acf927e8e28714cd8ca10ae5aaff05d88e8113000601b601cfcd6fa881258dab23c0e716a1cd0a8fa3068feb03afe117000601b601d71ec5210cab06001a01b601c001000504cf01bb02000caf2ba7098614fa82bbfaa909c38ce1898706fe80e9a8e30396aef5d8ad01f3e8f9e89b7fdbc5f3c53a86d9faab22eab5fccd0bce91feef0aa5abadbb08efffd8ab03b78eb9e902fad59db90287bbefbf54000501e2014bddeca527f5d6db14d3e3ad0ae8eaf305d9fa8d14000501e20191fee96fcc8d2599af23c0e716a8e90a92c7068feb03b0ed18000501e2013deb1ec5210caf07001a01e201ba010200003b0c02180f0801300505020104020201010212000000130519141306160302131c0316010e2a000a04a9010cbd2bb509861591decbaecb09cdf0e889c50785f4eeba990399faf8839701f5fcfb9bc10180ec8fe3df3ac8b5dbf12391ed83f70bdba4abfd0ab0fecfa108fa85d5f103baffc58b02fe81f1fb0289e68fed52000601b701b3c9ff28a2ef8114eb94970af58ac905e0b4b713000601b701a48b70cab725c3bd23c0e716c28b0a9e85068feb03b4d717000601b701b11ec5210cbd06001a01b701a7010100000ea302000cc12bb909861598c286cfe709d0fb8ed2e9078896829acd039afeafc6a301f6cbe9aa95018195b7968b3adb998a85239d8f86830bdf8582810ab4a8d8f508fcf58c8503bc8dc8a702fefcaed7028abbabb15b000601b701cc89ab28afe3d514f1eba30af8cabd05e2a0c313000501b70193d3a770eec325cfc123c0e716c9a70aa1a9068feb03b5e318000601b701c51ec5210cc106001a01b701a2010200000e9b02000cc72bbf098615a2d79fc1d109d5cac8c0df078bc7dfeb9b039cc3c2eaf501f7c28ec0930181d3b2a1cd3af7ae8fa323ae8289950be4d683870ab9a7e7b309819c9da303bde2cd910380b489e1028bbb94d7019af3dce54cf0e8ad28c392d314fbedf50afdeaab05e582d502e8c0c301949a9171a4d525e1c723c0e716d4910aa69f068feb03b7b501d5e36ffd3ee31ec5210cc70be70a970983038101e701a5694d372321150f0b07050301130e9a010201ba00350101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1511,1,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 228 0xecd021a0d022026040601181e03060105031200075001c30100050601bd0100052001a90203011f0a06020629041b1809010304040202121500052a01a501000506019d01000506019b0100051e0195020219100810080a070101022d06091000081e018d020100000e8b021b180a0602060d040402011811100f0110050200000e831f00050601f70100052301e102150406011701040e1c0f040619230204040412050ddf020300000dd91e00051c01d50203030d1214181c18150c050703010e050200000dd31700050601b90100050601b5020100000db302010900430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,false⟩,⟨1511,1,false⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_01Block42 (.cons rankEight1155Head1303component_01Block41 (.cons rankEight1155Head1303component_01Block43 (.nil))))
      18 106 0xf9702000b5d01f70100195d01130214071602171009260a030c020701101100255f010f95020100000f890800050601f50100050601ed0100050601e70100050601df020100000ed302151f171909060203020116020a0c0304140112050ed102032000230101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1499,1,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 2667 0xecd02000caf2b9b098614e4dc89bff509b9b5bebffb06f6f48395a7039391ea95a901f1f18cbfff7ed9dbf0e139cbd8a7cf22c781e4c90bc2aba1c30a9af09c9f08efffd8ab03b3d089b502fad59db90285b085d355000501b3014bddeca527cd8cbf14d3e3ad0ae8eaf305d4948914000501b30190eab56fcc8d2599af239cdb16a8e90a92c7068feb03b0ed18000501b3013deb1ec5210caf07001a01b301cc01000604a101bd2ba9098614fca08ac6ef09c48ecacee106fee083c2a50396da98efcb01f482f5a9ad7fe992e4f33a8cf1a29d22ee90e1ab0bcfb0a0b90aa6b7d28d08fa85d5f103b7bd9baf02fe81f1fb0287d7f6e950000601b701b3c9ff27f9f6ed14eb94970af58ac905dac7eb13000601b7018eaf70cab725c3bd239cdb16c28b0a9e85110005129101d701000601b701b11ec5210cbd06001a01b701b901000504a201b502000cc12bad09861582fcd3ffdb09c795e0aeb50780fef1aac90397dccae4e701f4d193a2f10180929098af3a9fc1c5a122f9a7a9c70bd38d8ded0aa9deaad108fcf58c8503b8ca8e9b02fefcaed70288acbbdd55000601b701cc89ab2886deb114f1eba30af8cabd05dcb212000610da0192bd9b70eec325cfc1239cdb16c9a70aa1a912000511f501e301000601b701c51ec5210cc106001a01b701b4010200000ead02000cc72bb30986158d87c294fd09cbe0c0fdf30784ad9686ff0399a095d4d101f5c6c099970180cfcca5c93abbb9f9e7238a8995f10bd8d8b1fb0aaed8afb709819c9da303ba9dbabd0380b489e10289aba38b5b000601b401f0e8ad2899f9d714fbedf50afdeaab05df91b113000601b40183bd71a4d525e1c7239cdb16d4910aa69f11000501b401b501000601b401e31ec5210cc706001a01b401ac01000602eb01c92bb509861590b5e6f1b309cda48beddd0785bcccfb910399e1aecf9f01f5edcf95f90180e48affa73ac4e28ba9238fd4b9ff0bdac6e8d50ab0abdbd90982d3f8ad03bae3f3f30380f1a88f0289d5c5c551000501b7014cfd888328a0adb914ff99bb0affcaa505e0861300060ccd01939af371b6db25e7c9239cdb16d7df0aa7f1068feb03b7fb18000501b7013eed1ec5210cc907001a01b701a901000502e501a502000ccd2bb90986159792b0aa9f09d0aba1cdb10787dbbae3b5039ae3e0c4bb01f6bbed8fbd01818d88b2e33ad7b2aead239aeb829b0bdea3d6890ab3d2b49d0985c3aec103bbf0e6df0381ebe4eb028aaa8ab955000601ae0195c7af28ad94fd1585f0c70b838a9905e1f0db0380ebc10193c9df779bad25f3cd239cdb16defb0aab95068feb03b98730000601ae01811ec5210ccd06001a01ae01a401000605ed01d32bbf098609d4f6829cef078b89dfbfeb039ca7abb4a501f7b19a85e30181cac4bffd3af3aae2f323abcceec50be3eefa970ab8ccb9830989eabfdf03bdc493810383a3bff5028ba8f1e74b000601b101baa6b128c0b0a3158ff3990b88aa8705e4d0850382a2df01949081779bad2685d3239cdb16e9e527000701b101bad902000601b1019f1ec5200cd306001a01b1019d010005038d019b02000cd52bc1098609d6b9cd8cd9078c9996b3fd039ce8c4aef301f7d8a982c50181df8399db3afcd2f4b523b19892d30be5ddb0f10aba9fe5a5098ba29ae903be8accb70383e0dea3028bd394a14f000601dc01c6c68728c6e48515939edf0b8a8a8105e5c5930382dfe90194a7b7779bad268bd5239cdb16edb327000701dc01bb9f02000601dc01a91ec5200cd506001a01dc019a01020000020203300a14090202020101012e020c0c01120000001701183804040303010a0f1d0e060e2a000a0be8010cdb2bc7098609db84addc97078fc7bb90b3039eac8f9edd01f8cdd5f8eb01829cbfa6f53b98cba8fb23c1f9fefd0beba8d4ff0abf99ea8b098fc9ac8703bfddf8d9038598b9ad028cd1fbcf4c000501b1014deba58928d9ffab159da1b10b8fa9ef05e8a4bd038497870194edd9779bad269ddb239cdb16f89d0d8fd3068feb03bcf131000507fd013fc71ec5200cdb07001a01b20193010100000e8702000ce52bd1098609e2d6a48ba9079594cdd58d03a0f28c83e301fa91a0e8d5018382f8e7cb3bc79480c523ddf2b3c30bf4d0e6c10ac7bac7b50996dff3b903c2be97e70387cad193028ea5a7f155000501a9014ea8c3b728fa829515adfb8f0b9889d105ecee830386c8b90195e2e7779bad26bbe5239cdb178aa328000701a901bfcf02000601a9013ff91ec5200ce507001901a9010e860200050481010cf92be5098607a0aef2dec103a5fe85cdef01fd98b6c8a90184cfebe8f73ca4a5afd92495e39ccf0c87a189c50ad7fc828909a58d829d03c7fed683038caf80df0291cc80b546000601ac01a3809329ba87e915cfaecb0ba9c99505f6818f038bab9d0197cd83779bad26f7f9239cdb17aeaf27000701ac01c58b02000701ac01dd1ec51f0cf906001a01ac01ef010100000de902000cff2beb098607a3dd97baf703a7c1d0bdd901fe8de3becf01858da7f6913cc09de49f24a6c588f90c8cecadd30adcf686ef09a9b493bb03c9d282a5038de6dbe90292cae7e34f000601ac01c7df9529cda38f15d9b19d0baee98305f8e0b9038ce2bb019893a5779bad2789ff239cdb17b99927000701ac01c6dd02000601ac0140fb1ec51f0cff07001a01ac01e8010200000de502000d832bef098607a5fc85a39b03a8c482b2f501fedc81b8930185b6a5a9cd3cd2ee87a324b1dbd1950c90c99b870ae09cdfb309aca3c9cf03cadef591038ee198c502939facd74f000601a901e09ec127a986b107000901a90196efd903000601a901c291779bad279683239cdb17c0b50e000701a901c7e902000701a9018f1ec51f0d8306001a01a901e401020000000d852bf1098607a78bbc97ad03a9859badc301ff8390b4f50185cae483ab3cdc9698e524b7a6f5a30c92b7d1e10ae1f08bd509addba4d903cba5aec7038f9eb6f30293c9cf910199d6a1814fecbe9727af8ba759000901a20197d5bf03000501a20198d9c7779bad279c85239cdb17c4830d8fd30785df03c8af01f5f70180e941991ec51f0d8525001a01a101e101000601a1019d2c89098603af93c6eceb0282d8c48e8d0187c0d4b8933dcbf7eafd24faaea6cb0ca8e4e2990af5d89eed09bef7e9d103d1f2dfcf0394fda39b0297c4ecc97f8882e747dbba8927f7c6af4b0009019b01a19b87030005019b019af2cf77acd727e49d239cdb17efab0aece5068feb03b4bd180009019b011e0d9d03001a019b01c7010006019b01a12c8d09860283a6e287d10187e9d1ebcf3ddec88e812585c4eee70cacc1cfcd0af8fef7b109c1e79fe503d2ffd2bb0395f7dff701f3c7ece17faeb9b33d0005019b0183d09b030009019b01a2e6d3030006019b01a1bb77d0e327f0a1239cdb17f6c70af089068feb03b5c117000b019b01a101001a019b01c3010005019b010da32c8f09860283cdf184b30187fe90c5ad3de7f09fc3258b9092f50caeb086a70afad2a3d309c39efaef03d3c68bf10396b4fea501f3eccbe37fc1d4d947dbba892889d59113c7beb10a9facef05a3ccb902e5d287019bb8f177e2e927f6a3239cdb15919d0af1db068feb03b68301d5e36ffd3ac71ec51d0da30bdb0a970983038101e701a5694d372321150f0b07050301130dc101010198003d0101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1499,2,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 132 0xedf0200050601d50100050601cf0100050601bb0100050601b50100050601af0100050601ab0100050601a701000506019f01000506019d020100000e95020f0201490412260a041c0a050200000e891900050601f10100050601e90100050601e50100050601e30100050601c90100050601c5020100000dc302010900430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1499,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_01Block45 (.nil))
      22 1659 0xfbd02000be72ad309862188eaf4c19b13ebd9dfc0dd0982b4b7869306cec8cac09f0380e6e7d7b101e6f0f1b4b778f88ad2a936fcb3b18720fdebd0d10affa3f09b09dfb7e2d708bcaa89c3039fe7f69d02e9b8d8c101f9beadab71b3cee548a4f88d25e6c4f713dbc3d50aa9eccb05b39c9173000501b8018a9f9d6ac2b523c0e7239cdb15a6f109d7bf068feb039d9518000601b801831ec5220be706001a01b801bc01000502ed010bf32adf098621aab9e3ddb713ffefbbeba1098bc9f8a58f06d5a593f98b0383edfdb78501e8dbcba18379f382ecdd37b4a49a93219fafa9a50b8abab8b709e9abeca308c4f8abff03a38ecee102eca88ed501fbbbfc8772a6f2c948eeb691268cfbc313efc8f90ab4aca705b8dae56f000501b5018babe16baed923e4f3239cdb15bcc509e1ab068feb03a0b918000601b501bf1ec5220bf306001a01b501a7010100000f9b02000bfb2ae70986148da8cedcf90991d8a3e4b706d9e2efc9d30385f2e1a1bd01e9f887948b7ac4fdd3d537d9c4e09b21b5dcb9dd0b91f4939f09eff99dab08cad798a703a5a8b4b902ee9d888d01fce585ef72f3dfe1499fb4e926a6cacb13fcf7910abbac8f05bcaf9d72000501b3018c89b96bf6f123fcfb239cdb15cafd09e7f3068feb03a2d118000501b3013be71ec5210bfb07001a01b3019a01000604a301872af3098614a1beab87bd099aede583b306e0bfb982bf0388f9f7819101ebe2e180d77bbff5ee893891b5c9a721d7a092b10b9d8adbbb09f9eda6f708d3a5bae303a8cf8cfd02f18cbea101fee2d4cb50000501b60149e8f2ed26cd81971490fcb50ac5ebeb05c1edf114000601b60195fd6ce39524a187239cdb15e0d109f1df068feb03a5f517000601b601a31ec5210c8706001901b6010f87020005078901ff02000c8d2af9098614abc9999cdf099fb8c5d2f106e3eddddef5038abdc1f0fb01ecd88df6fd7bfdb1fba338adadfded21e881fedb0ba2d5ffc909fee7abdd08d7cccc8103aaa2b99f02f2c499ab01ffe1bbf954000601ba018dd1ef26e09cbd149aff870acb8bd905c4cd9b13000501ba018ddc9f6d99a724b38d239cdb15ebbb09f6d5068feb03a7c718000601ba01c11ec5210c8d06001a01ba01fe01020000010700810ef902000c912afd098614b2a5e2d5cb09a2bfdbb2c506e68ccbc799038bbff3e69701eda6abf0c17ca6afaedf38bffea0f121f398c6f70ba6b2ecfd0a828e84a108dabc829503abafac8b02f3bed6870280b680ed5e000601b301a6919b26ed848114a1d6930acecbcd05c6b7b713000601b3018b8b6dbdb324bf91239cdb15f2d709f9f9068feb03a8d317000601b301d51ec5210c9106001a01b301f801000505cf010c972b83098614bcb0d0eaed09a78abc828306e9baf0a3cf038d83bed68101ee9bd8e6e77ce3ebbbf938dbf6d5b72283fab3a10babfe918b0a8788898708dee393b303ad82d8ad02f4f6b1910281b4e89b51000601b301caf09d27809fa714abd8e50ad3ebbb05c996e113000501b3018ed1ad6df3c524d197239cdb15fdc109feef068feb03aaa518000501b3013cf31ec5210c9707001a01b301ef01000601b3019f2b8b098614c9e9e3dcc509ad98e7c1ab06edf8cbf497038f88a2c0b901efb894d9ef7db5e6a2f13981979bbf229aa7c3d90bb3b7ebf30a8dd5ba8f08e4c1ffdb03af9cbe8502f6ebaac90282ddf28350000501b3014afbeef52799eeaf14b986fd0adaeba305cceb9914000601b301af856ebbdd24e99f239cdb168bf90a85b7068feb03acbd17000601b3019b1ec5210c9f06001a01b301e301010000000ca32b8f098614d0c6ad95b109b09ffda0ff06f097b9dcbb03908ad4b5d501f086b2d3b37ddee3d6ad3993e7bec322a5be8bf50bb794d9a70a90fc92d308e7b1b5ef03b0a9b0f102f7e5e7a50283b2b6f757000601b60194aea127a6d5f314bfde890adeab9705ced5b513000501b6018fddf16edfe924f5a3239cdb1693950a88db068feb03adc918000601b601af1ec5210ca306001a01b601dd010100000ed302000cab2b97098614ddffc0878909b6aea8e0a706f4d595ad8303928fb8a08d01f1a2eec6bb7eb0debda539b98884cb22bbeb9cad0bbeceb48f0a97c9c3db08ed90a29703b2c396c902f9dae0dd0284dbc0df0199d6a1814bc5acf927c0a4fb14cd8ca10ae5aaff05d2a9ed02e5d2870190bbc96fa881258dab239cdb16a1cd0a8fa3068feb03afe101d5e36ffd3dd71ec5210cab0bdb0a970983038101e701a5694d372321150f0b07050301130ed2010201b900290101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1303component_01Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1499,1,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 135 0xedf0200050601d50100050601cf0100050601bb0100050601b70100050601af0100050601ab0100050601a701000506019f01000506019d020100000e950218019a100d02141508050c05030c050200000e891c00050601f10100050601eb0100050601e50100050601e30100050601c90100050601c5020100000dc302010900430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,false⟩,⟨1499,1,false⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_01Block47 (.cons rankEight1155Head1303component_01Block46 (.cons rankEight1155Head1303component_01Block48 (.nil))))
      20 114 0xfbf0200050601ab01000b67018b01000d670108020401021817310f09060f031007021011003565010fbd0200050601a901000506019d010005060189020100000f810700051f01fb0217011a093802021b1602130203010e050ef9020300000ef1020100000ee502012200270101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1493,1,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2511 0xcc12ba7098614f899fad7d509c2a3899c9b06fdb3a8f2c703968bd8b48901f3d3e89f9f7fd0bcd9c13a81d5e2ef22e7b3bba90bcd9193e30aa4b993bf08fcf58c8503b6e8b19502fefcaed70287a583f352000601b401cc89ab27f29bdf14f1eba30af8cabd05d9bae91300050bbd0191f29570eec325cfc1238ad516c9a70aa1a9068feb03b5e318000601b401c51ec5210cc106001a01b401bd01000601b401c72bad098615829fd3bed309c6ebbd9cbd0780dff194f10397cebf89bf01f4c8d985d901808dd9a7c73a9dbfef8922f88cdc9f0bd2d9c9b50aa9b0d3b909819c9da303b8baf1930380b489e10288a3aaa551000601b401f0e8ad2885ad9914fbedf50afdeaab05dc98df02ffb4a30192b89376dea325e1c7238ad516d4910aa69f2a000501b401b501000601b401e31ec5210cc706001a01b401b501000601b401c92baf09861585cc9be0fd09c8aea3f1f30781eedecaff03988fb6d0d101f4efd3fd970180a28dc1c93aa6e39de722fdd591f10bd4c785fb0aab8393b70982d3f8ad03b98186bd0380f1a88f0288cdb78b51000501b4014cfd8883288bddd714ff99bb0affcaa505dd8db102fff1ad0192cfbd76dea325e7c9238ad516d7df0aa7f1068feb03b7fb31000501b4013eed1ec5210cc907001a01b401b3010006049d01cd2bb30986158ca5aca5d109cbb3f19cdf07848cb9b79b039991a5def501f5bdc9ec930180caf5f5cd3ab9a9fba32388e5fd950bd8a1ff870aaea893b30985c3aec103ba8db1910381ebe4eb0289a1d0d751000601bb0195c7af2898bed31585f0c70b838a9905def6d50380ebc10192fe9176dea325f3cd238ad516defb0aab95068feb03b98730000601bb01811ec5210ccd06001a01bb01ad01010000010700810ea702000cd32bb909861596ab858ccf09cffca59d810787b981d9c5039ad48cb4ab01f6b2bad2cd01818892c3d33ad59487bd2399bf9e8b0bddeab4d90ab39fd3ad0989eabfdf03bbdff18f0383a3bff5028a9ff7895f000601ae01baa6b128abd08d158ff3990b88aa8705e1d4cb0382a2df0193c48f76dea32685d3238ad516e9e527000701ae01bad902000601ae019f1ec5210cd306001a01ae01a60100050ba7010cd52bbb098609d1bf8bf2b70788c7ef8fd3039b9583fbbd01f6d9b5ca8b01819cc6ddd53adeb7b69b239f87d3dd0bdfd7f19f0ab4f293ab098ba29ae903bca686b90383e0dea3028aca83ef4c000601ae01c6c68728b280cb15939edf0b8a8a8105e2c99d0382dfe90193dbb976dea3268bd5238ad516edb30d8fd3068feb03bb9f30000509f9013fa91ec5200cd507001a01af01a301000601af01db2bc1098609d687bff2d9078bf4b7b1fd039cd7ead0f301f7cea6b0c50181d9e3abdb3afaa1c2b523afe0f4d30be5a0a6f10ab9e9d3a5098fc9ac8703bdf8c6b7038598b9ad028bc8aaa14b000501af014deba58928c59285159da1b10b8fa9ef05e5a793038497870194a1b776dea3269ddb238ad516f89d28000701af01bcf102000701af01c71ec5200cdb06001a01af019b01000509ec010ce52bcb098609ddd5c19de70791bedac0c3039f9cc0b4cd01f9918d85fb0182bfe8ade53ba8d2ac8b23cbcb80ed0beec3d5cf0ac286939b0996dff3b903c0d7b1890387cad193028d9aea9f4c000501db014ea8c3b728e584bb15adfb8f0b9889d105e9eead0386c8b90195968976dea326bbe5238ad5178aa328000701db01bfcf02000601db013ff91ec5200ce507001901db010e8f010100001108320f02020101032d0a0a0202020210000000111f2e1504010e2002040e0501010e29000a0acd010cf92bdf098609ecf1c3f483079cd3a0ddcf03a4a5ebfc8101fc96dab0e701848bf2b1f93c85b3ffb724839f99a10c818ab38b0ad2bf938709a58d829d03c69586ad038caf80df0290bfea9b4c000601c401a3809326f6eacd07000901c40192f2db03000501c40196ffad76dea326f7f9238ad517aeaf0f000701c401c58b02000701c401dd1ec5200cf906001a01c401f70101000021011a0e220f040101032a1503010204101600070984010df102000cff2be50986079fffe8fff903a5e8d2d1b701fd8bcb97a10184c98effff3ca19e8bd12493f8ba970c86d2e8dd0ad7b6d38109a9b493bb03c7e7c6ab038de6dbe90291be90cd4a000601ac01c7df952788f08b07000901ac0195a48d03000601ac01c5ab76dea32789ff238ad517b9990e000701ac01c6dd02000601ac0140fb1ec51f0cff07001a01ac01f001000501ac01ed02000d832be9098607a29dc3ec9503a6eac1dfdb01fdd9c1869d0184f1f7b4833cb3e4e98d249f89a5bb0c8aade1e90adadbd2fd09aca3c9cf03c8f3f0ff038ee198c5029292aa9949000601ac01e09ec12794f3df07000901ac0196efd903000501ac0197f3ff76dea3279683238ad517c0b50f000701ac01c7e902000701ac018f1ec51f0d8306001a01ac01ec01000501ac01eb02000d852beb098607a3acb1a2a303a7abb9a6ed01fe80bbfddb018586abce853cbd8897eb24a4d1db8d0c8c9b9eaf0adcae92fb09addba4d903c9ba86a9038f9eb6f30292bcb6ff019987c38f4fecbe97279af5c956000901a50197d5bf03000501a501988ba976dea3279c85238ad517c4830f000702c601c8af02000602c60141991ec51f0d8507001a01a401ea010200000dd102000d9d2c83098603adb6d3fcc50281d3ff97c30186fb9e869d3dacb0c8d324e7b6dee50ca2bcf4f70af08c92e309bef7e9d103d08486a10394fda39b0296b5d0c77ec6f6894d000501a101e38bc103000901a101a19b8703000601a101a3a177acd727e49d238ad517efab0aece5068feb03b4bd01d5e36ffd3aa91ec51e0d9d23001a01a201d001020000000da12c87098603aeb8c38ae90282a1f586bf0187a486baa13dbef7a68f24f2c7ca890ca697ee830af3b192df09c1e79fe503d190b0f50395f7dff701f3c7ece17eed98fd4a000501a201ef8f9503000901a201a2e6d303000601a201d1f577d0e327f0a1238ad517f6c70e000801a2018301000701a201a522ff1e0da106001a01a201cb01000601a201a32c89098603aef9bad1fb0282c8effdfd0187b8bad4a33dc89ad4ed24f88fffdb0ca885aac90af583d2dd09c39efaef03d1d6c69f0396b4fea501f3eccbe37f80aab747b6db8727f590ff13bdbbdf0a9a8d8105a3ccb902e49ae9019ae99f77e2e927f6a3238ad517fa956b0007019301d0c9020007019301af22ff1e0da306001a019301c90100050193010dad2c93098601889ebfd6ad3df6cbbec32593fa8bf50cb1a8d9a70afda092d309cab5c2a103d4b5b0f102e591c7a301c8e082d561b3aadb3382c18519c6b3c50db188db06bf93f503d399d3019bddf10187f58b5bedc52894ad188c9b0d8fd307829103d3a701f4f90180a742e122ff1b0dad0bd50a970983038101e701a5694d372321150f0b07050301130dbf0101019000390101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1493,2,true⟩],1579,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 159 0xedd0200050601d70100050601c50100050601bf0100050601b70100050601b50100050601af0100050601a70100050601a501000506019d020100000e910700053901f9026f210b0d18150318060b0f05060f000518010200000df30208091b041804180b02072b021602030110050df1020300000ded2000050601eb0100050601d10100050601cd0100050601cb020100000dc102010900430101000100
      (by decide) ⟨789, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1493,1,true⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_01Block50 (.nil))
      28 2285 0x905140c0e0c091d1816020d0b0d00050cac0101010d0c3e090b190f0a0c010c0d000a0ab9010bdb2ac1098620d6b4cdd6f113cdb99580f708f4d49597d906c4bddcaafd02fc9c8787f301e490ead1c577bfd6aadb36a8ca93b520cbc68bd30aeec283f109d0c9d4a508b3dbe787039aedf1b702e6c9a2ad01f6c1f7a10199d6a1815295fd8b25acf38516b4c5830bdec8dd06c2bfbb0399e5a50188ccb7779bad69d691239cdb238ad515919d09cdd3068feb0399f10190000501bb013ac71ec5230bdb07001a01bb01db01000505e101c702000be72acd098620f7f2a0ae9513e1c4c6cef308fde4fd989d06cb96ecefd102ffa1d4b2df01e5facc9eb978ba8fc6e736e09eabe920ecf8cdbf0af9d2ef9509dab8d49908bcaa89c3039e92f1b302e9b8d8c101f8bec48570f9c1eb48a4f88d25d395f913dbc3d50aa9eccb05b0b9ff72000501bb0189d8b36ac2b523c0e7238ad515a6f109d7bf068feb039d9518000601bb01831ec5220be706001a01bb01c601000505dc01b302000bf32ad909862199aff385b913f5cff89cef0986f5e598e106d1effdb4a50382a7a1ddcb01e7e4adebad79b4c8e2f33797f2c49d218eab8fab0b84e3dab909e4a7d48d08c4f8abff03a1b7f1af02eca88ed501fabb90e971ecaac748eeb69125f9b8ed13efc8f90ab4aca705b5f5eb72000501b8018ae4af6baed923e4f3238ad515bcc509e1ab068feb03a0b918000601b801bf1ec5220bf306001a01b801b20100050ef3010bfb2ae1098621afd8ffbfd114838299a697098d80ffeeb906d6abb38cdd0384aafffa9301e98099c9a57a8699cafb37bcffff9521a4cce5f30b8c99ccd109eaf1d48508cad798a703a3d0c6d702ee9d888d01fbe3c48172b8f0af499fb4e92692fae513fcf7910abbac8f05b9c8b36f000501b3018bc1d76bf6f123fcfb238ad515cafd09e7f3068feb03a2d118000501b3013be71ec5220bfb07001a01b301a501000607e501872aed098614978dcaf493099691e7eefd06dd84c3d1b10387b0cda4ff01eae9fb96997b80d2e78737f4d497c921c5ffa7df0b97aab7f509f4e0d3f908d3a5bae303a6f5c6d302f18cbea101fde090e550000501b60149e8f2ed26b99dd91490fcb50ac5ebeb05bf849f14000501b6018ccdd36ce39524a187238ad515e0d109f1df068feb03a5f518000601b601a31ec5210c8706001a01b60191010100000f8902000c8d2af3098614a193a3db91099ada9bef9f06e0b18bf3db0388f3b3fab501ebdeebfcd37bbdefb58d3890bea3e321d6d8c8d50b9cf2edc709f9d893f308d7cccc8103a8c886d102f2c499ab01fedeb7975a000601b6018dd1ef26ccaf93149aff870acb8bd905c1e29513000601b60193d16d99a724b38d238ad515ebbb09f6d5068feb03a7c717000601b601c11ec5210c8d06001a01b60188010200000f8302000c912af7098614a7ecb49fe5099ddfe99a8b06e2cee6dff70389f5a388d901ecace1ebcf7be6d7e99138a385819f21e1e9b3f90ba0cde6d309fcfd93ef08dabc829503a9d4b1a502f3bed68701ffb2d0e35a000601e301a6919b26d9908f14a1d6930acecbcd05c3cbb913000501e3018dc2a56dbdb324bf91238ad515f2d709f9f9068feb03a8d318000601e301d51ec5210c9106001901e3010f82010200001b040302273405180a020902010c020b100000000e0c020116032a1802010201181404130303122d000b01e301972afd098614b1f28d86e309a2a89d9aad06e5fbaf82a1038bb889de8f01eda1d2d2897ca3f4b79738beef8db921f2c2d4ef0ba6969ca50a81f4d3e908dee393b303aba6f1a302f4f6b1910280b0f79550000601e301caf09d26eca1c914abd8e50ad3ebbb05c6a9af13000601e30188a36df3c524d197238ad515fdc109feef068feb03aaa517000501e3013cf31ec5210c9707001a01e301f901000504c901040604030101181008090e015a1d0118181702140000000518230d140202200e020a0d01010e26000a0790010c9f2b85098614bfa4ae908b09a8b3b7f08506eab6e4dad9038dbbe7fad701eebdbeb0817cf5c59f9f38e3fcc8b12288e4abb70badcc8ebd0a88bed3e108e4c1ffdb03adbfc6cb02f6ebaac90281d9aaad51000501b3014afbeef52785e3c114b986fd0adaeba305c9fbf714000501b3018ee5cb6ebbdd24e99f238ad5168bf90a85b7068feb03acbd18000601b3019b1ec5210c9f06001a01b301ed01000601b301a32b89098614c5fdbed4df09abb9859af106ecd4bfc6f5038ebdd788fb01ef8bb49efd7d9eadd3a338f6c3a5ed2293f596db0bb1a787c90a8be3d3dd08e7b1b5ef03aecbf19f02f7e5e7a50282adc3f950000601b30194aea12792c4bd14bfde890adeab9705cbe59b13000601b301949f6edfe924f5a3238ad51693950a88db068feb03adc917000601b301af1ec5210ca306001a01b301e701010000000cab2b91098614d3afdfde8709b1c49ff0c906f18ff59fad0390c1b5a5c301f0a79ffcf57deffebbab399bd0e0e522aa96eda30bb8dcf9e10a92add3d508ed90a29703b0e4c6c702f9dae0dd0283d5f79157000601ba01c5acf927ac86b514cd8ca10ae5aaff05cfb7e313000501ba018ff1c76fa881258dab238ad516a1cd0a8fa3068feb03afe118000601ba01d71ec5210cab06001a01ba01db01010000010700810ed702000caf2b95098614da88f0a2db09b4c9ed9bb506f3add08bc90391c3a4b3e701f0f595ebf17e98e6efaf39ae97bea122b5a7d8c70bbcb7f2ed0a95d2d3d108efffd8ab03b1f0f19b02fad59db90284aa90dd5e000501b6014bddeca527b8e7b114d3e3ad0ae8eaf305d1a18714000501b60190a09b6fcc8d2599af238ad516a8e90a92c7068feb03b0ed18000501b6013deb1ec5210caf07001a01b601d6010200000ec302000cbd2ba3098614f1c0ea938109bf9dbbf1af06fb95ce86ab039589e9a5e501f385f2b0a37fa7d4a5bd39ef8f85b322dca2d0850bc9b69ad70aa19493c308fa85d5f103b5dc86c102fe81f1fb0286d0eaa7019987c38f4cb3c9ff27e5bae314eb94970af58ac905d7d1c502e49ae90191c3c170cab725c3bd238ad516c28b0a9e85068feb03b4d701d5e36ffd3eb11ec5210cbd0bd50a970983038101e701a5694d372321150f0b07050301130ec2010201b900350101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1493,1,true⟩],1579,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 195 0xedf0200051d01d902191f07112f050f1a130701010c050ed71200053501c50100050601bf0100050601b70100050601b50100050601af0100051d01a9021b011503111b1a010c0d171a0c050ea7020300000ea518000506019d020100000e910700053b01f9020f04060118300d0401010203040c080f0801091014050200000df3021603140b053902191b0a040403010e050df1020300000def3600050601ed0100050601d10100050601cd0100050601cb020100000dc102010900430101000100
      (by decide) ⟨789, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1493,1,false⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_01Block52 (.cons rankEight1155Head1303component_01Block51 (.nil)))
      23 117 0xfdd02132b053102020119210202040202031200063c010fc90200050601b50100050601a701000506019301000506018b020100000f83020100000efb0214021209380b020101191703090b0201101f00051601ef0217150437090105013307030903010e050200000ee9020119002d0101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,false⟩],1495,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_01Block49 (.cons rankEight1155Head1303component_01Block44 (.cons rankEight1155Head1303component_01Block39 (.cons rankEight1155Head1303component_01Block37 (.cons rankEight1155Head1303component_01Block36 (.cons rankEight1155Head1303component_01Block38 (.nil)))))))
      22 165 0xef7021104040910300f0202020233080104040404121600077d01030104022e19025f070b04030d1d050109101200127d01cd020e0f02190c042013022c070d04030201010112050ecb02031a002066010ef502050301010117171803690c02011e120d04040202141800051a01e3020e07020e0b1a0b06070908040335070b010112050200000edb1b00050601d50100050601cb020100000ec102010900290101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1303component_01Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1489,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 2656 0xcbd2b9f098614eaabff9b8d09bbfcdcdde306f8e3ffdeaf0393fef49fa101f2b2c5dfc77efbfffb9939dba2f29722d0aec4c10bc5ba96eb0a9dd1e9e708fa85d5f103b4c5f8cd02fe81f1fb0285f6e1fb52000601b701b3c9ff27d7e88714eb94970af58ac905d5d88113000502ea019191cd70cab725c3bd22fed116c28b0a9e85068feb03b4d718000601b701b11ec5210cbd06001a01b701c90100080cf601000cc12ba3098614f182e9e7d109bf81a4badf06fb80f8cd9b039580b6e8f501f380a0f2937fa4daafcd39ede3a1a322dbbbc7950bc993ed870aa0f5d9b308fcf58c8503b5d1f39102fefcaed70286caded752000601b301cc89ab27e4c4d314f1eba30af8cabd05d7c0d502fdfd850191c09176b5c725cfc122fed116c9a70aa1a9068feb03b5e330000601b301c51ec5210cc106001a01b301c301000601b301c72ba9098614fb8589dab709c3c890869906feacadf3bd0396c2dad7b301f3f4e9ce857fe1e1fe9b3a89c3e7f522ec8f8b930bcedaaeb10aa5ebc0e509819c9da303b7a3eaf70380b489e10287c8d9e150000601b301f0e8ad27f7cfc514fbedf50afdeaab05da9dd313000601b30185f776b5c725e1c722fed116d4910aa69f11000501b301b501000601b301e31ec5210cc706001a01b301bb01000601b301c92bab098614feb0bf80d909c58ab3f4d706ffbaeaaaf3039783bbfc9d01f49bd797ab7ff68f98b53a92e3ffbb22f1d5ccbd0bd0c799bf0aa7bdb8cb0982d3f8ad03b7e9e8990380f1a88f0287f2d88f50000501b4014cfd888327fdfdeb14ff99bb0affcaa505db91fd14000601b4019d9976b5c725e7c922fed116d7df0aa7f1068feb03b7fb17000501b4013eed1ec5210cc907001a01b401b9010006049f01cd2baf0986158587a9cd9d09c88efbd1d30781d7e399df039884fec5f101f4e9b2a9f701809ee9cce93aa5a4aec722fce2cf910bd4a0efdb0aaae1a8970985c3aec103b8f5e2dd0381ebe4eb0288c6d4eb51000601b70195c7af288adab71585f0c70b838a9905dcfad113000507a50192cbdd76b5c725f3cd22fed116defb0aab95068feb03b98701d5e36ffd3f811ec5210ccd24001a01b701b3010100000ead02000cd32bb50986158f89c9c08309ccd5e79d8d07858398c0810399c7a2b4af01f5ddfb85e90180dbf19bb73ac184f599238db6938f0bd9e7b1850aafd78fc90989eabfdf03bac7dac30383a3bff50289c4cff55b000601b401baa6b1289de5a9158ff3990b88aa8705dfd7cf0382a2df019391c376b5c72685d322fed116e9e527000701b401bad902000601b4019f1ec5210cd306001a01b401ac01000508c7010cd52bb709861592b4fee6a509ce988b8bcb078691d4f7b7039a8883d99901f684e8cf8f0180f09eb5d13acaa58cdf2392fcd4b90bdbd49c930ab1a987af098ba29ae903bb8dd7e50383e0dea30289eecea352000601ae01c6c68728a493cf15939edf0b8a8a8105e0cbf90382dfe90193a8e576b5c7268bd522fed116edb327000701ae01bb9f02000601ae01a91ec5210cd506001a01ae01a901000601ae01db2bbd098609d2def6d7850789bd8a9dd9039bcaa7c7d701f6f9b1ab810181ada6849f3ae685d3b123a3d098b70be19addbd0ab69eeee1098fc9ac8703bcdfcfcb038598b9ad028aecc9ad4b000501ae014deba58928b79ec1159da1b10b8fa9ef05e3a8f7038497870193eecb76b5c7269ddb22fed116f89d28000701ae01bcf102000601ae01c71ec5200cdb06001a01ae01a1010005078c010ce52bc7098609daaaa9ffbb078f85b8b2e7039e8e8dffe901f8bbd599bf0182938887a13b94a6c98f23bfb0df890beabaf5830abeb8c5df0996dff3b903bfbdc1f50387cad193028cbec1934c000501de014ea8c3b728d785ff15adfb8f0b9889d105e7eec90386c8b90194e2f576b5c726bbe522fed1178aa328000701de01bfcf02000501de013ff91ec5200ce507001901de010e950101000016010613151b12040101240b0315010110000000030302480b01040201020101420301010102122d000a0ab7010cf92bdb098609e9c190d0a7079a9694dd8303a395daf08d01fbc09cf6bb0183decc8da53bf0e8b4cb23f6f1ecad0bfcfba48f0aceebf3db09a58d829d03c4f9a6c9038caf80df028fe2b0df4c000601af01a3809326e9bde907000901af0192f2db03000501af0196cbc976b5c726f7f922fed117aeaf0f000701af01c58b02000601af01dd1ec5200cf906001a01af01fd01000907e301f702000cff2be10986079dc1ca83a503a4d7fedecb01fcb4e5d2ad01849bd3dbf33c8cc8fb9d2487c5b0ab0c82c1e5b90ad3e1db8d09a9b493bb03c6cb9eaf038de6dbe90290e0abe90198d384c34fc7df9526fbbd8f56000901aa0195a48d03000601aa0191af76b5c72789ff22fed117b9990e000701aa01c6dd02000501aa0140fb1ec51f0cff07001a01aa01f6010200000df302000d832be50986079fdec2f29103a5d9c1a89f01fd82c0e4f90184c4ae90a73c9f89aaa92492d2b2ff0c869bbbd50ad785cad909aca3c9cf03c7d798f3038ee198c50291b4a8c57ca3b5ab53000501a70187bcd303000901a70196efd903000601a701bff376b5c727968322fed117c0b50e000701a701c7e902000601a7018f1ec51f0d8306001a01a701f201000506a9010d852be7098607a0ecffa9c703a69aa2cd8901fda9aeae9f0184d8dbaac13ca8a9c1ef249898f4a90c8888a6e30ad8d7c2bf09addba4d903c89d9695038f9eb6f30291dea6f37cb6c09d4a000501a1018dbcb503000901a10197d5bf03000501a10197d79576b5c7279c8522fed117c4830f000701a101c8af02000501a10141991ec51f0d8507001a01a101ef01000601a1019d2bff098603aca3b287810280fbd19de70186ccf9e4f93d97abdcb724dae784a10c9ea2ac8b0aecaee08709bef7e9d103cee4f5ad0394fda39b0295d6939b7e9bc2f543000501a101d5b9cd03000901a101a19b8703000501a10199eead77acd727e49d22fed117efab0f000701a101cef702000601a1019122f31e0d9d06001a01a101d501000601a101a12c83098603ada4f4d0d50281c9acb0b30186f5d499ad3da9ec8bc324e5f486f50ca1fc82a70aefd2cfd309c1e79fe503cff0eff10395f7dff701f3c7ece17ec1d8d943000501a101e1b99103000901a101a2e6d303000601a1019cf177d0e327f0a122fed117f6c70e000801a1018301000601a101a522f31e0da106001a01a101d101010000000da32c85098603ade5d5f5bf0281f099f9d901878a81b3c73db38ca38924ebbac89f0ca3e8edb50af1a4c7b909c39efaef03d0b6ed930396b4fea501f3eccbe37ed4e3cb479e9bdb27e7b8f313b6e4d30a96cd8d05a3ccb902e3a0d5019ab49377e2e927f6a322fed117fa95720007019f01d0c9020006019f01af22f31e0da306001a019f01cf01010000010700810dc502000dad2c8f09860283b2bde8970187efe3b6c93de1ad98e725879b8ef10cad8984fb0af9be9eb708acc59fd503d394dfbd02e4978ac701c89b96d16191f79f32f181c119bdd2810dacbd9f06bcf6f103d1f9b7019ba8bd0187f58b5bedc52894ad188c9b0d8fd306ffdd03d3a701f4a57ffb42e122f31c0dad0bd10a970983038101e701a5694d372321150f0b07050301130dc4010201a2003d0101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1489,2,true⟩],1579,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 184 0xee30200050601df0100050601cb0100050601c50100050601bd0100050601bb0100050601b50100050601ad0100050601ab0100050601a3020100000e970700053b01ff0203301813020220040c010d070201010110050200000df90228130c0d0c0c0f020301010140020202030112050df7020300000df33600050601f10100050601d70100050601d30100050601d1020100000dc702170201301809080403210b030d050101020412050dc502032000430101000100
      (by decide) ⟨789, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1489,1,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_01Block56 (.nil))
      28 2278 0xfef02000bd52ab7098620bac19e8e9313bcdaabd5a508ed8693eccb06bef3b99cb702f9d7b1a49901e2ce83fc8f76d9d1a8d135fa99a9df20afdbffb90ae59ed59309c8ad94af08afb4d5e903988f86e502e591c7a301f4efb7a3019987c38f51cfe7e1258d80cf16a1b3c90bd4c5d706bf93f5039787af0187d7e576dea3699fff238ad522fed11586b309c8dd068feb03989f0194000601b801a91ec5230bd506001a01b801ee01000507c3010bdb2abd098620cb9aa8cdbd13c6dccbc88b08f1ccffb88506c29eeec2d902fb99d592d701e3c2ccd8817796d8f79f3695f9f0b120c0afc3b70aeae596bd09cda2fbe108b3dbe7870399e0fecb02e6c9a2ad01f5edb2ad6fe0a2c347dbba8925a08bc113c7beb10a9facef05a993f76f000501e401889dcb69d691239cdb22fed115919d09cdd3068feb0399f118000501e4013ac71ec5220bdb07001a01e401e301010000090f181e1d0d13031a0c010c0c0000000303150f06030f361b020a0705010e2400070aab01010700810000000be72ac9098620ecccbdcc9113dae18badd708fadad6cef906c8f5d98f9d02fe9e9cefd301e5abde8fe57890e894bb36cdbafdd520e1d6cbb30af5f2999109d78ecac508bcaa89c3039d84ee9702e9b8d8c101f7e9a8c170d2e3ef48a4f88d25c6a1a513dbc3d50aa9eccb05aecdf376000501b80189a9976ac2b523c0e722fed115a6f109d7bf068feb039d9518000601b801831ec5220be706001a01b801cd01000601b801f32ad50986218dfed2cae513eee5cb93a30983e8ade5ed06cfccc3dbe10381a2e4cccf01e794efc7c9798af7b1d73784fc8af92182fdd3af0b80ff9be509e0fa99a908c4f8abff03a0a8dde302eca88ed501f9e59ed571c5a59b48eeb69125ecb78913efc8f90ab4aca705b487ef6e000501b9018ab4e36baed923e4f322fed115bcc509e1ab068feb03a0b918000601b901bf1ec5220bf306001a01b901b901010000000bfb2add098621a4a08b9f9d13fc93a0acab0989f1bd9fe506d486b5b9b90383a5e9dff701e8b0a5ece179dcac9abf37a9fce991219997d8d70b88b2c89d09e7c1f8c108cad798a703a2c0d2eb02ee9d888d01fb8d988d5d000601b6019fb4e92685f0a113fcf7910abbac8f05b7d99713000501b6018b91eb6bf6f123fcfb22fed115cafd09e7f3068feb03a2d118000501b6013be71ec5220bfb07001a01b601ab01000502e9019902000c872ae90986149097e091f70992ff94b6d906dadda085fd0386aab1bcf301ea99b7a4c57ad6bbb7db37e1bdf6b521babee0d30b93bfcaf109f1adc7a508d3a5bae303a5e4c2b702f18cbea101fd898ea154000501b30149e8f2ed26ac86851490fcb50ac5ebeb05bd939314000601b3019db76ce39524a18722fed115e0d109f1df068feb03a5f517000601b301a31ec5210c8706001a01b3019801000602e9018d2aef0986149a9a8084dd0997c680829306de88d5ac9f0387ecd5abb101eb8e8080b77b93c386a937fd9ebd8721cb92a4d10b99868c9b09f6a3aed708d7cccc8103a7b6ba9d02f2c499ab01fe8789ab50000601b6018dd1ef26bf90f7149aff870acb8bd905bff09113000501b6018ce39d6d99a724b38d22fed115ebbb09f6d5068feb03a7c718000601b601c11ec5210c8d06001a01b6018f010100000f8902000c912af3098614a0f0ead1a1099acac7df8f06e0a5ce9b8b0388ee97f58501ebdbdb93837bbc9dbadd388fdeec9321d69fa7a50b9cdfe2b709f9c79ea308dabc829503a8c2b4e102f3bed68701fedb86875a000601b301a6919b26cbedc314a1d6930acecbcd05c1d8e513000601b30191e16dbdb324bf9122fed115f2d709f9f9068feb03a8d317000601b301d51ec5210c9106001901b3010f8802000507df010c972af9098614aaf38ac487099f91b3aac906e3d183c1ad038ab0bbe3c301ecd0a3eef57bf9a589ab38abbfb2e521e6f2eba30ba2a6a3e109febd85d508dee393b303aa94acc702f4f6b19101ffd9819151000601df01caf09d26def8b514abd8e50ad3ebbb05c4b5e313000501df018dd7c76df3c524d19722fed115fdc109feef068feb03aaa518000501df013cf31ec5210c9707001a01df01ff010100003415022e030101181d06020902010e00000007120c0c181818210a05020a07040126000d01e1019f2b81098614b8a0dfdd8f09a59ac2e4c106e88af59f85038cb3c0f6eb01edebda948d7ccad9f29338d0c090fd21fd8cf0cb0ba9d9d0990a8584e4ed08e4c1ffdb03acaca1cf02f6ebaac9028180fac950000501e1014afbeef526f8b1cd14b986fd0adaeba305c8878b14000601e101b4cf6ebbdd24e99f22fed1168bf90a85b7068feb03acbd17000601e1019b1ec5210c9f06001a01e101f301010000040d041b1403131c010118090f0d0b1400051401201c160203210403051818020a0507011011000a04a6010ca32b85098614bef7caa9d309a89f8ac1bd06eaa7ee8df1038db583c0bf01eeb9b5a6d97cf3b4a6c738e380c089228899f39f0badb3a6b50a88a8d4b908e7b1b5ef03adb89c9302f7e5e7a50281d4f7a551000601b60194aea127858e9914bfde890adeab9705c9efdf13000501b6018ee3936edfe924f5a322fed11693950a88db068feb03adc918000601b601af1ec5210ca306001a01b601ed010100000ee302000cab2b8d098614cca59fc2db09aea899fbb506eee1dfebc9038fb888d3e701efd4ebcbf17dc4e98faf3988819ea1229eb3f8c70bb4e6d2ed0a8ef0b3d108ed90a29703afd0919b02f9dae0dd0282fcf0dd5a000601b601c5acf9279ec7b114cd8ca10ae5aaff05cdc18713000601b601c09b6fa881258dab22fed116a1cd0a8fa3068feb03afe117000601b601d71ec5210cab06001a01b601e2010200000edd02000caf2b91098614d2fc8a8f9f09b1ace1d8b106f0fed8dab50390b9cb9dbb01f0a2c6debd7dedc3c3e3399ac1cdad22a9c0fb9b0bb8c0a9890a9294a39d08efffd8ab03b0dc8bdf02fad59db90283d0edb90198d384c34bddeca527aba3fd14d3e3ad0ae8eaf305cfa9db02e3a0d5018feedf6fcc8d2599af22fed116a8e90a92c7068feb03b0ed01d5e36ffd3deb1ec5210caf0bd10a970983038101e701a5694d372321150f0b07050301130edc010201b900350101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1489,1,true⟩],1579,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 186 0xee50200050601df0100050601cb0100050601c50100050601bd0100050601bb0100050601b50100050601af0100050601ab0100050601a3020100000e970700053f01ff020809040317013d040302010118070109040c0b02010216050200000df9020607080c04180625020201182803040210050df7020300000df33a00050601f10100050601d70100050601d30100050601d1020100000dc7020e07071810350219250402020101010110050dc502031e00430101000100
      (by decide) ⟨789, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1489,1,false⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_01Block58 (.cons rankEight1155Head1303component_01Block57 (.nil)))
      25 141 0xff10200050601e50100052801cf020302030201010b040801603c050301010101160224240c010b011a050200000fbb2300050601ad01000506019b01000506019101000506018b020100000f81020100000ef5020501010f0719018307060130090408010310050200000eef0206061404014103020101181809030102020501021405023e00310101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,false⟩,⟨1489,1,false⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_01Block60 (.cons rankEight1155Head1303component_01Block59 (.nil)))
      25 149 0xff10200050601e50100053101d102062a10080c0b0118180a0e0612010e050fcf0219250e2d0101010f1e0203070404070110050400000fbb2c00050601af01000506019b01000506019101000506018b020100000f81020100000ef502040204030101011702110d1258200f2a07092000051a010ef1021402011220081a0b033002070701050101011205021800310101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1487,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 2377 0xebf02000cc72ba7098614f7b7e4e8a909c1f6b9bb8706fd92cca2e30395fce8bead01f3caf1f29b7fcbe6a9c539ffc5e4ab22e690a2cd0bccdae0ef0aa488f7bb09819c9da303b6d8a7e90380b489e102879bb1bf55000601b601f0e8ad27f0e0db14fbedf50afdeaab05d9a01200060baa0191ece976a19925e1c722f8cf16d4910aa69f12000501b601b501000601b601e31ec5210cc706001a01b601be01000505f001bd02000cc92ba9098614fae2d0d0c709c3b8bbf68906fea0f09aed0396bdbed28301f3f1d8e4b57fe09083eb3a88e4b0a522ebd5e9e30bcec7a3a10aa5dacb950982d3f8ad03b79e99870380f1a88f0287c5a8d154000501cf014cfd888327f78df514ff99bb0affcaa505da94a314000508cd0192848776a19925e7c922f8cf16d7df0aa7f1068feb03b7fb01d5e36ffd3eed1ec5210cc924001a01cf01bc010200000204140712062d0101013c050401010215000811e7010eb702000ccd2bad09861581b8a8a18309c6bcc0ec8d0780bdb88b810397beeaf9af01f4bfa6c8e9018088e3b8b73a9ba1c89922f6e0f88f0bd2a0a8850aa8fdf2c90985c3aec103b8a9fbc30381ebe4eb02889996f556000601b40195c7af2883e8a91585f0c70b838a9905dbfccf0380ebc10192b2c376a19925f3cd22f8cf16defb27000701b401b98702000601b401811ec5210ccd06001a01b401b601000606fe01d32bb30986158bb8ebd9dd09cb82c89d930783e8a3f39f039980edb4b101f5b3db9fb70180c5e0c7a93ab6fdac872387b1cdd10bd7e5ef9b0aadf2edd70989eabfdf03b9fbcf9d0383a3bff5028996fcab51000601b701baa6b12896eff7158ff3990b88aa8705ded9910382a2df0192f89d76a1992685d322f8cf16e9e527000701b701bad902000601b7019f1ec5210cd306001a01b701af010100000ead02000cd52bb50986158ee3d7c1fb09ccc4cad8950784f6c7eba90399c1c3c88701f5dac291d10180da8aa1cf3ac09bf881238cf794e70bd9d2b1cd0aafc4c1b1098ba29ae903bac1c0bb0383e0dea30289c0f3bd5b000601b101c6c687289d9d9115939edf0b8a8a8105dfcda70382dfe901938fbb76a199268bd522f8cf16edb327000701b101bb9f02000601b101a91ec5210cd506001a01b101ac01000501b101a502000cdb2bbb098609d18ad2899b0788a1b3d3c7039b83c6838901f6cef6e89f01819787b0c13adbf7dbef239dc7eaa90bdf97f8e30ab4b9bcbf098fc9ac8703bc939495038598b9ad028abed8f34f000501b1014deba58928b0a4df159da1b10b8fa9ef05e2a9e9038497870193d59576a199269ddb22f8cf16f89d28000701b101bcf102000601b101c71ec5200cdb06001a01b101a401000501b1019902000ce52bc5098609d8d4deb0a5078de8e7abf9039dc6f4e5b701f890f9a3a10181fcd7f3ff3b8a90d7d123b9a3ce970be8b6c4dd0abcd1df810996dff3b903bef0caab0387cad193028c90accd4f000501b1014ea8c3b728d086e115adfb8f0b9889d105e6eed70386c8b90194c9ab76a19926bbe522f8cf178aa328000701b101bfcf02000501b1013ff91ec5200ce507001a01b10198010200000e8102000cf92bd9098609e7e8f6feb90798f7cedcdd03a2cdd2aa9301fb94fe99a50183c7f8fafb3be6c2cf9523f0db95f30bfaf3dcd10acd82a48509a58d829d03c4abb6d7038caf80df028fb3d4810198b8e59d4fa3809326e2e7b762000901a70192f2db03000601a701b1d776a19926f7f922f8cf17aeaf0e000701a701c58b02000601a701dd1ec5200cf906001901a7010e8002000506c7010cff2bdf0986079ca2bac4fb03a48fd4e59501fc89b2eff3018484f689ed3c829eb3832481abebb50c80b9a3e70ad1f79f9309a9b493bb03c5fd8ab1038de6dbe90290b1b9b77be7f7994791fc8526f4e3d152000901aa0195a48d03000501aa0196f7b176a1992789ff22f8cf17b9990f000701aa01c6dd02000501aa0140fb1ec51f0cff07001a01aa01f9010100000df502000d832be30986079ebf82b58f03a591818cc101fcd780d4a70184adc9beb93c94dbcaf7248cb6f9e10c8492a8cb0ad59ac6c709aca3c9cf03c788eced038ee198c5029185a7db7c8e86b553000501aa0180e18d03000901aa0196efd903000601aa01a5ed76a19927968322f8cf17c0b50e000701aa01c7e902000601aa018f1ec51f0d8306001a01aa01f401000502d201f302000d852be50986079fcda6ad9903a5d1d7a09701fcfde7c6c10184c1f398df3c9dfa96f12491fcc0f70c85feeafd0ad6ec9aa109addba4d903c7cede8b038f9eb6f30291af9eed7ca18e834d000501a80186dfeb03000901a80197d5bf03000501a80197bd8b76a199279c8522f8cf17c4830f000701a801c8af02000501a80141991ec51f0d8507001a01a801f201020000010700810dd902000d9d2bfd098603abd9e18c9f0280cfbaa0f90186b5e7d4a73d8ce9a6a924d4bf96ff0c9c9587d50aeac086d909bef7e9d103ce95acf30394fda39b0295a6b4c57e85e9ab51000501a401ced0d303000901a401a19b8703000501a40199d3f377acd727e49d22f8cf17efab0f000701a401cef702000601a4019122ed1e0d9d06001a01a401d8010200000dd502000da12c81098603acdb8db3cb02819d8885ad0186debb88f33d9fa6be9d24dfcaa5ab0c9fee8cb90aede3ae8d09c1e79fe503cfa18faf0395f7dff701f3c7ece17eabf8c74d000501a101dace8f03000901a101a2e6d303000601a10182af77d0e327f0a122f8cf17f6c70e000801a1018301000601a101a522ed1e0da106001a01a101d401020000000da32c83098603ad9be3c7a10281c3eef7c70186f2e4e3993da8c58a9724e58fecc10ca1daceeb0aefb581e709c39efaef03cfe780cd0396b4fea501f3eccbe37ebf80954791fc8527e0cced13b3b98d0a94ed9305a3ccb902e2e3cb019a99cd77e2e927f6a322f8cf17fa95720007019801d0c9020006019801af22ed1e0da306001a019801d101010000000dad2c8d0986028385f1b2c90187d8b5a6d73dd6de85f92580ebd0af0caaf99ae50af7cda4a908ab8dc4cb03d2c4b6e302e3d9ec9901c7f8e0cf61819dc132e8a1df19b9a19f0daa97c106bbe8af03d1a9a9019b8de30187f58b5bedc52894ad188c9b0d8fd306fec303d3a701f3fb7fe542e122ed1c0dad0bcf0a970983038101e701a5694d372321150f0b07050301130dc7010100001f010101010c04091812180301010118170f01040501160000001d0204010604260525030219150201191001c800400101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1487,2,true⟩],1583,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 163 0xee10200050601cd0100050601c90100050601c10100050601bd0100052101b9020a0b02021320140416013c040204030110050eb7020300000eb11c00050601af0100050601a7010005060199020100000e810700050601fb0100050601f70100050601f50100050601d90100050601d50100050601d30100050601c9020100000dbd02090802020101013b090b02080201010a111818011405021f00430101000100
      (by decide) ⟨791, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1303component_01Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1487,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_01Block62 (.nil))
      33 2665 0xbd12ab1098620a9e893cee913b2d88be2bf08e8bfa8a19106bbc883f69502f8958db5db01e1d9bba09d769cc9da8335deb8e38d209f88bbbb0adfd893e909c3b7acfd08acc59fd50396bd8eff02e4978ac701f3f1bc990198d384c351a5e9b324f9f5dd1695f9eb0bcec5f506bcf6f10395b5fd018791ff76b5c768fbf322fed122f8cf14ff9709c5b9068feb0397930191000601bc01951ec5230bd106001a01bc01f90100050d84010bd52ab5098620b4f6faffcd13b9ade3b2fb08ebc3ad979506bde4cbe6a902f996b9dd8701e2a78984d176c59d8ecf35f0f5fb8120aa93c9e70ae3b198cd09c6dad4b108afb4d5e90397c8f1bb02e591c7a301f4c5aabd019987c38f51c1e3bf2586d091169dc9d70bd2c58906bf93f50396c1b10187c0bb76dea3699fff238ad522f8cf1586b309c8dd068feb03989f0190000601bb01a91ec5230bd506001a01bb01f101000502f701e702000bdb2abb098620c5cd9688e313c3aea6ebd508f089b4c89b06c18fb7cec702fad8bc988901e39bbddb9f77829a9dc1368cd1deef20bae49fa90ae8f6dfe309cbcfcfbf08b3dbe78703999ac59502e6c9a2ad01f5c38ff36fcd879d47dbba892599d7df13c7beb10a9facef05a89ee972000501bc0188869569d691239cdb22f8cf15919d09cdd3068feb0399f118000501bc013ac71ec5220bdb07001a01bc01e601020300070ea6010be72ac7098620e6f9cc9b8f13d7afaddd8908f995c3aaa706c7e58f9f8302fddcc18e8d01e584a788bb77fc94bba536c489a6cb20dc85caad0af481ee8f09d5b9c5db08bcaa89c3039cbdecc902e9b8d8c101f7bedadf70bfb4f148a4f88d25bfe6fb13dbc3d50aa9eccb05add7ed6f000501bb018991c96ac2b523c0e722f8cf15a6f109d7bf068feb039d9518000601bb01831ec5220be706001a01bb01d1010100000fbd02000bf32ad309862188a682adbb13ebb0b4cebd0982a1d28cb306cebae6efbf0380e0c6849101e6ed90b5d778f68ed98936fbc0eea720fda6f5b10aff8cfcbb09dfa3bbf708c4f8abff039fe193fd02eca88ed501f9baa5cb71b1e2c548eeb69125e5f69713efc8f90ab4aca705b390f178000601b9019cfd6baed923e4f322f8cf15bcc509e1ab068feb03a0b917000601b901bf1ec5220bf306001a01b901bc01000505e3010bfb2adb0986219ec3d18f8313f8dbe3efb50988a9dbf8bb06d2f3f6cfe70382e39ed2e901e888abfebf79c7b5c2a137a0bb9e8f2193bd92890b86bf868309e5ea8adf08cad798a703a1f8d8f502ee9d888d01fae2829357000601ba019fb4e925ffaaff13fcf7910abbac8f05b6e1c913000501ba018af9f56bf6f123fcfb22f8cf15cafd09e7f3068feb03a2d118000501ba013be71ec5220bfb07001a01ba01af010103000702f0019d02000c872ae70986148cdceae0e90991b5eadac706d9c9cea0a30385e7a3c8ed01e9f195abdb7ac1afe08537d7f2e5eb21b4debd8d0b91ca94af09efd480fb08d3a5bae303a59c80a902f18cbea101fcddccff54000501b60149e8f2ed26a5ba9b1490fcb50ac5ebeb05bc9acd14000601b60185a96ce39524a18722f8cf15e0d109f1df068feb03a5f517000601b601a31ec5210c8706001a01b6019c010200000f9302000c8d2aed09861496ddae99c30995fbf28bcd06dcf4ba88c10387a9a683ef01eae5ca82a97afeaceef737f3cec9d921c5af92cf0b978fdbc509f4c8fc8908d7cccc8103a6edd48302f2c499ab01fddbb2b55a000601ba018dd1ef26b8c1e9149aff870acb8bd905bef78f13000601ba01cb836d99a724b38d22f8cf15ebbb09f6d5068feb03a7c717000601ba01c11ec5210c8d06001a01ba019201020300060786010f8d02000c912af10986149db385e9ff0998fff781d106df9181f8d50388aad2ab9b01ebb397e6dd7ba780a3c338868be1cd21d0baa0fb0b9ae8e0a909f7eca3bd08dabc829503a7f9b6bf02f3bed68701feafa0d955000601b301a6919b26c59c9d14a1d6930acecbcd05c0dfbb13000501b3018cf9bf6dbdb324bf9122f8cf15f2d709f9f9068feb03a8d318000601b301d51ec5210c9106001a01b3018c01000509ef010c972af7098614a7b3c9a2d9099dc5feb2d706e2bbede0f30389ecd4e69d01eca7ccbdab7be3fdb2b538a1e7c5bb21e18af6bd0ba0aea7bf09fce19ecb08dee393b303a9cb8a9902f4f6b19101ffad868f51000601b301caf09d26d8a3eb14abd8e50ad3ebbb05c3bbfd13000501b3018dbf996df3c524d19722f8cf15fdc109feef068feb03aaa518000501b3013cf31ec5210c9707001901b3010f8302000601b3019f2aff098614b4def8c3d109a3ce889edf06e6f4fdc19b038befadb4f501edc2e886937cb5a49bcd38c6e1f5a321f7a193950ba7e0b1870a83a7edb308e4c1ffdb03abe2cf9102f6ebaac90280d4e2d750000501b3014afbeef526f1d8d314b986fd0adaeba305c78cd514000601b3019c916ebbdd24e99f22f8cf168bf90a85b7068feb03acbd17000601b3019b1ec5210c9f06001a01b301f701000601b301a32b83098614bbb4d0948d09a6d28d94e306e991c5b1af038cf0d9dca101ee90b5eac77cddf7d09938d99f8d972282aca1c10babb9b5eb0a86cb94e708e7b1b5ef03aceeb1cd02f7e5e7a50281a8d0fb50000601b30194aea126feb38714bfde890adeab9705c8f58113000501b3018ecacd6edfe924f5a322f8cf1693950a88db068feb03adc918000601b301af1ec5210ca306001a01b301f101010000000cab2b8b098614c8dfffb58509acda9780eb06edcad591d7038ef3b2aaf901efabd1b3af7daf9eb9b138fe99bcff2298c2be990bb2ebbfb30a8d91e3cf08ed90a29703af85f6c502f9dae0dd0282d0adc357000601b701c5acf92797e7ef14cd8ca10ae5aaff05ccc5d913000601b701a7c56fa881258dab22f8cf16a1cd0a8fa3068feb03afe117000601b701d71ec5210cab06001a01b701e50101000001070081000caf2b8f098614cfb5d785c109afde9bf6ef06efe79d81eb038ff4ded2a501eff99f97e37dd7f1edfd3990d6d4f322a3cdccc50bb6c4c4970a90b58b8308efffd8ab03b091d98102fad59db90283a49be75b000501b6014bddeca527a4c2a314d3e3ad0ae8eaf305ceae8502e2e3cb018fd6816fcc8d2599af22f8cf16a8e90a92c7068feb03b0ed31000501b6013deb1ec5210caf07001a01b601df010100000ecd02000cbd2b9d098614e6e1c9df9309baacad93fd06f7cb98cab10393b9b9dbff01f288efb7997ee695e68739d1ace8c922cab4bedf0bc3bc94f50a9bf0d4f908fa85d5f103b3faf1d302fe81f1fb0285c9dde55a000601b601b3c9ff27d0fed914eb94970af58ac905d4db9f02fd82f10190f8d376a19925c3bd22f8cf16c28b0a9e85068feb03b4d730000601b601b11ec5210cbd06001a01b601cc010200000ec702000cc12ba1098614edb7a1afcf09bdb0b28a8106f9e7e0bac50394bae683ab01f2d6bd9bcd7f8ee99ad339e3ea80bd22d5bfcd8b0bc79599d90a9f93fcad08fcf58c8503b586d48f02fefcaed702869dcc890198b8e59d4ccc89ab27ddd98d14f1eba30af8cabd05d6c3cb02fdfd850191a78f76a19925cfc122f8cf16c9a70aa1a9068feb03b5e301d5e36ffd3ec51ec5210cc10bcf0a970983038101e701a5694d372321150f0b07050301130ec6010201b9003f0101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1487,1,true⟩],1583,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 174 0xee10200050601cf0100050601c90100050601c10100050601bf0100051f01b90202130511183601170103030d02040e050eb7020300000eb11a00050601af0100050601a701000506019b020100000e830700050601fb0100050601f70100050601f50100051d01db02025c020302180d1a040101040c050dd9020300000dd51800050601d30100050601c9020100000dbd0202260b18080d310101090705010101011005021b00430101000100
      (by decide) ⟨791, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block66 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1487,1,false⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_01Block64 (.cons rankEight1155Head1303component_01Block63 (.nil)))
      28 103 0xffb0200050601f30100050601e90100050601d30100050601bf0100050601b101000506019d010005060195020100000f8f021702011e0c060604210202151b1a0e050f8d020300000f852000050601f90100050601f3020100000ee702010900370101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block67 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,false⟩,⟨1487,1,false⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_01Block66 (.cons rankEight1155Head1303component_01Block65 (.nil)))
      28 124 0xffb0200050601f50100050601e90100050601d30100050601bf0100050601b10100051f019f02120b0207120f08111e01013d04080e050f9d140005210195020100000f8f0211051a071f17041f150102060b03040110050f8d020300000f852200050601f90100050601f3020100000ee702010900370101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block68 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1483,1,true⟩],1607,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2419 0x71020203064209060402011107021316070112000000210209161215130201020201181d0e061027000a10f8010cc72ba3098614f09d9b848d09bed38ca4e306fadf8981af0394f1848ca101f2f782bac77f9fef809939ebc9dd9722da92d1c10bc8dbc5eb0aa0c3e4e709819c9da303b5c1a1cd0380b489e10286c0e0fb51000601b601f0e8ad27e3838714fbedf50afdeaab05d7a58102ffb4a30191bacd75f8bd25e1c722eccb16d49127000801b601b501000601b601e31ec5210cc706001a01b601c5010005049d01c302000cc92ba5098614f3c6f3f0a309c094cbf8ed06fbecfbfae10395b1c3fdcf01f39ddbfec97fb491dad739f4e591f922dfd6a4af0bcac7b6e50aa294f0a90982d3f8ad03b686fae30380f1a88f0286eac9d554000501b3014cfd888327e9ae8914ff99bb0affcaa505d898ef02fff1ad0191d1e375f8bd25e7c922eccb16d7df28000701b301b7fb02000501b3013eed1ec5210cc907001a01b301c2010006049e01cd2ba9098614fa9aa5c8cf09c397cba18106fe88e1edc50396b2c3e0ab01f3eb8f86cd7fdcd78fd33a879bfbbd22eaddca8b0bce9f98d90aa5b787ad0985c3aec103b792ad8f0381ebe4eb0287be9b8950000601b40195c7af27f6848d1585f0c70b838a9905da80cb0380ebc10192808f75f8bd25f3cd22eccb16defb27000701b401b98702000601b401811ec5210ccd06001a01b401bd0100050dfd010cd32baf0986158497b08d9109c7dc8a9d9f0781b2bad9db0397f483b4b501f4df9bd2d3018099bf9f8d3aa2ee99e322fba8c2d50bd3e2ebc70aaaaaa9f30989eabfdf03b8e3b8d10383a3bff50288bbd59752000601b701baa6b128898593158ff3990b88aa8705dcdc950382a2df0192c5d175f8bd2685d322eccb16e9e527000701b701bad902000601b7019f1ec5210cd306001a01b701b5010100000eb302000cd52bb109861587c188f9a709c99dc9f1a90782c0add38d0398b4c3a5e301f585f596d50180ade1f9cb3aac89cec52380ec95c30bd5cedcc10aabfbb5b5098ba29ae903b9a991e70383e0dea30288e5bdf15b000601ae01c6c687288fb09515939edf0b8a8a8105ddd0830382dfe90192dce775f8bd268bd522eccb16edb327000701ae01bb9f02000601ae01a91ec5210cd506001a01ae01b2010006049301db2bb7098609cde288edc70785ea86bfa30399f682f9ed01f5fa81e2db0180eaca89853ac7dbeceb2391b78e8d0bdb92afaf0ab0eed7fb098fc9ac8703bafa9da9038598b9ad0289e2f7ff4b000501b5014deba58928a2b19b159da1b10b8fa9ef05e0abcd038497870193a2a975f8bd269ddb22eccb16f89d28000701b501bcf102000601b501c71ec5200cdb06001a01b501ab0100080492010e9f02000ce52bc1098609d5a9c791f9078bafc59e9d039cb8c2b0d301f7bbc1b6e50181cff7cdbb3af5e4f4d523ad89acb30be4ade4910ab98491c50996dff3b903bdd6db970387cad193028bb483c1019884a6d14ea8c3b728c288a515adfb8f0b9889d105e4eef369000501b00194969775f8bd26bbe522eccb178aa30f000701b001bfcf02000501b0013ff91ec5200ce507001a01b0019e010200000e8702000cf92bd5098609e4b8c3dadd0796bac2dc9103a1bdc19e9f01fabec0def901839ad2d6a73bd1f784a923e4ade8ff0bf6e4cdd50ac9af84d909a58d829d03c38fd6f3038caf80df028ed69ac57b84a3ab59000501ad01d5bad303000901ad0192f2db03000501ad0195fdf375f8bd26f7f922eccb17aeaf0f000701ad01c58b02000601ad01dd1ec5200cf906001901ad010e860200050485010cff2bdb098609e8fd82d6fb0799e49bc8a703a2ff80f2a901fbb2cdaaff0183d7bae5e13bedc9a2cf23f4f8e1c90bfca8a0c30acea2a79f09a9b493bb03c4e0e2b5038de6dbe9028fd3d4d37bbda6bd50000501ae01e7b0d503000901ae0195a48d03000601ae01c3b575f8bd2789ff22eccb17b9990e000701ae01c6dd02000501ae0140fb1ec5200cff07001a01ae01ff01000906f301fb02000d832bdf0986079c8081bb8b03a48080d58501fc8080b383018480809add3c80808c9324808087a50c808082b70ad1c4bea309aca3c9cf03c5ec94e1038ee198c50290a7a6877be3a8c94d000501aa01f3aa8103000901aa0196efd903000501aa0196f1e175f8bd27968322eccb17c0b50f000701aa01c7e902000601aa018f1ec51f0d8306001a01aa01fa01000506e401f902000d852be10986079d8df4b4bd03a4c0c0c6b301fca6d9f785018494a2f59b3c899bc0f52485c3da930c81ebf3b10ad395c9e509addba4d903c6b1edf7038f9eb6f30290d18ee17bf6a9cf46f9bcd926f9a6d755000901a70197d5bf03000501a7019788f775f8bd279c8522eccb17c4830f000701a701c8af02000501a70141991ec51f0d8507001a01a701f801020000000d9d2bf9098607aab4d7e59503aac6bf96db01fff78ca79d018687c3b3833cf7e4ba8d24c7efbcbb0c97fabee90ae6e2d3fd09bef7e9d103ccf69bff0394fda39b0294c6f7997ddab69750000501d301c0fedf03000901d301a19b8703000601d3019eff77acd727e49d22eccb17efab0e000701d301cef702000601d3019122e11f0d9d06001a01d301dd01010000030105060d050c0c180f04051818040e0201010101011600000001021b0212062b0b0426120501010e2e000a03fe010da12bfd098603abc7bef9b70280c4bfafa10186b088e7ff3d8a9ba3d124d2f6e2970c9bd2a0dd0aea84eb8109c1e79fe503ce81ceab0395f7dff701f3c7ece17e80b8a344000501a101ccf88b03000901a101a2e6d303000601a101cdab77d0e327f0a122eccb17f6c70e000801a1018301000601a101a522e11e0da106001a01a101d901010000000da32bff098603ac87feeae50280eb98f3a30186c4abc2bd3d93b6d8b324d8bab5850c9dbe91d70aebd5f6c309c39efaef03cec7a7c10396b4fea501f3eccbe37e93b9a946f9bcd927d2f4e113ace2810a91ad9f05a3ccb902e1e9b70199e4c177e2e927f6a322eccb17fa95720007019f01d0c9020006019f01af22e11e0da306001a019f01d701010000010700810dcd02000dad2c8909860282acd8c7ad0187a9d986f33dc1bfe09d24f48cd3ab0ca6d9c6b90af3ebb08d08a89e8eb703d1a3e5af02e2dfafbd01c7b3f4cb60dfea8532d6e29b19b0bfdb0da5cc8506b9cbab03d0898d019ad8af0187f58b5bedc52894ad188c9b0d8fd306fc8f03d3a701f3a77fb942e122e11c0dad0bcb0a970983038101e701a5694d372321150f0b07050301130dcc010200000dc1020d03040c0f0618270701010101020e050201b800370101000100
      (by decide) ⟨803, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block69 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1483,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_01Block68 (.nil))
      33 2711 0x108102000bd12aad0986209ed7b7a4cd13ac81a195fb08e5bae0c49506b9ab8b87a902f793caec8701e18be08dd175f3efa5cf35cbf8b4812093fbb8e70adbfebdcd09c093bdb108acc59fd50395b194bb02e4978ac701f39dbfbd0198d384c35189eabf24ed9991168ea8d70bcac68906bcf6f10394aab10186e3bb76b5c768fbf322fed122eccb14ff9709c5b9068feb0397930194000601bc01951ec5230bd106001901bc011080020005098e010bd52ab1098620a9e2b4e2c113b2d4d2eea708e8bddfeca906bbc6f0fa8d02f894cacee301e1d99395d5769cb4dacb35deaf9dc5209f82dec30adfd69fc109c3b5d4b508afb4d5e90396bcc6e702e591c7a301f3f190f1019987c38f51a5dafb24f9ef951695f5f30bcec3ed06bf93f50395b5b5018791e776dea3699fff238ad522eccb1586b309c8dd068feb03989f0190000601bb01a91ec5230bd506001a01bb01f901000504e001ef02000bdb2ab7098620bab2f0ffaf13bcd1ddb2e908ed829ee8c706bef0c9e6a302f9d68aa2ed01e2cd9fe1db76d99cea8535fa81bbeb20afcdd78d0ae599f2af09c8a8f6fb08b3dbe78703988dd2a902e6c9a2ad01f4eecaff6fa6d0d147dbba89258cf09b13c7beb10a9facef05a6b4cd72000501bb0187d7a969d691239cdb22eccb15919d09cdd3068feb0399f118000501bb013ac71ec5220bdb07001a01bb01ee01000504e101d902000be72ac3098620dbd3e9b98b13d0cbf2bbed08f68b9ce18306c5c3fbbecf02fcd989cb8101e4b5b8f9e777d2ed88f936b1a5f8b720d0e3c8a10af0a1988b09d28fbc8708bcaa89c3039bafe9ad02e9b8d8c101f6e9bf9b7098d6f548a4f88d25b2f2a713dbc3d50aa9eccb05abebe172000501ea0188e2ad6ac2b523c0e722eccb15a6f109d7bf068feb039d9518000601ea01831ec5220be706001a01ea01d8010200000c090d10180c09031204012f01010d020406120000002e1a1818050e01030127060201020d040501122e000a1191010bf32acf098620fcf4e1f2e713e4c687c4f108ff949ad9bf06cc97ad96fb02ffdc88f39501e69dd291f378ccbda7ed36e8cab58320f1f9b9b50afba8bde709dbf6819308c4f8abff039ed280b102eca88ed501f8e4b3b7718add9948eeb69125d8f4b313efc8f90ab4aca705b1a2f56f000501bc0189edb16baed923e4f322eccb15bcc509e1ab068feb03a0b918000601bc01bf1ec5220bf306001a01bc01c3010100000fb702000bfb2ad7098621938adceecf13f1eceaf5c909859a99a9e706d0cef8fcc30381de88b8cd01e7b8b8a1fb799dc891e5378db8888b21888884ed0b82d881cf09e2baaf9b08cad798a703a0e8e58902ee9d888d01fa8bd69f60000601b6019fb4e925f2a0bb13fcf7910abbac8f05b4f2ad13000501b6018aca896bf6f123fcfb22eccb15cafd09e7f3068feb03a2d118000501b6013be71ec5220bfb07001a01b601b6010200000fa302000c872ae309861485e6fffecd098ea397a2a306d7a2aad4ef0384e187e0e101e9a0d1ba877a9798b0d937c4dcc4d721a99df6810b8ddfa7ab09eca0f4a708d3a5bae303a48afc8d02f18cbea101fc86cabb5a000501b30149e8f2ed2698a2c71490fcb50ac5ebeb05baa9c114000501b3018bd58d6ce39524a18722eccb15e0d109f1df068feb03a5f518000601b301a31ec5210c8706001a01b301a20100060bad018d2ae90986148fe48ac38f0992e7d69ec106dacc83c1850386a2c7b4eb01ea94de868d7ad480c09337e0aee2fd21b9e8eecb0b93a2fa9909f19496ed08d7cccc8103a5dc87cf02f2c499ab01fd8484c950000601b3018dd1ef26aba3cd149aff870acb8bd905bd858b13000601b3019acf6d99a724b38d22eccb15ebbb09f6d5068feb03a7c717000601b301c11ec5210c8d06001a01b3019901000602ea01912aed09861496b7bc9bbb0995ead5c6d506dce7e9b3e90387a3c797c701eae2918e917afcc5f58f37f2e5ccc121c4f094a70b96fadc8d09f4b6adf108dabc829503a6e7b9fb02f3bed68701fdd7d5fd50000601b701a6919b26b7f9d114a1d6930acecbcd05beece713000501b7018cc8fb6dbdb324bf9122eccb15f2d709f9f9068feb03a8d318000601b701d51ec5210c9106001a01b7019301000a02ea01972af3098614a0b4c6dffd099aaf94c2f306e091c29fff0388e586ebd101ebd69dda977bb9ae84c9388eb7eae721d5bb8cf10b9cbeaefb09f9a9d0b708dee393b303a8b8c5bd02f4f6b19101fed5908b50000601b301caf09d26cafad714abd8e50ad3ebbb05c1c8b113000601b3018ebd6df3c524d19722eccb15fdc109feef068feb03aaa517000501b3013cf31ec5210c9707001901b3010f8902000508c3010c9f2afb098614addbaa90d509a0b593939b06e4c98e85c7038ae786b18901ecf183ea9f7c8ab8eec138b3a5bdef21ebc9d8a90ba3edf2e309ffedfebf08e4c1ffdb03aacfaa9502f6ebaac901fffcb2f351000501b7014afbeef526e4a6df14b986fd0adaeba305c597e914000501b7018deb956ebbdd24e99f22eccb168bf90a85b7068feb03acbd18000601b7019b1ec5210c9f06001a01b701fd01000801b701000ca32aff098614b4aedbe98109a3b892bbaf06e6e4f3f8ab038be88693e501edbeb6f2a37cb2fea3bd38c5dca7b321f6d0fe850ba7c5d4d70a839095c308e7b1b5ef03abdadcc102f7e5e7a50280d084a752000601ba0194aea126f0fce314bfde890adeab9705c6ffc513000601ba0199c16edfe924f5a322eccb1693950a88db068feb03adc917000601ba01af1ec5210ca306001a01ba01f701010000010700810eed02000cab2b87098614c1d5bf99d909a9be918bd706eb9cbfddf3038dea85d99d01eed99d82ab7d84898db538eac9fabb228cdfc9bd0baef598bf0a89d4c3cb08ed90a29703adf1c19902f9dae0dd0281f7a78f5e000601b601c5acf9278aa8eb14cd8ca10ae5aaff05cacefd13000501b6018ef6996fa881258dab22eccb16a1cd0a8fa3068feb03afe118000601b601d71ec5210cab06001a01b601ec01000501b601e702000caf2b8b098614c8a8f0f28509acc190b3eb06edb8a5d0d7038eeb85bbf901efa6d08aaf7daccec2b138fd80e3ff2297e6ef990bb2ccfab30a8cf6dacf08efffd8ab03aefcf3c502fad59db90282caf8c354000501b6014bddeca52796feef14d3e3ad0ae8eaf305ccb6d914000501b6018fa4c56fcc8d2599af22eccb16a8e90a92c7068feb03b0ed18000501b6013deb1ec5210caf07001a01b601e6010200000ed302000cbd2b99098614dfccdee79f09b78bce80b106f599caa2b50392aec4d5bb01f1b5c2e6bd7ebac1bbe339bdc0d5ad22bec0b39b0bbfc091890a98aeab9d08fa85d5f103b2e4e3df02fe81f1fb0284efd5b95a000601b301b3c9ff27c3abfd14eb94970af58ac905d2e1db13000601b301c6df75f8bd25c3bd22eccb16c28b0a9e85068feb03b4d717000601b301b11ec5210cbd06001a01b301d201020000000cc12b9d098614e6a090bfcb09ba8ecda8c506f7b5b095990393afc4b89701f282f5eec17ee386f0df39cff7bef122c9c7d8f70bc397f2fd0a9bd0c2a108fcf58c8503b3f0968b02fefcaed70285c3a6ed019884a6d14ccc89ab27d0828114f1eba30af8cabd05d4c9b702e1e9b70190f58b75f8bd25cfc122eccb16c9a70aa1a9068feb03b5e301d5e36ffd3ec51ec5210cc10bcb0a970983038101e701a5694d372321150f0b07050301130ecd010101b600410101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block70 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1483,2,true⟩],1583,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 221 0xee70200050601d50100050601cf0100052001c7020201050207182706035c15051a181501010212050200000ec51b00050601bf0100050601b70100050601b50100050601ad0100051f01a1027602181810081206180c050d12010e050e9f020300000e87020100000e812000051f01fd02044008240418070a040f0a0101010e050dfb1400054901f90100050601df0100051e01db0213020101190839030101012d0405100410050200000dd9020100000dcf02710501010b19241103010101191c10010101010114050dcd020300000dc302014000430101000100
      (by decide) ⟨791, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block71 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1483,1,true⟩],1583,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 219 0xee90200050601d50100050601cf0100051e01c70213010103075603131a0c0701050f00080186010ec50200050601bf0100050601b70100050601b50100050601ad0100052101a102710718160210080d04071c0a0a04140110050e9f020300000e89020100000e812200052301fd020502040101021b13040117493018200e010212050dfb1800054501fb0100050601df0100051e01db021907103e0c030201380102050601010110050200000dd9020100000dcf020407131d180b02040402010b2408050d10050dcd020300000dc302013c00430101000100
      (by decide) ⟨791, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1303component_01Block72 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1483,1,false⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_01Block69 (.cons rankEight1155Head1303component_01Block70 (.nil)))
      30 357 0x108702390805021812041406181701180c0c01100510850203000010831d00050601fb0100050601f10100050601db0100052601c502151f0a26060b04010101181701060501010202020201010218050200000fb92100050601a501000506019b010005060195020100000f8b0700050601ff0100050601f9020100000eed020109003201010801db010405020132200e170201181602010e0f000701c401108502000bcf2aab0986209991f8c5d313a8d7c8a9e508e3f9a0f08b06b89d988df702f6d38afad901e0e586c9cf75dfcccb9135c2dcff9f208eb7e5f90ada92ccd309bec2b1ef08ab8dc4cb0394ebbba502e3d9ec9901f2f3d6e30198b8e59d50fbf2a124e6ee8f168ac2890bc8c79706bbe8af0393e4ef0186cca576a19968e9ed22f8cf22eccb14fbc909c3e7068feb0396cd01d5e36ffd3a8b1ec5230bcf0bcb0a970983038101e701a5694d372321150f0b07050301131084010201bd00070101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block73 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,false⟩,⟨1483,1,false⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_01Block72 (.cons rankEight1155Head1303component_01Block71 (.nil)))
      30 163 0x1087020e071a311807220c0905020201010e0510850203000010831b00050601fb0100050601f10100050601db0100051c01c7021726250f02071610090307030c010e050200000fb91700050601a501000506019b010005060195020100000f8d02060219160a106d5101020a050f8b020300000eff1c00050601f9020100000eef0202020201230b02185c1b010f21110501010112050eed020320003b0101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block74 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1481,1,true⟩],1611,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2236 0xec102000ccd2ba7098614f6cba49cb509c1c590bbbb06fceeb6dee70395ecb093e901f3c183a5bf7fc6d0fba139fd99958f22e4dbf3890bcc9ed1830aa3d3d1df0985c3aec103b6c6c5f50381ebe4eb028790dd9355000601b70195c7af27ef91ff1585f0c70b838a9905d982c90380ebc10191e6f575e48f25f3cd22e6c916defb27000701b701b98702000601b701811ec5210ccd06001a01b701c0010200000eb902000cd32bad09861580c6d2a6eb09c688eb9da5078097c68cf90397adceb4b701f4b4fbeca1018083aecaff3a98e6d0d122f5a3fd970bd1e1a9dd0aa8c688810989eabfdf03b897adab0383a3bff502888e81cd5b000601b801baa6b128828fe1158ff3990b88aa8705dbddd70382a2df0192acab75e48f2685d322e6c916e9e527000701b801bad902000601b8019f1ec5210cd306001a01b801b80102000001070081000cd52baf09861583efe1d4fd09c7ca89bdf30781a5a0c6ff0397ee8394d101f4dbced997018097cde5c93aa280b9e722fae6d5f10bd3ccf1fb0aaa96efb7098ba29ae903b8dcfabd0383e0dea30288b7e38b5c000601b701c6c6872888b9d715939edf0b8a8a8105dcd1b10382dfe90192c3bd75e48f268bd522e6c916edb327000701b701bb9f02000601b701a91ec5210cd506001a01b701b501000504c201af02000cdb2bb50986158deb8fdfb309cc8de49fdd0784ceaff5910399afa1b59f01f5cfc79ff90180d4abb5a73abdcdf5a9238baedfff0bd98fcad50aaf89a5d9098fc9ac8703baade1f3038598b9ad0289b587c555000501ae014deba589289bb7b9159da1b10b8fa9ef05dfacbf03849787019388f375e48f269ddb22e6c916f89d28000701ae01bcf102000601ae01c71ec5210cdb06001a01ae01ae0100050bd9010ce52bbf098609d3d3fbc2e3078a92f497af039bf1a996a101f790e5c0c70181b9c7ba993aebcf839723a6fc9bc10be2a9b3eb0ab79daae70996dff3b903bd89e3cd0387cad193028b85eefb0197ea87ab4ea8c3b728bb898715adfb8f0b9889d105e3ef8165000501dd0193fccd75e48f26bbe522e6c9178aa30f000701dd01bfcf02000501dd013ff91ec5200ce507001a01dd01a1010100000104052b051854230c07150904150e0000001f031a0510210f0101310c052300070101011402000a0389010cf92bd3098609e2e0aa88ef07959bfcdbeb03a0f5b8d8a501fa93a281e3018383ffc3fd3bc7d19ef323de9792c50bf4dd86970ac7c5b58309a58d829d03c2c1e781038caf80df028ea7bde77aef84e950000501b001cee4a103000901b00192f2db03000501b00195e48175e48f26f7f922e6c917aeaf0f000701b001c58b02000601b001dd1ec5200cf906001a01b00189010100000e8302000cff2bd9098609e7a484ead90798c58c89fd03a2b6d6f8f301fb879ac8c50183c0dd93db3be39edab523eedf9cd30bfa9fdef10accb7eba509a9b493bb03c492ceb7038de6dbe9028fa4e2a17ba7fe8f59000501d301e0d79703000901d30195a48d03000601d301a9b775e48f2789ff22e6c917b9990e000701d301c6dd02000501d30140fb1ec5200cff07001901d3010e82010200002418042a170318061103090305060e000000030102011148031d09030b01120105011029000b01d901832bdd0986079ae0c0fe8903a3b7c0b9a701fbd4c0a2b10183e99bc8ef3bf5d2ace123f9e4ce870bfdf6efad0acfd9ba9109aca3c9cf03c59de8db038ee198c5028ff8a59d7bcdf9d349000501d901eccebb03000901d90196efd903000601d901d7db75e48f27968322e6c917c0b50e000701d901c7e902000601d9018f1ec51f0d8306001a01d901fd0101000009010902010101183c0b012b05120401150006160119050e0a18110713030218200a01020201011213000a07c4010d852bdf0986079bee9bb88f03a3f7f599c101fbfb938fa70183fdbae3b93bfeec95f723ffa7a6e10bffe2b7cb0ad1aaa1c709addba4d903c5e3b5ed038f9eb6f30290a286db7be0f7b546ed9d8326f2ca8d52000901aa0197d5bf03000501aa0196eeed75e48f279c8522e6c917c4830f000701aa01c8af02000501aa0141991ec51f0d8507001a01aa01fb010100000de102000d9d2bf7098607a992d8f0d703a9fcee9bf901ffcaf5aaaf0185f0b1a2b13ceda283ff24c1c7cf990c95ed9ab30ae4f3facf09bef7e9d103cca6d3c50394fda39b02949798c37dc4dccd53000501a401ba95e503000901a401a19b8703000601a40184c577acd727e49d22e6c917efab0e000701a401cef702000601a4019122db1f0d9d06001a01a401e001000501a401dd02000da12bfb098603aafdd7dcad0280989b849b018698efd7c53cffd5d6ab24cccd80cd0c99c4aaef0ae895c9bb09c1e79fe503cdb1ede90395f7dff701f3c7ece17dead89147000501a401c68d8903000901a401a2e6d303000601a401b2e977d0e327f0a122e6c917f6c70e000801a4018301000601a401a522db1e0da106001a01a401dc010200000ddb02000da32bfd098603abbe8cbcc70280beedf1910186ad8ef28f3d88efbfc124d28fd9a70c9baff38d0ae9e6b0f109c39efaef03cdf7bafb0396b4fea501f3eccbe37dfdd5f346ed9d8327cc88db13a9b6bb0a8fcda505a3ccb902e1acad0199c9fb77e2e927f6a322e6c917fa95750007019801d0c9020006019801af22db1e0da306001a019801da01020000000dad2c8709860282808c91df018792aaf7813db6f0cdaf24eddd94e90ca4c9dca30af1fab5ff2c0006018c01d0d3bcd5040006018c01c791bec9040009018c01ac8ef90da3a6a7070005018c01cfb8ff019abdd50187f58b5bedc52894ad188c9b140007018c01d3a7020005018c0142e122db1c0dad07001a018c01cf010005018c010db92c9309863dee8bc4b3258eeda9850cafcf8dd70afbdfa2c308a6e6b3ad03d3f58bc102e2a2918f01b0b7b2fb60cf90a732ce82b919c2f2d50de6dde106b8bce903d2d9c3019bc8c10188ef9f5bedc528b8b918a1ef0d8fd306faf503d6cb01f2fd7fa3439d22db1a0db90bc90a970983038101e701a5694d372321150f0b07050301130dc30101018900330101000100
      (by decide) ⟨805, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block75 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1481,1,true⟩],1531,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_01Block74 (.nil))
      29 2288 0x10700810fbb02000bfb2ad50986218daea2deb513eeb5aeb8d30983d2b882bd06cfbcba92f103819bbdabbf01e790beb3d97988d1b9c73783f6bd892182adbe9f0b80e4bfb509e0e2c1b908cad798a703a0a0eb9302ee9d888d01f9e0c0a55f000601b6019fb4e925ebdb9913fcf7910abbac8f05b3fadf13000501b6018ab2936bf6f123fcfb22e6c915cafd09e7f3068feb03a2d118000501b6013be71ec5220bfb07001a01b601ba010005038001a702000c872ae109861482ac8acdbf098cd9edc69106d68ed8ef9503849df9ecdb01e8f8afc19d7a828cd98337bb91b48d21a3bdd2bb0b8be9f0e909eac7adfd08d3a5bae303a3c2b9ff02f18cbea101fbdb899954000501ca0149e8f2ed2691d6dd1490fcb50ac5ebeb05b9b0fb14000501ca018bbcff6ce39524a18722e6c915e0d109f1df068feb03a5f518000601ca01a31ec5210c8706001a01ca01a601020000022935051812030d070202041100080f9a010f9d02000c8d2ae70986148ca7b8d7f509919dc8a7fb06d9b7e89da70385df988da901e9eca887ff7abeeaa8e137d6deefcf21b485dcc90b91acc9c309efb9e49f08d7cccc8103a593a1b502f2c499ab01fcd8add355000601b6018dd1ef26a4d4bf149aff870acb8bd905bc8c8913000601b60182b56d99a724b38d22e6c915ebbb09f6d5068feb03a7c717000601b601c11ec5210c8d06001a01b6019c010200000f9702000c912aeb09861492f9d7b4990994a084e99706dbd39d91b30386e081cddd01eab9cde1eb7ae7a8ddf537e992c1fb21bf8b8dfd0b9583d9ff09f2dbb38b08dabc829503a69ebbd902f3bed68701fdabf0cf5a000601e101a6919b26b1a8ab14a1d6930acecbcd05bdf3bd13000601e101b0d96dbdb324bf9122e6c915f2d709f9f9068feb03a8d317000601e101d51ec5210c9106001a01e101960102000011042c09270402010125080408070414000514010f0208010445161703090d01011003061011000b0c8201972af10986149cf585becf0998e3dfcb8106defcacbfc50388a19feeab01ebadc6a8cd7ba486add33884dffdbd21cfd3988b0b9ac6b2d909f7cde9ad08dee393b303a7efa38f02f4f6b19101fea9958950000601b301caf09d26c4a68d14abd8e50ad3ebbb05c0cecb13000501b3018cf68f6df3c524d19722e6c915fdc109feef068feb03aaa518000501b3013cf31ec5210c9707001a01b3018d01000601b3019f2af9098614aa99c2f797099ee8d8cdb906e3b396a7dd038aa2f2ef9301ecc891dca57bf58397fb38a9c7a29521e5ddfaf30ba1f4d3d109fe91878508e4c1ffdb03aa85d7d702f6ebaac901ffd09b8150000501b3014afbeef526ddcde514b986fd0adaeba305c49db314000501b3018dd2d76ebbdd24e99f22e6c9168bf90a85b7068feb03acbd18000601b3019b1ec5210c9f06001901b3010f8102000601b301a32afd098614b0ebe1d3bb09a1eb958ed506e5cecb9be9038ba3dcafc701ed95b7b6917c9dc1cd8f38bbfaf4c121f0e3aca70ba5cbe48d0a81b2d5f108e7b1b5ef03ab90f1fb02f7e5e7a50280a3ddfd50000601b30194aea126eaa1d114bfde890adeab9705c684e713000601b30180fb6edfe924f5a322e6c91693950a88db068feb03adc917000601b301af1ec5210ca306001a01b301fb01000601b301ab2b85098614be909f8c8309a7f08e918d06ea85b58481038da5afb0af01eeb082e9e97ceebeb7b738e0e299992286ee8f8f0bacfa85850a87f5f3c908ed90a29703ada7a6c302f9dae0dd0281cae3f550000601b301c5acf92783c9a914cd8ca10ae5aaff05c9d3cf13000501b3018eddc36fa881258dab22e6c916a1cd0a8fa3068feb03afe118000601b301d71ec5210cab06001a01b301ef01000507e9010caf2b89098614c4e2bde8a709aaf2cad2a906eca0e9f88d038ea698f0e301eefda8c3d57d96fceccb38f395ebc52291f3c0c30bb0d195c10a8b97c2b508efffd8ab03aeb2c0e702fad59db902829ea6f151000501e7014bddeca527909d9514d3e3ad0ae8eaf305cbbb8314000501e7018f8be76fcc8d2599af22e6c916a8e90a92c7068feb03b0ed18000501e7013deb1ec5210caf07001a01e701e901010000230b2414150403010118130505080402010103011400000014022e030c070e0b0202331105010e2c000501010601b9010000000cbd2b97098614dc82a9aba509b5bb9eb6cb06f480e38eb70391e98a929901f18becbe8f7ea4d7a6d139b3cacbdf22b8c6adb90bbdc28f930a96cd96af08fa85d5f103b299dce502fe81f1fb0284c2d1a354000601ba01b3c9ff27bcc2cf14eb94970af58ac905d1e4f913000601ba01ade575e48f25c3bd22e6c916c28b0a9e85068feb03b4d717000601ba01b11ec5210cbd06001a01ba01d501010000010700810ed102000cc12b9b098614e2d4c887c909b8bddaf7e706f69c9882c30392e9f3d2cd01f1d99297fb7ecd95dbe539c5fe9e8b22c3cbdeed0bc1999fcf0a99eee59b08fcf58c8503b3a4f78902fefcaed7028596949f5e000601b601cc89ab27c996bb14f1eba30af8cabd05d3ccad02e1acad0190dc8975e48f25cfc122e6c916c9a70aa1a9068feb03b5e301d5e36ffd3ec51ec5210cc13c001a01b601d0010200000ec902000cc72ba1098614eccff691ff09bd81b5d9d106f9c5a7b0d50394ab91f39b01f2cd8adedd7f89f3abc339e1cbd9cd22d493e8fb0bc6dbf8a90a9ee19bbd09819c9da303b4f5debf0380b489e1028693b8d95a000601df01f0e8ad27dc949d14fbedf50afdeaab05d6a7bb02ffb4a30191a1bf75e48f25e1c722e6c916d49127000801df01b501000601df01e31ec5210cc706001a01df01c801020000010401030102015709520b035e021209150112000000100305090f0a7607050201020c28000a01ba010cc92ba3098614eff985c09109bec2d3fa9f06fad381eadb0394ebc6d3b501f2f3ddcbd37f9e92c68d39eae5c2e322d9d6c1d50bc8c7c0c70aa0b282f30982d3f8ad03b5bbabd10380f1a88f0286bd9a970197ea87ab4cfd888327e2be9314ff99bb0affcaa505d79b9502fff1ad0191b8d175e48f25e7c922e6c916d7df0d8fd306faf503b7fb01f2fd7fa33eed1ec5210cc90bc90a970983038101e701a5694d372321150f0b07050301130ec5010101b000310101000100
      (by decide) ⟨765, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block76 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1481,2,true⟩],1583,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 228 0xeeb0200053901d7020402190804050711060c0802020118180d0c121500053701d30201061d0d3018160101060b0601010e050ed1020300000ec91a00051e01c702011907171d08010101012e020e0801031200063601c10100050601b90100050601b70100050601af0100050601a3020100000e8b02141c08102d031c13010202100201010110050200000e831f00053401ff022418181807111701080f0109020202020701121500051401fd02190b0f181302010121120a0d0c050200000de31500050601dd0100050601db0100050601d1020100000dc502010900430101000100
      (by decide) ⟨791, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block77 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1481,2,false⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_01Block76 (.nil))
      30 156 0x109302000506018b0201000010870215080501011101301b0101011817070605060101140510852000053d01ff0100050601f30100050601df0100050601c90100050601bb0100050601a90100051f019f026c0203060148420402070a0501020e050f9d020300000f99020100000f8f02220113021c270204110a180214030e050200000f833600050601fd020100000ef1020109003b0101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block78 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1481,1,true⟩],1583,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 239 0xeeb0200053901d7021c1017091815031807110205020903020101121500053b01d3020301060129070e790207182808010e050ed1020300000ecb1a00052201c702120718061002180d0402021b0e070b010d010101141700053401c30100050601bb0100050601b70100050601b10100050601a3020100000e8b02261210032a0407181809040704010e050200000e851d00053e01ff0204330418090401020201012e0101090a0101021500071c01fd020e0a181812110204050101180411010101090e0214050200000de31d00050601df0100050601dd0100050601d1020100000dc502010900430101000100
      (by decide) ⟨791, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block79 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,false⟩,⟨1481,1,false⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_01Block78 (.nil))
      30 171 0x109302000506018b020100001087023018060d010101010112230803090e0510851a00052f01ff0100050601f50100050601df0100050601c90100051d01bd020d081b0a18230215130912070c050fbb1200052101a901000521019f021b02010101062a2a062f01030a04070110050f9d020300000f99020100000f8f021001010f19181d010101071118090c0410050200000f833a00050601fd020100000ef1020109003b0101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1303component_01Block80 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,false⟩],1483,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_01Block73 (.cons rankEight1155Head1303component_01Block67 (.cons rankEight1155Head1303component_01Block61 (.cons rankEight1155Head1303component_01Block55 (.cons rankEight1155Head1303component_01Block54 (.cons rankEight1155Head1303component_01Block53 (.nil)))))))
      29 120 0xfdf021f310a1f02020308081904020102071010050200000fc91a00050601b50100050601a701000506019501000506018b020100000f85020100000efb027007051418180c010402020318170109070401010102162500051201ef020e3b0308282e0b0e01010a050200000ee902011500390101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block81 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1471,1,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2521 0x2060301010117490c4e010301010f212211150114000000100305183e1c06110601030c09010e27000b04c901c92b99098614ddf3ddcfb709b6a8fc819906f4d19f9abd03928dd480b301f1a1e5cd857eb096df9b39b8e7b6f522bbd7d4930bbec7f1b10a97c3dfe50982d3f8ad03b2c19ff70380f1a88f0284daace150000501ba014cfd888327c08ec514ff99bb0affcaa505d2a6d314000601ba01baf774fea925e7c922c8bf16d7df0e000701ba01b7fb02000501ba013eed1ec5210cc907001a01ba01d501010000010700810ed102000ccd2b9d098614e4c09dbfb309b9a8eabfdd06f6eadf959103938dce959f01f1eec8bff97ed8b295a739cb8b95a922c6d3bfff0bc29bead50a9ae2c5d90985c3aec103b3cbc1f30381ebe4eb0285ada7c55e000601b60195c7af27ccd7b91585f0c70b838a9905d48c1200060bb00190e8f374fea925f3cd22c8bf16defb0f000701b601b98702000601b601811ec5210ccd06001a01b601d001000505f301c902000cd32ba3098614eeb2fda7ad09bde8d09dc306fa90ff8d8f0394cdc5b4c101f2e1dceca77f94dba6b939e6c0e2f722d78da1e10bc7d9e0cb0a9fd0dec70989eabfdf03b59af4ed0383a3bff50286a9dfdb54000601d901baa6b127dfc4e7158ff3990b88aa8705d6e5a113000601d901aded74fea92685d322c8bf16e9e50e000701d901bad902000601d9019f1ec5210cd306001a01d901c80102000024090c1a180111020202330d04060e000000010903151d4419090d060a22000a11a7010cd52ba5098614f1d99d9fab09bfa8c7bce506fb9ddf8ab903958dc2bef701f3888ea5e17fa8e981bf39efd2d29122dccb97d70bc9c3dd9d0aa1a091c1098ba29ae903b5e085eb0383e0dea30286d39d8d51000601b301c6c68727e5e9a115939edf0b8a8a8105d7d89713000501b30191c4eb74fea9268bd522c8bf16edb30f000701b301bb9f02000601b301a91ec5210cd506001a01b301c50100050dbd010cdb2bab098614fbcbfd87a509c3e8ad9acb06fec3ff82b70396cdb9de9901f3fba2d28f7fe59292d13a8b889fdf22ed84f9b90bcf81d3930aa68eaaaf098fc9ac8703b7afb8e5038598b9ad0287cfd5a351000501b1014deba58927f8d6cf159da1b10b8fa9ef05dab0f914000601b10189e574fea9269ddb22c8bf16f89d0e000701b101bcf102000601b101c71ec5210cdb06001a01b101bd010005048e01b102000ce52bb5098609cba881b6f5078483def58903998dab92a701f5bb99f1b10180c9d6d9ef3ab8e1cbe12388bac7870bd893c2ad0aae9ba9910996dff3b903ba898ddb0387cad19302899f889d0196e6eaed4ea8c3b728988cf115adfb8f0b9889d105deefc768000501b00192fcdb74fea926bbe522c8bf178aa30f000701b001bfcf02000501b0013ff91ec5200ce507001a01b001b0010005048d019902000cf92bc9098609daa7a9efc9078f839edaad039e8d8dfac301f8bb88aff5018292dfe8ab3b9494a3e523bfa5e2a30beab7a0e10abeb5a6d509a58d829d03bfbcb7c7038caf80df028cbdee917a84ec9f53000501ad01adb4a703000901ad0192f2db03000501ad0194e2c774fea926f7f922c8bf17aeaf0f000701ad01c58b02000601ad01dd22bd200cf906001a01ad0198010005088b010cff2bcf098609dee78fcdaf0792a9bed2ab039fcd8599e501f9ae9cdca30182cf88f9bd3bafc9f1b323cfdfc4850beff596d70ac3a3bfc309a9b493bb03c18beac1038de6dbe9028dbaa6a77abdb4a950000501b001bf97e103000901b00195a48d03000601b001a7c1759dfd2789ff22c8bf17b9990e000701b001c6dd02000501b00140fb22bd200cff07001a01b00191010100000e8d02000d832bd3098609e1e6fe8bf30794c2feccff03a0ccffaed101f9faffcf970182f7a4afc93bc1edcfe723dadbaff10bf3c98ffb0ac6c2a5b709aca3c9cf03c2968cbd038ee198c5028e8da18b7ae38f8559000501b001cb84dd03000901b00196efd903000601b001d5bd75c28927968322c8bf17c0b50e000701b001c7e902000601b0018f22bd200d8306001a01b0018c010200000e8b02000d852bd5098609e3a6f5ab950795cfdecaa903a18cfcb98701faa1b188d101838bb28acf3bcaffbf8123e099a5e70bf5b38ccd0ac891d8b109addba4d903c2db9dbb038f9eb6f3028eb6debd7af5fcb346affed526d0fb9b61000901aa0197d5bf03000501aa0195ecbb75d48f279c8522c8bf17c4830f000701aa01c8af02000501aa01419922bd200d8507001901aa010e8a02000501aa01ef02000d9d2bed098607a2e8deaaa103a78cd9b68f01fdee82ba890184fcd6cf973cb8d5f5b924a280acef0c8baae4a50adbcabbe909bef7e9d103c998e9a30394fda39b0292a8bf957cd89cdb4d000501aa0198898303000901aa01a19b8703000601aa0180a377acd727e49d22c8bf17efab0e000701aa01cef702000601aa019122bd1f0d9d06001a01aa01ee01000501aa01eb02000da12bf1098607a5829ea4f503a88cd3cafb01febae5acfd0185a4f285a33ccaf9d3ed24acfc98db0c8efeddc90adee9a1dd09c1e79fe503caa38b9f0395f7dff70292fbb9f97cfdf7b74d000501aa01a3f5ff03000901aa01a2e6d303000601aa01ae9f77d0e327f0a122c8bf17f6c70e000801aa018301000601aa01a522bd1f0da106001a01aa01ea010200000de902000da32bf3098607a68efea29f03a8ccd0d5b101fee196e6b70185b8ffe0a93cd48bc38724b2ba8ed10c90e8da9b0ae0b8d4d709c39efaef03cae89c9d0396b4fea501f3eccbe37d90e4e546affed527a9ecbd1398dcdd0a86edc305a3ccb902defafb0198c59d77e2e927f6a322c8bf17fa957b0007019e01d0c9020006019e01af22bd1f0da306001a019e01e801020000000dad2bfd098603ab8cc289bf0280a18e85d901869dc4a7c73d81e4ef8924cdefdc9f0c99fac9b50ae8c5d3b9320006019801cdc1f193040006019801c5e5b0bf040009019801969b8f0d97e9d1070005019801cca8b90199b8930187f58b5bedc52894ad188c9b140007019801d3a702000501980142e122bd1d0dad07001a019801dd010006019801b92c890986028287b6deb501879696c9eb3db8d08aa524eee39fe30ca4f6b5a10af2a28595250006019801d0e0d787040007019801b7b2fb030009019801aceb93030009019801cfc695019ac2870188ef9f5bedc528b8b918a1ef140007019801d6cb0200060198019d22bd1c0db906001a019801d10100050198010dbb2c8b09860282ade897ef0187aaa4a4f13dc1e1f9bf24f4a195d90ca6e0b1f30af3f1b88f089fcfebfb03d1a5e88502dfeff9a901b0d1d2a15ffbcfd132a2a3cf19b0cde90ddae6e706b2f49f03d08b8f019ad985018983cd5bedc528bebb18a5bd0d8fd306f4f303d79101f1ab7eb543a722bd1c0dbb0bbf0a970983038101e701a5694d372321150f0b07050301130dcf0101019500370101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block82 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1471,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_01Block81 (.nil))
      30 2381 0xbe72ab7098620b9e2c192ff13bca1c0d89908ececa9859706bee0c09db302f9cee381dd01e2c8eecdeb76d6f6f1f535f8fbedfb20aefdc1fd0ae4ff95ff09c8919f8b08bcaa89c3039885dfd902e9b8d8c101f4e9eccf6fa4bd8148a4f88d258c94ab13dbc3d50aa9eccb05a6a7bd70000501bd0187d4d96ac2b523c0e722c8bf15a6f109d7bf068feb039d9518000601bd01831ec5220be706001a01bd01ef01000801bd01000bf32ac3098620dae180c2eb13d08780a88d08f5ebf4c0e306c5ad808daf02fcced1c0a101e4af97a6c777cfc9949936afe7899720cff185c10aeffb81eb09d1edd0e708c4f8abff039ba4c5cd02eca88ed501f6e2dcfb58000501c00148eeb69125b1ef8713efc8f90ab4aca705abd98114000501c00188decd6baed923e4f322c8bf15bcc509e1ab068feb03a0b918000601c001bf1ec5220bf306001a01c001d9010103000708ec01cd02000bfb2acb098620f0e0808db313dda080888508fbebd1bdeb06c9e08082d702fecec5e9f901e5c8dd8caf78a08080b136d4aec5ff20e5e8dd990af7a2f4b309d8ab9ccf08cad798a7039db989c502ee9d888d01f888d2c35a000601bc019fb4e925cb80ef13fcf7910abbac8f05afa4d913000501bc0189bac56bf6f123fcfb22c8bf15cafd09e7f3068feb03a2d118000501bc013be71ec5220bfb07001a01bc01cc01000501bc01b902000c872ad709862191debfbd9f13f185bfd7f90984eb9cf9b706d0acbff2d30381ceb4a8bd01e7af85e58b7998d2a2d5378b99e19b2186dca0dd0b829ee09f09e287ceab08d3a5bae303a0d7efb902f18cbea101fa81c2ef5a000501b60149e8f2ed25f0dbcb1490fcb50ac5ebeb05b4d69d14000501b6018ac4b96ce39524a18722c8bf15e0d109f1df068feb03a5f518000601b601a31ec5220c8706001a01b601b801000501b601af02000c8d2add098613faf89fbff30989ab82d79d06d3d2dfead103838eabc7df01e8a29a91b979d4fbb3e737a6cfaee921979682bf0b87dcd69509e6f5e79908d7cccc8103a2a7a2b302f2c499ab01fafdfb8554000601b6018dd1ef2683c8f9149aff870acb8bd905b7aeff13000601b60189b36d99a724b38d22c8bf15ebbb09f6d5068feb03a7c717000601b601c11ec5210c8d06001a01b601ae010005038401a902000c912ae109861481c4dfafef098caaf195e106d5ec9fe5a503848ea5dccb01e8eefd84ad79fd96e9f337b8f38d9d21a291eeab0b8bb0cfb909ea94cd8d08dabc829503a3b1c4af02f3bed68701fbd0f5e954000601ce01a6919b269091ed14a1d6930acecbcd05b994eb13000601ce01b7af6dbdb324bf9122c8bf15f2d709f9f9068feb03a8d317000601ce01d51ec5210c9106001a01ce01a8010200001d04023b0e0e050201022e0e030405011016000708de010f9f02000c972ae70986148bb7bf97e90990ead6f3c706d992bfdda30385ce9cfbed01e9e291b0db7ab9bffb8537d4a8daeb21b2cbd08d0b90eec5af09ef82e5fb08dee393b303a580f7a902f4f6b19101fccdadff55000601b601caf09d26a2ff9b14abd8e50ad3ebbb05bbedcd13000501b6018bfca96df3c524d19722c8bf15fdc109feef068feb03aaa518000501b6013cf31ec5210c9707001a01b6019e01000502f0019302000c9f2aef09861498d0bef7e10996eab3f0cf06ddc5bfd2cb0387ce91a5c501eafbd796c37b89f6e79d37f8f097d321c8c3a7e50b9896b7f709f5c0b1e308e4c1ffdb03a795bba102f6ebaac901fdf3a3c754000501ba014afbeef526bc918314b986fd0adaeba305bfb9a514000501ba018cd8a16ebbdd24e99f22c8bf168bf90a85b7068feb03acbd18000601ba019b1ec5210c9f06001a01ba019201020000010700810f8d02000ca32af30986149f9cfee7dd0999eaa2af9306dfdeffcd9f0388ce8bbab101ebc8ba89b77bb2929da9388b93f68721d3bf93d10b9beab19b09f8df97d708e7b1b5ef03a89fdd9d02f7e5e7a501fec69eab5e000601b60194aea126c8d9f714bfde890adeab9705c19f9113000601b601869d6edfe924f5a322c8bf1693950a88db068feb03adc917000601b601af1ec5210ca306001a01b6018c010200000f8102000cab2afb098614acb5fec7d5099fe9ffac9b06e491ffc2c7038acdffe48901ece1ffef9f7c82c989c138afdbb2ef21e9b6eba90ba392a3e309ff9ce3bf08ed90a29703aab4a19502f9dae0dd01ffec93f35a000601b601c5acf926e1ebdf14cd8ca10ae5aaff05c4eae902defafb018de29574fea9258dab22c8bf16a1cd0a8fa3068feb03afe130000601b601d71ec5210cab06001901b6010f8002000501b601fb02000caf2aff098614b382beb7d109a2e9edeadf06e6abbfbd9b038bcdf9f8f501edaee2e2937caae4bfcd38c1ff91a321f4b2d7950ba6e69d870a82bbc9b308efffd8ab03abbec39102fad59db90280bf8ed754000501b6014bddeca526eeb4d314d3e3ad0ae8eaf305c6d0d502f9d7ab018e909174fea92599af22c8bf16a8e928000701b601b0ed01d5e36ffd3deb1ec5210caf0e001a01b601fa010005038201e702000cbd2b8d098614ca8e9dffc309ada9b0c5cd06ee84dfaac1038f8de5c1ef01efbbbcf4a97db7c4bcf73981fc9bd9229ae490cf0bb3cc85c50a8de7ae8908fa85d5f103afa2ba8302fe81f1fb0282e1bcb554000601cc01b3c9ff279ab3e914eb94970af58ac905ccf58f02fd82f1018fb18374fea925c3bd22c8bf16c28b27000701cc01b4d702000601cc01b11ec5210cbd06001a01cc01e60102000005100918180a0e181701080e02010e14000702f1010ee102000cc12b91098614d0daddefbf09b0a99f849106f09e9fa59503908ddfd6db01f0889fe79d7ddfdff38339949ffa8d22a5dffcbb0bb79ffee90a918693fd08fcf58c8503b0acdbff02fefcaed70283b4b79955000601b601cc89ab27a6fcdd14f1eba30af8cabd05cedafb02fdfd85018fdeff74fea925cfc122c8bf16c9a727000701b601b5e302000601b601c51ec5210cc106001a01b601e0010200000ed902000cc72b97098614dacdbdd7b909b4e984e1f706f3c4bf9d930391cdd6f5fd01f0fbb493cb7e9c89849539afd5c7db22b699de9d0bbcddf4df0a95f4aceb09819c9da303b1fc8ef90380b489e10284b0efaf0196e6eaed4cf0e8ad27b9ea8b14fbedf50afdeaab05d1b3dd02ffb4a30190a3f974fea925e1c722c8bf16d4910d8fd306f4f303b7b501f1ab7eb53ee31ec5210cc70bbf0a970983038101e701a5694d372321150f0b07050301130ed8010201b900390101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block83 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1471,2,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 171 0xee70200051d01e302020d150348180f05041005040c050ee1020300000ed91800051c01d70215160506112406020202310d0b010e1100052401d10100050601c90100051e01c7020c0a09050d220e172f01010d0202060210050200000ebf1900050601b301000506019901000506019301000506018d020100000e8b0700050601f10100050601ed0100050601e90100050601df0100050601d3020100000dd102010900430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block84 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1471,2,false⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_01Block83 (.nil))
      34 186 0x10a90271072f01111303020202010101181107090301050601160502000010a720000506019f01000506019b0100050601056e011087021311160230130202010c091b020c0a0110050200000ff11a00050601db0100051f01cf02172d010101011305070a070c0c010e050fcd1400052b01b90100050601b10100050601a90100051f01a102093e012c02010d0c0908020203190e050f9f020300000f931a000506018d020100000f81020100000efb02010f00410101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block85 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1471,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 194 0xee90200052101e3020405010118152c020202010710012d0410050ee11600053501db0100053501d702062f02180b0202020501011e080a090d021300073501d3020b3a0328200d110608050a050ed1020300000ecb1600052001c70212020518110e11110628080a06050201010112050200000ebf1b00050601b301000506019b01000506019301000506018f020100000e8d0700050601f10100050601ed0100050601eb0100050601df0100050601d3020100000dd102010900430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block86 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,false⟩,⟨1471,1,false⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_01Block85 (.nil))
      34 247 0x10ab021905020d170b181204033a0d01010e0510a9021c0e0a042b0e04040231020707050301100504000010a72d000506019f01000506019b010005060193020100001087020f0f01070e0103301302023a0404070110050200000ff11f00053801dd02090f1a1019050a0d0308101818010e050fdb1400051901cf02123b140a0701052f1002050101020e050fcd1400053101bb0100050601b10100050601ab0100052501a10204070e0a100808021f040101011811071007010114050f9f1a0005210195020100000f8f020b050719182b05042a0115010101010110050f8d020300000f83020100000efd02012a00410101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block87 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,false⟩],1471,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_01Block80 (.cons rankEight1155Head1303component_01Block79 (.cons rankEight1155Head1303component_01Block77 (.cons rankEight1155Head1303component_01Block75 (.cons rankEight1155Head1303component_01Block86 (.cons rankEight1155Head1303component_01Block84 (.cons rankEight1155Head1303component_01Block82 (.nil))))))))
      19 2242 0x52308042c0301010c1b08010d070104100000000c0f0f091704151332021e000607cc011001000501010712b30100000bc92a9909861fe7a6a2dbb1138ae3e1d0b708d6adacb09906aea1a0c5bd02f28f8ee5b301de8988f08574a9a99c9b34efefe9f51fdcdcd9930ac9c9c8b109afeaa2e508a6e6b3ad038ff8e0f702e2a2918f01effbd3e10197ea87ab4ffec6cb24adf1c515e8aac30bb6d39d06b8bce9038ef3e50184fbf775e48f68b3db22e6c922c8bf14f0df09bef1068feb0394fb0192000601bf01ed1ec5230bc906001a01bf01a70101000010a507000507ec019b09861fece682ce83138e8a81c8b508d7eda3cfbb06afae80c2e702f2cf8befe901deafbaa9bf74bdb6f7a134f981d98f1fe29acf890acbb3c58309b1b9d5df40000607ec0190bdf1f504000607ec01f0a5919304000607ec018cb0b124b495ff15ec8d990bb8d0870f000507ec018fb8df018592f507000a07ec01c8bf02001807ec011a01bb01a401000501bb019d01000507ec019f09861ff7e5c2b3a71394d6c1b8b108daed928dff06b1c7c0bdbb02f3cf8684d501defc9d9cb374e5d2adad358ba5b7c31fed96baf50acf87bea709b4d8bbd340000607ec0191c893f104000607ec01f0f88bf76dc29cd94791fc8524c0def313b3b98d0a94ed93059bc4b51c000601bb01c0f102000707f001c8bf02001507f001220bcf03001a01bb019c01000501bb0199010005088a01a109861ffda5a2a5f91397fce1b0af08dcad89ada106b2d4a0bae502f48f838f8b01dfa2ced5ed74f9e088b33594b7a6dd1ff2d4b0eb0ad0f1baf909b6a7eecd400006088a01928da4ef040006088a01f1a1c9a96dd58a87479e9bdb24c783ad13b6e4d30a96cd8d059cb7ab1c000501bb0185d7ef030007088e01c8bf020015088e01220bd103001a01bb0198010203000703b701d501000603b701a4e28b9d139ec9a1a0ab08dfacf7ebe506b4ede0b5b902f58efda3f701dfefb1c8e175a1fbbebf35a6db85911ffdd09cd70ad4c5b49d09b9c6d4c13b0006088b019397c6eb040006088b01f1f4c48d6dfae4e3080005088b01d3cca1030009088b019e9d9703000601e40185eb020007088b01c8bf020019088b01bf01001d03bb010e040a01312c04081013030103100301010212000000680707010f3a09170f0130010c23000a01bf010bdb02000504eb0198e481e39313a8bc8188a508e3ecddc9cb06b89480adb702f6cef4c39901e0e2c5f58f75dea4cfd135c290d2df208e89feb90ada83aa9309beb4edaf3c000607e20194e6f9e504000607e201f2f0fca36eb3aced47dbba8924e6b9cf10000907e201a0f5f902defafb0186cae50b000707e201c8bf02001907e201bf01001801d701850100150ad901080398019102000bcb2aa509862088c1bca8e5139edabde5a308dfb4e1f3ed06b4f3bfa1e102f591cba6cf01dff0f9fdc975a2e4bbd735a78ae0f91ffdecedaf0ad4cef9e509b9cf8fa908a89e8eb703939aafe302e2dfafbd01f1f69cd5019884a6d150d289c724d3ed8915ff8e9f0bc2cac106b9cbab039294a9018686e375f8bd68c5e122eccb22e6c914f4ad09c0c3068feb0395c10193000501bf0139f71ec5230bcb07001a01bf019001020000108902000bcf2aa909862093cac4eda113a5acdcc1c708e2b79eb58906b78ef495ed02f692b4e78301e0be9fd7b575cba2f0eb35b9beb3a52088f29ee30ad8a68aa109bcf0de9508ab8dc4cb0394a5ca8702e3d9ec9901f2c9dfd10198b8e59d50edf59b24e0c0f51686da930bc6c7cd06bbe8af03939f950186b58776a19968e9ed22f8cf22e6c914fbc909c3e7068feb0396cd0199000601d9018b1ec5230bcf06001a01d9018801020000090a032e1c1501100a13010408040a0101011218000707ae01108502000bd12aab098620998f898fbf13a8d5ebefd908e3f8bcd5d706b89ccecff302f6d2e9c79d01e0e4f2c4ab75dfc28bb535c2d89cbb208eb4f7bd0ada91d2bf09bec1c5cb08acc59fd50394eb979902e4978ac701f2f3c18f0198d384c350fbeb8524e6eaeb168ac08d0bc8c69306bcf6f10393e4cb0186cc9976b5c768fbf322fed122e6c914ff9709c5b9068feb0397930194000601b801951ec5230bd106001901b801108401020000000bd52aaf098620a49891d3fb13afa88acbfd08e6faf996f306bab883c3ff02f7d3d387d101e1b2989e97768880c0c935d58beee72099baa8f10adde8e2fb09c1e394b708afb4d5e90395f6b1bd02e591c7a301f3c7848b6edabc8547b6db8724f3bed713bdbbdf0a9a8d8105a2e4b176000501bb0186fabd699fff238ad522e6c91586b309c8dd068feb03989f18000601bb01a91ec5220bd506001a01bb01fd010100000ff302000bdb2ab5098620b4e5debad513b9a3b8d6b308ebbed3f8dd06bde192f29102f994f1a89f01e2a690e4f976c4de90a735f0d9aaa920aa82b2ff0ae3abbbd509c6d5cad908b3dbe7870397c798f302e6c9a2ad01f4c4a8c56f93b5ab47dbba892586bcb913c7beb10a9facef05a5bfbf78000501bb0187bff369d691239cdb22e6c915919d09cdd3068feb0399f118000501bb013ac71ec5220bdb07001a01bb01f2010200000fdd02000be72ac1098620d680f8888913cd9a94eb9f08f4c689bcb106c4b3b1ceb502fc97ade9bb01e48e81f2bd77be99afe336a7f4a1ad20cb92c79b0aeeb0ed8909d0bab79d08bcaa89c3039ae8e7df02e9b8d8c101f6bef1b97085a7f748a4f88d25acb7fd13dbc3d50aa9eccb05aaf5db78000501bc0188cadf6ac2b523c0e722e6c915a6f109d7bf068feb039d9518000601bc01831ec5220be706001a01bc01dc0102000001070081000bf32acd098620f79c91d5bd13e190f1808b08fdcdbf808506cb85d0aad902ff99eaaad701e5f5f3808178b7d4cf9f36df8f98b120eca2dbb70af9b69ebd09da9fa3e108c4f8abff039e8ab6cb02eca88ed501f8b9baad70f79ac348eeb69125d2b3c113efc8f90ab4aca705b0abf702e1acad0189d5cb6baed923e4f322e6c915bcc509e1ab068feb03a0b901d5e36ffd3bbf1ec5220bf30bc90a970983038101e701a5694d372321150f0b07050301130fc7010101bf00250101000100
      (by decide) ⟨735, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1303component_01Block88 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1459,1,true⟩],1611,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2505 0xee502000ccd2b91098614cee695b69709afba89deb906efccdcbcdd038fe8d8ca9301eff281f9a57dd48d9afb398efaaf9522a2c9b5f30bb698bcd10a908e84850985c3aec103b084d6d70381ebe4eb02839cb48155000601b30195c7af27a3aae51585f0c70b838a9905ce98b313000501b3018fd1d774849525f3cd22a4b316defb0f000701b301b98702000601b301811ec5210ccd06001a01b301e401000607b501d32b97098614d8cecac1c909b3f5969de706f2efc3c0c30391a787b4cd01f0e49e85fb7e8ff7ade539aa93ac8b22b2f280ed0bbbd0d5cf0a94f7939b0989eabfdf03b1d2b1890383a3bff5028497ea9f50000601b301baa6b127b684bb158ff3990b88aa8705d0eead13000601b30196897484952685d322a4b316e9e50e000701b301bad902000601b3019f1ec5210cd306001a01b301db01010000000cd52b99098614dbf1b1c5af09b5b3c588a106f3fb90c1e50391e6c1d88b01f18aa7b4ed7ea3f089b339b39bd5dd22b8aa99eb0bbdb8ddf90a96c4edcd098ba29ae903b296f9ef0383e0dea30284c0fca957000601e501c6c68727bca2ad15939edf0b8a8a8105d1e0ab13000601e501acef748495268bd522a4b316edb30e000701e501bb9f02000601e501a91ec5210cd506001a01e501d9010100000301060112121e0f040202013009030601030102140000001d060118181305100305120611060119102e000a11c9010cdb2b9f098614e5d9e6d0e109b9eed1c7cf06f79df7c5cb0393a4f0c2c501f1fcc3c1c37edfda9c9d39ceb4d2d322c8d2e4e50bc2f0f6f70a9badfce3098fc9ac8703b3e4d4a1038598b9ad0285bcb2c751000501ba014deba58927cefc83159da1b10b8fa9ef05d4b6a514000501ba0190f1a1748495269ddb22a4b316f89d0f000701ba01bcf102000601ba01c72299210cdb06001a01ba01d1010103000608b5010ec502000ce52ba9098614f687e9e3df09c1a6bbdbf106fcd7f8cbf50395e293f3fb01f3baf2abfd7fc3b5e6a339fbdea2ed22e3ebe1db0bcbf9a0c90aa3b2c0dd0996dff3b903b6bbc09f0387cad19302878a8cf90195c9af894ea8c3b727ee91bd15adfb8f0b9889d105d8f09b6e000501b00191e39f74849526bbe522a4b3178aa30f000701b001bfcf02000501b0013ff92299210ce507001a01b001c401000504a101ab02000cf92bbd098609d0969084b50787cbfad8c9039adcdad6e701f6b7d080f101818aecfaaf3ad6b1c3a1239a9ddbc70bde89f3ed0ab3bbc8d109a58d829d03bbe9989b038caf80df028aa5c1dd7985b59353000501ad0185adfb03000901ad0192f2db03000501ad0193c79b74e7eb26f7f922a4b317aeaf0f000701ad01c58b02000601ad01dd2299200cf906001a01ad01aa01000508a7010cff2bc3098609d4d19cc3e3078aeee1dcaf039c9b89c1a101f7a9ec8dc70181c6d78d993af1cac09723aac6a6c10be3c28ceb0ab8a4d7e709a9b493bb03bdb6f2cd038de6dbe9028ba0f7fb79bdc29550000501c40196feed03000901c40195a48d03000601c4018bcd759dfd2789ff22a4b317b9990e000701c401c6dd02000501c40140fb2299200cff07001a01c401a30101000005130c241403072e080a01020c1200070be9010e9f02000d832bc7098609d7cdfa98d7078d85fbdef3039d99fe889d01f7f5feebab0181eec8c4b53b83db93bb23b5b6d8bd0be7929dbf0abbc08ccb09aca3c9cf03bec08499038ee198c5028bf39c8f79e2f5c154000501b001a2dfb903000901b00196efd903000601b001b99975c28927968322a4b317c0b50e000701b001c7e902000601b0018f2299200d8306001a01b0019e01000501b0019d02000d852bc9098609d98ca98391078e91c8e095039dd9b8abdb01f89c889a9d018282c1a0833b8ce3bd8d23baeef1bb0be8faa5e90abd8de6fd09addba4d903bf84ccff038f9eb6f3028c9cae9979f5cf9753000501aa01a8cfdf03000901aa0197d5bf03000501aa0194cfff75d48f279c8522a4b317c4830f000701aa01c8af02000501aa0141992299200d8507001a01aa019c010200000e8102000d9d2be10986079b9ce4efad03a3d2f3d5c301fbe4f8ccf50183f1e9ebab3bf9c7b0e523fc919da30bfedb89e10ad0b2a3d509bef7e9d103c5bbb6c70394fda39b02908a87917bd6839f53000501ae01ef93a703000901ae01a19b8703000501ae0196e1c777acd727e49d22a4b317efab0f000701ae01cef702000601ae019122991f0d9d06001901ae010e8002000901ae01fd02000da12be50986079db3fef1f103a4d1e89cbf01fcb18baad9018499dba2c73c8bd88489248781cf9f0c82ab9ab50ad3cdd8b909c1e79fe503c6c4c8930395f7dff70290dcaba57bfbb6cb45e6c0d126faf3f355000901ae01a2e6d303000601ae018f9377d0e327f0a122a4b317f6c70e000801ae018301000601ae01a522991f0da106001a01ae01fc01020000010700810dfb02000da32be70986079ebfcbf39303a591a2bffd01fcd794d9cb0184add3fe953c94e0addb248cb9e89d0c8493a2df0ad59bb2eb09c39efaef03c78990f90396b4fea501f3eccbe37c8e90a157000501a70180e49903000901a701a3ccb903000501a70197a5f977e2e927f6a322a4b317fa950f000701a701d0c902000601a701af22991f0da306001a01a701fa01000504fe010dad2bf1098607a3f9ccf9bd03a7cec5f1b301fe95c3c485018591afc89b3cc289fdf524a7d2e5930c8d9bccb10add9ff6e509cab5c2a103c9dffcf70398e7968b01f5a4a6ed7cebd0cf45e6c0d1279e95d71384d7b909fcade705a7c9b702dc8cbf019897f778bd872894ad22a4b3188c9b72000701a101d3a702000501a10142e122991f0dad07001a01a101ef010100000de302000db92bfd098603aacba3c6a701fff9fbddb101868983edef3cf8bbf7e124c8a3fb870c988bfead0ae6f2959135000601a101ccfbb1db04000701a101b7b2fb03000901a10192aef703000901a101cbe2910199a0db0188ef9f5bedc528b8b918a1ef14000701a101d6cb02000601a1019d22991d0db906001a01a101e201000501a101e102000dbb2bff098603ab8adde9e50280a0858ca301869cfcc9bd3d81c4a1b324cddc94850c99f486d70ae8bfefc32f0006019501cdbffac1040006019501b0d1d2a1040009019501968dd5030009019501cca6c30199b7c1018983cd5bedc528bebb18a5bd140007019501d791020006019501a722991d0dbb06001a019501e0010200000dd702000dc52c890986018780d893c33daeedf1cd24e8f590fb0ca2fcb0a90af0c4b3bd089781c9bf03d096e6bf02dd80c39501b1d4eedf5f97b59d31ede58319a8e7ab0dccbebb06ac9d9303cefcbd019aa9bf0189e9b35bedc528dcc518b7c30d8fd306edd703d9ef01efaf7db143d922991b0dc50bb30a970983038101e701a5694d372321150f0b07050301130dd60102019800390101000100
      (by decide) ⟨805, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block89 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1459,1,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_01Block88 (.nil))
      35 2857 0xe05043f1b041a18120403010c0d000718c60110a902000bd52a9909861fe6e78fb3f9138abdefd2af08d69c8feba106ae94cff0e502f289aff98b01de85cffbed74a7c2a2b334ef86ecdd1fdc9ddaeb0ac9b4c8f909afd7d4cd08afb4d5e9038ff2c6ef02e591c7a301eff7f7a96d87fc8747b6db8724ada9ad13bdbbdf0a9a8d810598e1ab73000501b80184f9ef699fff238ad522a4b31586b309c8dd068feb03989f18000601b801a91ec5220bd506001a01b801a801000508e8010bdb2a9f09861ff79592c6f71394a6a4dde108dad79caacf06b1b7b6f4cb02f3c7dee3c501def7ec88c374e3acb59d358a9fe9d31fecc6a5e50aceece1f709b4c0e3e308b3dbe7870391c0a1a102e6c9a2ad01f0f3adc76dc0898947dbba8924c0838313c7beb10a9facef059bb7a56f000501bc0185bea169d691239cdb22a4b315919d09cdd3068feb0399f118000501bc013ac71ec5220bdb07001a01bc019d01010000108702000be72aab09862097f198ecf313a7f78ef4c508e3cdb5a9ab06b7fd84fc9702f6c4bcb8b901e0dca4a1ef75db80daf135c0d1e3bf208d97bbd90ad9dd93f309be93828f08bcaa89c30394dbd68502e9b8d8c101f2ea9a8360000601bc01a4f88d24e5b6af13dbc3d50aa9eccb05a0e39913000501bc0186c7856ac2b523c0e722a4b315a6f109d7bf068feb039d9518000601bc01831ec5220be706001901bc01108602000501bc01f102000bf32ab7098620b8cd9f92ef13bbc7f98ba908ecc3cea88706bec2d383e302f9c19a8dad01e2c0dcbb9b76d2d580c535f783ddab20ade8d1cd0ae4cdc5ef09c7e5a0bb08c4f8abff0397f78ae902eca88ed501f4e186bf5a000501bc0148eeb691258ae9db13efc8f90ab4aca705a68f8d14000501bc0187cfe96baed923e4f322a4b315bcc509e1ab068feb03a0b918000601bc01bf1ec5220bf306001a01bc01f001000502fc01e302000bfb2abf098620ceb5a3ac9713c8d3959ac108f2bd89d1ef06c2f18788eb02fbbf839ba501e3d981f6e377a2b7eefd369ba583f320c3c9b5c50aebede79709ce9c8a8308cad798a7039a89ae8102ee9d888d01f685cee75a000601c0019fb4e925a3e1a313fcf7910abbac8f05a9d78513000501c00188ab816bf6f123fcfb22a4b315cafd09e7f3068feb03a2d118000501c0013be71ec5220bfb07001a01c001e2010203000704b501cf02000c872acb098620ef91a9d29313dca3ffb1a508fbb3a2d0cb06c9b6d590b702febbe0f09901e5bdba908f789a8c94d136d1d6fddf20e49acbb90af6de999309d7eea8af08d3a5bae3039da4e2e502f18cbea101f7fcbba35a000501bc0149e8f2ed25c994cf1490fcb50ac5ebeb05af82f914000601bc01b3e56ce39524a18722a4b315e0d109f1df068feb03a5f517000601bc01a31ec5220c8706001a01bc01ce01000508cb01c502000c8d2ad1098620ffbface59113e68cb4bcd708ffeeaf8ff906ccd9bc949d02fffa8fdad301e6afd69ce578d5f6a7bb36eceffad520f4c396b30afc96b29109dcd7b7c508d7cccc81039ef2bd9702f2c499ab01f8f7f1c15a000601b9018dd1ef25dbeea5149aff870acb8bd905b1d8f313000501b90189f8976d99a724b38d22a4b315ebbb09f6d5068feb03a7c718000601b901c11ec5220c8d06001a01b901c401000602f301912ad50986218ab3aef1e513ecd282c4a30982eb8ce4ed06cef0d696e10380f984a1cf01e6fbe8fac978fde7ded736ff80cdf920ffb3c8af0affe6c2e509dff2eca908dabc8295039ffbcee302f3bed68701f9ca95d556000601ba01a6919b25e8aa8914a1d6930acecbcd05b3bcef13000601ba01a5e36dbdb324bf9122a4b315f2d709f9f9068feb03a8d317000601ba01d51ec5220c9106001a01ba01bd010103000609f8010fb502000c972adb098613f6bab7cfd50987a699a49b06d293bd9ac70382b7b38c8901e7ee85879f79b9d1f1c1379a99caef218fdc93a90b859edbe309e4dbfbbf08dee393b303a1c9a99502f4f6b19101fac5cbf355000601b301caf09d25fb83df14abd8e50ad3ebbb05b692e91300050788018aea956df3c524d19722a4b315fdc109feef068feb03aaa501d5e36ffd3cf31ec5210c9724001a01b301b401000609f8019f2ae309861483c5d3deed098d9fd4ce8306d6c1f19fcf0384b59c9a8101e986aac2e77a89b4dff937bebaf1b721a5bcf7a10b8cbefd8b09eb92e58708e4c1ffdb03a3dbccad02f6ebaac901fbea949b50000501b3014afbeef52693fba714b986fd0adaeba305b9dae102f5eedb018bc5ad74849524e99f22a4b3168bf928000701b301acbd02000601b3019b1ec5210c9f06001a01b301a701000509f8010ca32ae70986148a8ba1e6b909909cb2a2f706d8d98ba2930385b490e0fd01e9d2bda0cb7ab1a6979537d0cbc4db21b0ada99d0b908f8ddf09eeae99eb08e7b1b5ef03a4e4ddf902f7e5e7a501fcbcb8af51000601b60194aea126a0b78b14bfde890adeab9705bbbedd02f6e8ef018bf2f974849524f5a322a4b316939527000701b601adc902000601b601af1ec5210ca306001a01b601a1010100000f9502000cab2aef0986149796bdf5d1099695edccdf06dd87bfa79b0387b1f9eef501eaeae2dc937b818985cd37f4eceba321c68e8d950b97afaf8709f4e583b308ed90a29703a6f7819102f9dae0dd01fde180d75a000601b601c5acf926b9aed314cd8ca10ae5aaff05bf86d502f8dd97018cce91748495258dab22a4b316a1cd27000701b601afe102000601b601d71ec5210cab06001a01b60194010200000f8f02000caf2af30986149ddc8bfd9d099992cba1d306df9ed9a9df0388b0eeb5f101ebb6f5b9f77ba8fabce93886fdbec721d0febf910b9affbfdb09f880b89708efffd8ab03a88092dd02fad59db901feb3a4eb5a000501b6014bddeca526c5eab714d3e3ad0ae8eaf305c0ead102f9d7ab018cfbdd7484952599af22a4b316a8e928000701b601b0ed02000501b6013deb1ec5210caf07001901b6010f8e02000501b601fb02000cbd2b81098614b4cfdd97e709a3c7938ae906e6eff4b2cd038bed86aea301edc1b782957cb4c7be8b38c6b7e28521f787ee830ba7d7fa810a83a0b0f508fa85d5f103abe090a702fe81f1fb0280d3a3b154000601b601b3c9ff26f1bbd514eb94970af58ac905c788c313000601b6019ba774849525c3bd22a4b316c28b0e000701b601b4d702000601b601b11ec5210cbd06001a01b601fa010200000ef502000cc12b85098614bb95ab9fb309a6c3f0dfdd06e9878eb591038cebfaf59f01ee8dc9dff97cdcb8f5a738d8c8b5a92281f89fff0baba88ad50a86bbe5d908fcf58c8503ace9a1f302fefcaed70281a5c7c55a000601ba01cc89ab26fdf7b914f1eba30af8cabd05c8ecbf13000501ba018ec8f374849525cfc122a4b316c9a70f000701ba01b5e302000601ba01c51ec5210cc106001a01ba01f401020000010700810eed02000cc72b8b098614c4fde0aae509aafefd9f8b06eca9f5b8f7038eaaa9dfd901eeffe5eccf7d98a3889138f3e1b29f2292a0eaf90bb0e0a3d30a8ba4f4ef09819c9da303aeb6fca50380b489e10282a0fde35e000601b301f0e8ad2790d18f14fbedf50afdeaab05cbc2b913000601b3018da574849525e1c722a4b316d4910e000801b301b501000601b301e31ec5210cc706001a01b301ec01020000000cc92b8d098614c8a0c7aecb09acbdac89c506edb5c2ba99038ee9e4839701efa5ef9bc17dac9be3df38fce9dbf12297d983f70bb2c8abfd0a8cf2cfa10982d3f8ad03aefbc58b0380f1a88f0282ca8fed0195c9af894cfd88832796ef8114ff99bb0affcaa505ccb4b702dc8cbf018fa48b74849525e7c922a4b316d7df0d8fd306edd703b7fb01efaf7db13eed1ec5210cc90bb30a970983038101e701a5694d372321150f0b07050301130ee9010101b600430101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block90 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1459,2,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 182 0xef70200051d01ef02021a19372207080d010101010c050eed1200056301eb0100050601e50100050601dd0100050601db0100052601d30213020601180b090418090602030201010711111c0101010118050200000ec52100050601ad0100050601a50100051f01a10207260a0b010c080906012e010f0b0e050e9f020300000e9d020100000e832000050601fd0100050601fb0100050601f10100050601e30100050601e1020100000dd702010900430101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block91 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1459,2,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_01Block90 (.nil))
      36 177 0x10c30212030424090402170115231011080e0510c11500052d01bf0100050601b70100050601b30100052101ab0215080704130118151602032d030c0904100510a902030000109f0201000010892200050601f30100050601e50100052301d102010802021906100218601106010b310b010112050fcf020300000fc71e00050601bf0100050601b50100050601a90100050601a3010005060197020100000f91020100000efd02010f00450101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block92 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1459,1,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 215 0xef70200051f01ef020b141829040118170f01060203010e050eed1400054b01eb0100050601e70100050601dd0100050601db0100053901d3021610281a170127120602030201020e050200000ec7021807103111030201012610070301052700062901c50100052901ad0100050601a50100052301a10206010204062b060c0c5f150320111601010112050e9f020300000e9f020100000e832400051b01ff0210140813650a070303020a050dfd020300000dfb1600050601f10100050601e50100050601e3020100000dd702010900430101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block93 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1459,1,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_01Block92 (.nil))
      36 205 0x10c302092a0a010a0e182f0312020101010e0510c11500053101bf0100050601b70100050601b30100052501ab020b0f0c2618080f011816010304071000063901140510a902030000109f0201000010891000050601f30100050601e50100052701d1021505010b0e1008180d0404021908100d04030201010116050fcf1c00052701c70100050601c10100052101b7020b0c01102e0a1601010b22170201010110050fb5020300000fa91c00050601a3010005060197020100000f91020100000efd02010f00450101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block94 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1453,1,true⟩],1611,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 2489 0xeef02000ccd2b8b098614c3f991b1c909aac2d9ade706ebfddb90c3038e969de4cd01eef3ded5fb7d91fadde538f0f1fc8b2290c4b0ed0bb096e5cf0a8ae3e39b0985c3aec103aea1a1890381ebe4eb028293fa9f55000601b30195c7af278ed4bb1585f0c70b838a9905cb9ead13000601b301868973c78b25f3cd2292ad16defb0e000701b301b98702000601b301811ec5210ccd06001a01b301ee010006078001d32b91098614cddcb18ed709aefbb99df906ef9ee5da9d038fd3e8b4d301efe5bed2e57dcdc5b1bb398bfcd0d522a0e4b0b30bb5cc90910a8fcaadc50989eabfdf03afee8f970383a3bff502838eefc150000601b301baa6b127a1a4a5158ff3990b88aa8705cdf2f313000601b301ca9773c78b2685d32292ad16e9e50e000701b301bad902000601b3019f2287210cd306001a01b301e501000601b301d52b93098614d0fdbbd8b109b0b983edff06f0a9e99dbb03909381a4d501f08bb3fcb37de1b3cdad39958097c322a699daf50bb7b39ea70a91979bd3098ba29ae903b0b2b3f10383e0dea30283b7ebf750000601b301c6c68727a7bef315939edf0b8a8a8105cee4b513000501b3018fe0f173c78b268bd52292ad16edb30f000701b301bb9f02000601b301a92287210cd506001a01b301e301000509f5010cdb2b99098614dae0dbb5bf09b4f1e3de9106f3caf3e7950391d0cbf4db01f0fd93f99d7e9cfea18339b08aec8d22b6b9dabb0bbce8c8e90a95fde5fd098fc9ac8703b1ffa1ff038598b9ad0284b2e19951000501b7014deba58927ba8edd159da1b10b8fa9ef05d1b8fb14000501b70190a4ff73c78b269ddb2292ad16f89d0f000701b701bcf102000601b701c72287210cdb06001a01b701db010103000705c4010ce52ba3098614eb8690a68109bca5d8eeaf06f98285b7ab03948cc8a4e501f2badec9a37f80a5acbd39dd9cceb322d1c4af850bc5ec8fd70a9dfe8cc30996dff3b903b4d4d9c10387cad1930285ffcfa70194fad1974ea8c3b727d993e315adfb8f0b9889d105d5f0c56a000501b0019196c173c78b26bbe52292ad178aa30f000701b001bfcf02000501b0013ff92287210ce507001a01b001cd01000502dd01b502000cf92bb7098609cb8dc38eeb0783f0a8d7d7039984c184f901f5b5f3e9af0180c6f3c3b13ab7c092ff2387d9d8990bd7f39db30aadfed9cf09a58d829d03b9ffc8c5038caf80df028999abc378c5d9cd45c1e1cf25f1aae55b000901ad0192f2db03000501ad0192f9c574e7eb26f7f92292ad17aeaf0f000701ad01c58b02000601ad01dd2287200cf906001a01ad01b401000509d3010cff2bbd098609cfc6a2fefd078791b3a1b1039ac28bd4ff01f6a7d3e699018182be97873ad2cae7c92397f9d7df0bdda8c7f50ab2e5a3f909a9b493bb03bbccb6d3038de6dbe9028a94a0e578fdc98b50000501b00182f2b303000901b00195a48d03000601b001bdd3759dfd2789ff2292ad17b9990e000701b001c6dd02000501b00140fb2287200cff07001a01b001ad010100000ea902000d832bc1098609d2c1b89f890789a7baa7ed039bc0bdb58301f6f3beb9b50181aa9aceeb3ae4d1f5a523a2e4ace30be0f6e4a10ab5ff809509aca3c9cf03bcd58087038ee198c5028ae699d179a2e8df59000501b1018ecce703000901b10196efd903000501b10193eb8775c2892796832292ad17c0b50f000701b101c7e902000601b1018f2287200d8306001a01b101a8010203000609b201000d852bc3098609d3ff82ef8f078ab2bdeb8b039bffd6a58501f799b3e3830181be88eadd3aedd5bc9323a899d7a50be2ddf2b70ab7cbeea309addba4d903bd99a4e1038f9eb6f3028b8f968779b5b8c951000501cd0194ba8103000901cd0197d5bf03000501cd019481e175d48f279c852292ad17c4830f000701cd01c8af02000501cd0141992287200d8507001a01cd01a5010100001c1f1e2104040101180a151001010e0000000c511306021d110614010a22000a099e010d9d2bdb09860797b6e891f303a1f680e59d01fae0b3d6ab0183acb3b9b53bda808ebb23e999d5bd0bf8b39cbf0acae697cb09bef7e9d103c3ccdd990394fda39b028efaeb8f7b94f6c14a000501a701dad8b903000901a701a19b8703000601a701929977acd727e49d2292ad17efab0e000701a701cef702000601a7019122871f0d9d06001a01a7018901000601a701a12bdf09860799ccef98af03a2f4b2c5a101fbac9ea9c70183d48ff1993bec879c9723f484aac10bfc81b8eb0acdfff3e709c1e79fe503c4d5a6cd0395f7dff7028fcce3fb7bba969549000501a701e6b2ed03000901a701a2e6d303000601a701bfcd77d0e327f0a12292ad17f6c70e000801a7018301000601a701a522871f0da106001a01a7018501000603ef01a32be10986079ad7f2dbcd03a3b3cbb5a301fbd293d3950183e7fe8d8b3bf58ae38523f9b9d5830bfde8c7810acfcce1f509c39efaef03c599cba70396b4fea5028ff5e0b17bcce5ff45c1e1cf26eca08751000901aa01a3ccb903000501aa0196d6a777e2e927f6a32292ad17fa950f000701aa01d0c902000601aa01af22871f0da306001901aa010e83010100000df902000dad2beb098607a08f84abe303a5efc7e5ad01fd8fdea39b0184cba598c53ca29cc5ab2494c4a9cd0c86ec8def0ad7cd88bb09cab5c2a103c7ef82e90398e7968b01f5a4a6ed7ca9f59145c1e1cf2789c28912fad4e709f78df905a7c9b702dad5a10197c7e978bd872894ad2292ad188c9b7c0007019e01d3a7020005019e0142e122871f0dad07001a019e01f801020000000db92bf7098603a8eadd85b901fef39e9cef0185c2babff13cd8b1eebf24b584a8d90c91d6e2f30ae19a9d8f320007019e0188df85030007019e01b7b2fb030009019e018590e9030009019e01c9f08f0198d0850188ef9f5bedc528b8b918a1ef140007019e01d6cb020006019e019d22871d0db906001a019e01eb01010000000dbb2bf9098603a9a9f5f5bb01ff9993c6bd0185d6a8dbe33ce1b5b5ad24bab9d39b0c93bdf1890ae2e78b9d320006019f01cbcd83df040006019f01b0d1d2a1040009019f0188edcb030009019f01cab49d0198e6df018983cd5bedc528bebb18a5bd140007019f01d791020006019f01a722871d0dbb06001a019f01e901010000010700810ddf02000dc52c8309860280d6de96c30186b9cfe79d3d8ec797d324d5c4a7e50c9cc1b7f70aeae7b1e30892dab8a103cea2bba102dbc8e88b01b1d4eedf5ee5a88331d3c5dd199bbdb50dc5aaa506a8f1cd03cd88e30199d8a10189e9b35bedc528dcc518b7c30d8fd306ea8903d9ef01eeb17cef43d922871c0dc50bad0a970983038101e701a5694d372321150f0b07050301130dde010200000dd7020b02021114160101010201100c010804030512050dd3020301bf003d0101000100
      (by decide) ⟨805, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block95 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1453,1,true⟩],1531,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_01Block94 (.nil))
      29 2298 0xfef02000bfb2ab9098620bd9ff4fbc913beacdfe3df08ede5e5dbf106bfb9cacbf502f9f7a1f3fb01e2e194abfd76e3d3e6a335fee0a2ed20b2b9e1db0ae693a0c909c994c0dd08cad798a70398b1c09f02ee9d888d01f5848cf95b000601bd019fb4e9259091bd13fcf7910abbac8f05a6f09b13000501bd0187e39f6bf6f123fcfb2292ad15cafd09e7f3068feb03a2d118000501bd013be71ec5220bfb07001a01bd01ee0102000001070081000c872ac5098620ddeadedccd13d1f39f9dfb08f6d7a5bc9506c5fbdfdfa902fcf2b7948701e4c4d4a5d177dae98dcf36b4f5cc8120d2f9e0e70af0fdf5cd09d2e1d5b108d3a5bae3039bcb9cbb02f18cbea101f6f9f7bd61000501e70149e8f2ed25b5b1911490fcb50ac5ebeb05ac99a714000501e70188ebbb6ce39524a1872292ad15e0d109f1df068feb03a5f518000601e701a31ec5220c8706001a01e701d901010000240c103901161a030803010301060e0000001305210f031510030518170108030a02010129000c0f95018d2acb098620ee9093cd8f13dbd6befb8908fb9085aca706c99ceaa98302feb081e48d01e5b6b4a2bb7896b3e1a536d080a0cb20e399e0ad0af6b3a08f09d7c89fdb08d7cccc81039d988ac902f2c499ab01f7f4ecdf56000601d0018dd1ef25c880fb149aff870acb8bd905aeeded13000507d40189afc96d99a724b38d2292ad15ebbb09f6d5068feb03a7c718000601d001c11ec5220c8d06001a01d001cf010100000403021631650c03023316030c120007068b010fc902000c912acf098620f8feb6edbb13e298d48ebd08fe8b9accb306cbb2f1afbf02ffaeb3c49101e6829ef5d778be90998936e287aea720ee84b5b10afa81bcbb09dae1fbf708dabc8295039ea0d3fd02f3bed68701f8c6e5cb5b000601b301a6919b25d4b69714a1d6930acecbcd05b0d0f102f2c3950189dcfd73c78b24bf912292ad15f2d727000701b301a8d301d5e36ffd3cd51ec5220c910e001a01b301c801000608ed01972ad5098613ebfbf3ebcb0982c3fabcc506ced3fbf9990380ebfe949701e6f3fef2c178f9daecdf36fd9282f120fea4b4f70affb6e6fd09dfc8c6a108dee393b3039fedc28b02f4f6b19101f9c1daed50000601b601caf09d25e7868114abd8e50ad3ebbb05b3a5b702f3fab3018aa18b73c78b24d1972292ad15fdc127000701b601aaa502000501b6013cf31ec5210c9707001a01b601bf010005068401b302000c9f2add098613f9809e92b30988baa4fcdd06d3808a86910382e8e1d49f01e88bd498f979c993dca737a1a09ea92193f9deff0b86d39fd509e5fbfed908e4c1ffdb03a1fed4f302f6ebaac901fae5ccc554000501b6014afbeef525fff0b914b986fd0adaeba305b6ebbf02f5eedb018afbf373c78b24e99f2292ad168bf928000701b601acbd02000601b6019b1ec5210c9f06001a01b601b2010200000fad02000ca32ae1098613ffc2b3a5e7098bb5ba9ce906d596918ccd0383e793b4a301e8d7beec9579f0f0948b37b3a7ac85219ee4b4830b8aa1bc8109e995daf508e7b1b5ef03a3879ea702f7e5e7a501fbb7c5b15a000601e50194aea1268ca5d514bfde890adeab9705b8cec302f6e8ef018ba9a773c78b24f5a32292ad16939527000701e501adc902000601e501af1ec5210ca306001a01e501ac010200001f192b04011804070d07050507010e00000005020103020102010201010b010408604601461b0c0d162e000b07bb01ab2ae90986148cc6ddcccf0991abe4dd8106d9c29f99c50385e3f6f4ab01e9ef9492cd7ac0a983d337d7b5c7bd21b4b9de8b0b91bdf4d909efc993ad08ed90a29703a598b18f02f9dae0dd01fcdbb78950000601b301c5acf926a5908d14cd8ca10ae5aaff05bc94cb13000601b301848f73c78b258dab2292ad16a1cd0e000701b301afe102000601b301d71ec5210cab06001a01b3019f01000507bb010caf2aed0986149388f2e0830994a6f9fd8d06dbd8a6a0810386e2a8d4af01eabafee5e97ae885bbb737e9bcd59921bfa4b38f0b958c918509f2e2efc908efffd8ab03a6a0fac302fad59db901fdadaff551000501b6014bddeca526b1c5a914d3e3ad0ae8eaf305bdf7cf14000501b6018cb1c373c78b2599af2292ad16a8e90f000701b601b0ed02000501b6013deb1ec5210caf07001a01b60199010100000f8502000cbd2afb098614a9f0bce3f9099ed684adb706e3a5bef6d3038a9cd6e4bd01ecc4b4898b7bf388fed538a8d5c59b21e599dcdd0ba1ddf49f09fdfcf2ab08fa85d5f103a9fefbb902fe81f1fb01ffcc96ef5a000601b301b3c9ff26dcffcb14eb94970af58ac905c4929d13000601b301d0b973c78b25c3bd2292ad16c28b0e000701b301b4d702000601b301b11ec5210cbd06001901b3010f8401020000000cc12aff098614b0b2d1f7ad09a1d199cdc306e5bbc5fd8f038b9b88c4c101ed909edca77c9ae5b6b938badcd2f721f084b1e10ba5ac90cb0a8196cec708fcf58c8503ab87c4ed02fefcaed702809e8fdb58000601b601cc89ab26e9b4e714f1eba30af8cabd05c5f5a113000501b6018dfded73c78b25cfc12292ad16c9a70f000701b601b5e302000601b601c51ec5210cc106001a01b601ff010100000ef702000cc72b85098614ba95f1d4bb09a689f9bdd506e8dcd0c6e9038cd8d394c701ee81fed9917cd6b08a8f38d5e7a7c12280a4b1a70baae1bb8d0a85fd98f109819c9da303acd4b2fb0380b489e102819984fd5a000601e901f0e8ad26fc84d114fbedf50afdeaab05c8c9e713000601e901c1fb73c78b25e1c72292ad16d4910e000801e901b501000601e901e31ec5210cc706001a01e901f6010200001601060709031818120103010118180708030301010216000000130331040c0c030d030518150201100402031232000a01ba010cc92b87098614bdb6fc9e9509a7c7c48ddb06e9e7d48a87038d97ec84c901eea7f482df7cea9ea68138deeaeeaf2285d9dbe90bacc8c9a30a87ca86ff0982d3f8ad03ad98d7d50380f1a88f0281c281b30194fad1974cfd888327829f9f14ff99bb0affcaa505c9bba902dad5a1018ed8d573c78b25e7c92292ad16d7df0d8fd306ea8903b7fb01eeb17cef3eed1ec5210cc90bad0a970983038101e701a5694d372321150f0b07050301130ef3010101b000310101000100
      (by decide) ⟨765, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1303component_01Block96 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1453,2,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 177 0xef90200051c01f50213100526042f02013c01020206020e1100054e01ef0100050601e70100050601e50100050601dd0100050601cf0100050601b70100050601af0100050601a90100050601a70100051e018b020818071818482f0123010c040904070110050200000e87020100000e851f00050601f90100050601ed0100050601eb020100000de10210030a0e01182d031815070508030201010112050ddf020300000dd902012600430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block97 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1453,2,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_01Block96 (.nil))
      36 199 0x10cb0200051e01c3021a0404182b071701171201080c070301101300052601bf0100050601b70201000010ab02140201010111192f04010e0c17060c020204120502000010952100050601ff0100050601f10100050601db0100053301d10248091d3403030c010601020101010e1100053d01cb0205010237185433031d0d0c010c050fc9020300000fc11800050601b50100050601ad0100051a01a1020612380c110a01020c1d140c0c050200000f9b150005060187020100000f8102010900450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block98 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1453,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 181 0xef90200051e01f5020d040d571b1501010108010208020301101300055001f10100050601e90100050601e50100050601dd0100050601cf0100050601b70100050601af0100050601ab0100050601a701000520018b020104070e0a1822071e18010801040404030112050200000e87020100000e852100050601fb0100050601ed0100050601eb020100000de1020d06070414430202011716030b020202040412050ddf020300000dd902012600430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block99 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,2,true⟩,⟨1453,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_01Block98 (.nil))
      36 213 0x10cb0200051c01c3020706370e035c1c2f0a03040701010e1100052401bf0100050601b70201000010ab0229060e0b180612170114190201090c04100502000010951f00050601ff0100050601f10100050601db0100053d01d102040102020101180e1b5f130c150418090c04121500054b01cb02081118280401010119150305010a0502010112050fc9020300000fc11e00050601b50100050601af0100052201a10202030103020101240c0a0e660a0533090d01010114050200000f9b1d0005060187020100000f8102010900450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block100 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,true⟩,⟨1453,1,false⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_01Block95 (.cons rankEight1155Head1303component_01Block97 (.nil)))
      21 1809 0x10ff0200050601e50201000010cf020109000e0fb60110fd02000bb329f109861ef9defab5b112c985e386b708b8bce79a990698accbd7bd02e894a2b3b301d88c94d2857198d3fa9b33b9e0abf51eefb9e7930aa593a2b1098fc5c4e5089781c9bf03859796f702dd80c39501e9c18de10195c9af894deb84cb23b0d3c5159d98c30b8fa59d06ac9d93038495e50181b1f774849566ed9922a4b32292ad14c98509aceb068feb038ef90194000501bf0138ff1ec5230bb307001a01bf01050deb0110e302000bbf29fd09861f9aa9e496b512dccca2c0d308c1aea6fabd069eeee0eaf102eb8fb7d3bf01d9efd4cbd9728fe9a1c733eff5d5891f8ff9e69f0aaffdf7b5099992d9b9089fcfebfb0388b0f39302dfeff9a901ebb6f8a50196e6eaed4ebcfdb723d5f39915b3c58f0b9affd106b2f49f0387aeb90182ba9374fea967d9bd22c8bf2292ad14ded909b6d7068feb03929d0194000601b801bb1ec5230bbf06001a01b801e20100050cac010bc92a8709861fb5bdbca7a312ecf1d7b19508c8e29c8adb06a4a5f2bb8702edcbb483c901dbad9f9bdf72f390ad81349d87b7af1fab84bae90ab981bea309a192ffff08a6e6b3ad038b86aad502e2a2918f01ed83e6b36bdee8dd46ed9d8323f4f89f13a9b6bb0a8fcda50590daa96f000601b801abd568b3db22e6c92292ad14f0df09bef1068feb0394fb17000601b801ed1ec5220bc906001a01b801cd01000604dc01cb2a8909861fbaf4cdf7b912f092e1faef08ca9fe6dae106a5b0f5fea502ee8accf3cb01dbd394c5ad7386fec8f334a68afe9d1fb0b9e5ab0abae8ccb909a2dfee8d08a89e8eb7038bcacfaf02e2dfafbd01edace2e96bf1b8c746f9bcd923fb92ed13ace2810a91ad9f0591cbeb6e000601e801c2af68c5e122eccb2292ad14f4ad09c0c3068feb0395c117000501e80139f71ec5220bcb07001a01e801c9010100000c1f1a030a0d10020202031818020a0209021200000078151a191303012708020c040303022a000d04dc01cf2a8d09861fc5e2f197e512f6d4f78ea308cd9afbfaed06a7c6fd84e102ef88fed3cf01dc9eff98c973aedb80d734b8928bf91fbba4baaf0abeb6e8e509a5f9caa908ab8dc4cb038cd398e302e3d9ec9901edfedbd56c96d89b4791fc852487c88913b3b98d0a94ed930593aeef6e000501bc0183efe368e9ed22f8cf2292ad14fbc909c3e7068feb0396cd18000601bc018b1ec5220bcf06001a01bc01c10101000001070081000bd12a8f09861fcb9a82e7fb12f9f681d7fd08ced8c6caf306a8d280c7ff02efc897c3d101dcc4f4c29773c2c99cc934c195d2e71fc0d9e4f10ac09df6fb09a7c6b8b708acc59fd5038d97bdbd02e4978ac701eea7d88b6ca9a885479e9bdb248de2d713b6e4d30a96cd8d0594a0b179000601b80186bd68fbf322fed12292ad14ff9709c5b9068feb03979317000601b801951ec5220bd106001a01b801bd01010000000bd52a9309861fd688a688a71380b896ebb108d1d3dbeaff06aae887cebb02f0c6c9a3d501dd90df95b373eaa5d4ad34d39ce0c31fcbc4b9f50ac3ec93a709aae094d308afb4d5e9038ea086f102e591c7a301eef9d0f76ccec7d947b6db87249a97f313bdbbdf0a9a8d81059683b575000601e801b3f1699fff238ad52292ad1586b309c8dd068feb03989f17000601e801a91ec5220bd506001a01e801b5010100001c010f0a16010f06021801191503030b08031200000006040c013103060f15022c040d0b0101102c000a04b7010bdb2a9909861fe6addaf8e9138a9bb6c8bf08d68cbbdb9106ae8992989502f28493f3db01de82bf929d74a5f0a88334eea7b58d1fdbe4b9bb0ac9a1bde909afc6defd08b3dbe787038fecf4ff02e6c9a2ad01eff4c6996d86b79747dbba8924ace7dd13c7beb10a9facef0598d7fb6f000501bc0184f7ff69d691239cdb2292ad15919d09cdd3068feb0399f118000501bc013ac71ec5220bdb07001a01bc01a901010000109302000be72aa509862086f8c4d9ed139de1f682db08defdfbbbb506b4cba7abc902f4ffa993e701dfe5ff8bf1759d85cfaf35a4bcdea11ffca4b8c70ad48c92ed09b993f3d108bcaa89c3039386d19b02e9b8d8c101f1eab0dd60000601bc01a4f88d24d287b113dbc3d50aa9eccb059e818713000501bc0186809b6ac2b523c0e72292ad15a6f109d7bf068feb039d9518000601bc01831ec5220be706001901bc011092010200000ffd02000bf32ab1098620a7c3aebaf113b1a8b5bcf708e7efbb9bd906bb8dbcbefd02f7fabeb3f301e1c9bf85c576949af6db35dad287b5209ce4b7d30adef6e7f109c2e188a508c4f8abff0396a0adb702eca88ed501f3e09ba10194fad19748eeb69124f7a78513efc8f90ab4aca705a3aa9302dad5a1018788b76baed923e4f32292ad15bcc509e1ab068feb03a0b901d5e36ffd3bbf1ec5220bf30bad0a970983038101e701a5694d372321150f0b07050301130ffc010201c000290101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1303component_01Block101 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,false⟩],1453,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1303component_01Block87 (.cons rankEight1155Head1303component_01Block89 (.cons rankEight1155Head1303component_01Block91 (.cons rankEight1155Head1303component_01Block93 (.cons rankEight1155Head1303component_01Block100 (.cons rankEight1155Head1303component_01Block99 (.nil)))))))
      15 927 0x10ff0200050601e50201000010cf020109000a01010a0a010701de01d7020103000701d3010bbf2a8309861faae983eeab12e6bf82a8cd08c5ee8cd8a306a29580e2ef02eccfaef2e101dae2e8f88772cc92b2d9348baba2d71fa0b3c8810ab5bbedab099e80f2a7089fcfebfb038a80a68d02dfeff9a901ecb3b0bb0196e6eaed4ee6bae923e8e0c715beed910ba0f68f06b2f49f0388fda70182ff8d74fea967d9bd22c8bf22a4b314ded909b6d7068feb03929d0190000601d301bb1ec5230bbf06001a01d301d501010000040604020255020208081045023d24191016000705f10110c102000bc92a8d09861fc68b898dfd12f6ed85bbcb08cda5f6ecc506a7cf81e99902ef8cd2a49701dca197e2c173afedfcdf34b8d4f2f11fbbccc4f70abec496fd09a685b6a108a6e6b3ad038cd7928b02e2a2918f01ee818aed6c97e28346ed9d832487f68113a9b6bb0a8fcda50593b5b773000501bb0183f18b68b3db22e6c922a4b314f0df09bef1068feb0394fb18000601bb01ed1ec5220bc906001a01bb01c001000501bb01bd02000bcb2a8f09861fcbc58a94a712fa8fecbfb108cee4a5d6ff06a8daceeabb02efcc8cc7d501dcc7a191b373c3e6d8ad34c1dd9cc31fc184ddf50ac0ac9fa709a7d390d308a89e8eb7038d9bdaf102e2dfafbd01eeaa9cf76caabbd946f9bcd9248e93f313ace2810a91ad9f0594a7b572000601bb0187f168c5e122eccb22a4b314f4ad09c0c3068feb0395c117000501bb0139f71ec5220bcb07001a01bb01bc01000501bb01b502000bcf2a9309861fd6b98ca0fb1380d5bac6fd08d1e183abf306aaf1e8ecff02f0cb818ed101dd93b3ef9773ebd88fc934d3edefe71fcbf58ff10ac3fcaffb09aaeec5b708ab8dc4cb038ea4ecbd02e3d9ec9901eefcc18b6ccfef854791fc85249acfd713b3b98d0a94ed9305968bb172000601bb01b5bd68e9ed22f8cf22a4b314fbc909c3e7068feb0396cd17000601bb018b1ec5220bcf06001a01bb01b40102000010b102000bd12a9509861fdbf38da7a51383f8a1cae308d39fb296ad06abfdb5eea102f18abbb28f01ddb9bd9e8973ffd0eb9734dcf699b91fd1ada8ef0ac5e4b8a509acbc9fe908acc59fd5038ee9b5a302e4978ac701efa5d3956ce2c8db479e9bdb24a0edc913b6e4d30a96cd8d0596fdaf02dc8cbf0184cca368fbf322fed122a4b314ff9709c5b9068feb03979301d5e36ffd3a951ec5220bd10bb30a970983038101e701a5694d372321150f0b070503011310b0010201be001d0101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)
end

theorem rankEight1155Head1303component_01_closed : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1303,1,false⟩],1453,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  rankEight1155Head1303component_01Block101

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H4_R1_H1_R2_H2_R1.H2 := by
  change rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1303,1,false)] 1453 3 (10^21)
  exact box_closedBelow_iff_raw.mp rankEight1155Head1303component_01_closed
