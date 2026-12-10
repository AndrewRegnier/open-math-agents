import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
  private theorem rankEightThird11component_34Block0 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩],243,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 111 0x30302030203010308000e6001020100050e01010100810400056e01030500020302030508000530010203050003033edb88872691b8c32f96d3ed41a18ac14aa6a5eb05018c8f11c4030200892400111c01132c0101030081030306000109000f1001030100810400170101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block1 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨229,1,false⟩],265,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 319 0xed0d9f70103acbc1e8f030300890e000602a9010cdbf9970ee28e932fdba2dd30b2d4b11090f1bb0501abf713a51a0006320101def6db0154cd0dc3030300890c8baae6e52191bef5990483e3ccf72bd4c8fcb30ec6edd4910501fde717b72c0007580184f388eb39c9ccf70181d182f90291dfeefd02d9e7a4ff0501c5b414d51d000a7f010201008104000606010000000003032cacb59d42ceaea90ee491df2cb5e79b3b9ed1f90501a5e8138a200006260103030a81d496d528f287d4c903ab9c87c70dd0d7f1c312e3b5e6c10551cb0db1200006250117bfef89ff02f6e1ffdb07eacfd8d511d2ab8ac916c698e3c30501f4e31797030221000624010920010100810304000520011db0b8df01019bd312f0030300890e00070101050e010203060003030203060001030081030306000203008116001b0101000100
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block2 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨229,1,false⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block1 (.nil))
      14 145 0xa3c0164ffb3e764e6bfe301a7efc7cd02ae81d7a102f18adf8b051d8807b203020089030300000303000028000658010606010303060300054a0103b6e6d90bb0c7d105e29e8708b5beaf02e794e5054a910c99190006270102010005270106000db4b3d103d5d3b904bc919b06898cdf06efcac105458c0bf50302008900000303060002030203062a00180101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block3 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨227,1,false⟩],229,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 98 0xaa6d0810163fc0dbe03030b00074001060401090801060003030600020302030399f1ede502aab5a89903a785e9f701f2d785b302efa7c7910517d70794030200890303000000000101008100000303010300813e00270101050401030305000400
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block4 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨211,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 132 0xa85c7c90103988b1e84030300890e00066a01159e859d23ffd291078a81df0bfff0db2debb0890501a8f713d51a00062601030313bcebbafd13eae7a09113f2bbf0ff1481e592db1489b9e3c90553900de50302008924000d0101050e01020100050e0102030600010300810303060003030e00080d0103030303060500180101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block5 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨211,1,false⟩],253,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block4 (.nil))
      17 528 0x992fcb7014aff0cb409000602a1010303060002030203060001c3a193fb02e099b0c702faadb5a903aed5beed03c8e9c3cf0542b70bee2800080197010600030326d68ec11994c9e50cf284eb30bad3f724988efd0501bacd148c1e0006310104ab9d015be90e8c03030089149b9dc3a3029c9eaf8f15e2b5ebe10fe2e0e58523a8f8a1d7050293bb18b52b0006400177c8a68d01fcadebe127edb7af02bee0cecb6aa09a990501d69f15c4030200894fa092a710e6eba36ac0b68d2dd2bbe10f9bbecb050582df25a53a00062701020310e8d2d6f51a93e4c9e91bdafcf2a71ee9adc3a320b0c5ebe1050f889e40cc21000a029b010aa1d9cf8f0dbbbdab08b785a5850a86e2d4b903acf69c930576870ffd03020089209ecbc50106bab12aa403032d000c01e6010601e001139eb3d33cf3b0df1af1f88114a6baf52fdcb6c70501b3fb13f01a0006320101d0b2a70158c60df8030300892198a6fd991bb29dda9d29e580d4b318bf9988df26f1fc82f5050289d418932c00060186016ae0c4f703c8edd4b30293b2d6fd04f7f49c9103c2b99edb0501cecf15a6030200893f8384910104ebef24f12c0006100125b694b3010ec3cf3ff2030300890e00054801edcda69d0ab6f1e0b10bc38d94df0ddbc3fdbb0ee7dfb1e90571ed0fe7030200892fbcd9cb49ddfed74e8e9a9956eed19d5b9eecdf05069cfd29ea030200893f00080a0103030200150101000100
      (by decide) ⟨126, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block6 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨211,1,false⟩],229,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block5 (.nil))
      13 471 0x3030cdff2e1108bf085049ffbcb11e1eed705f5fa9d0557c10ccf1b0006200113d8e4932cdfa1cf06c8a1b11fedd3d52cc0ace7050286c315ee1a000641015bbda5019485d9019dbcb701b0a9f301b9e0d10512ba05e50302008916c5ebed8312fbd2bfef1d9ccdf7811196c5e9a51bb7c1a0b7050181970faa3b0006250112d4b6db8902c6ae8bcd12f78889830dc7dac3ef1df8b4c1a5050383c51ac71f00064a01039ff695870486b089830497b9dcad04b9cd838104cad6d6ab0502adb617b60302008902031ad39fbf950bb5fb9b894b9a9cf58703e7a9898343cbcae381050788a228c944000829010203248f98bdbf22b6cbd19b389ff5bf9521caa59b8937b3cf8983051598e746a221000a5d010684e2dbcd08849d83a1069fddd7ef02d6df818b729fd5d90501a68b11b10302008924c2c5af01098ad02e8003032e000601950113ccddf8bd059f8bd3d10df38cddbf098ec6d19b11e2c7db89053fcab579db030200892300060101060401052d010b350104eeeadb08db978709ad9eb90ad1ad9d0ba3b4cf055ed00dac0302008903030000002200050401060601030306000303060009f4f7b302b5fde703a6fd910588fbe505f9fb8f0550ba0cda030200890026000504010203060300120101000100
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block7 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨199,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 269 0x2db9bc99f02e48bbffb0294fadcb576d995a927c8b1e3053de80bd81c000625010601b90113e0c4e10183c51aa8fe8b13debdd72e86b89d0501b38f149f1900074b01031cd4eec1c11cc598b9e509c6fa95eb09c1ddbdf71cbadf89fd0558910e9a1f000625011680a494c322e7eeadaf07aae1b1c1299bd3b9e50ddec6bdf7050288b518cd1f000625010383dac8ed0595b5b1c104cfbcedcf03c3cbe5eb02fdd3a1f90501cdd415d90302008923000a5c010644010000000300054401020100050e0102030600010300810303060003032fe9e2f330c6ccbf0ff8cbd11097c4953184bdc7050195d813a0030200892c00081c01030303030600010700090a010201008104001b0101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_34Block8 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨199,1,false⟩],263,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block7 (.nil))
      14 636 0x2030203060002a89ca702fca2b30a80f1ad0a9cf3b103b4a6bb0546b80c9b1f000626010203060003031bd0c6d513f8c6c92f81d3c72cb9d3c30ee8c6c10501c5ed14d820000803c30114a5918df503c0e0fce91efde3afa70da3cf94a304b6c586e10561ad0ec11e000625010568011be7a1b6bb1f8ab18df525d0d0bce928f3e094a30502a48919921a000659010485a2cb917ee98df50389e3c3db0287d0afa70492cae58d0501e39516960302008951a9ffa70105a9c026b32c000801bb01398fd7a49918bdc9fd9d27f2bfe1b30894c3a9df17c9b98df5050ffcc242c21f000a760106ccf3f6bb0af6fec5870bd3aafce90d8c83ecad0de8b0a48f057d9610ba03020089030309c1edbd9d6cacfebfb10395f9e9df54e3cfa6bb7dcaba84e90506ec9c2bc5030200894700062d010addc2eccb0dc4a3b7d70ac3a9e49904c1b6bd9d01c0bce9df052ff5c6739a1f000e02ad010602a701328cd3f30101bee814bb0a000801e80113c4d1d1af0388dfe8cb12f1e2cde50db39280991d9c94e5b3055df20ead1e000625011be9ffc48d1ec7e0c1e109a3aac1af0a97f5c0cb20b0f6c099050299d718ee1f0006400164ec98c301ed91c1af21ceddc102b1a495e565e1b1f70501db8a15f70302008914a7c9c92b83b48d56edc8c336b1a9af629bbde5050591a025fe03023c00065d0118f8e1dcdb25c09fcca708a8a0c9c90cc08ac48d2deff3c1af050fb3e141e51f000a5d0108f1c2f9e10e949ad38502fb96a8cb09c6a1c3d70cebe7919d0578dc10a3030200892aa486cb0106cd852b8903030089000003030eeec1969112a498e4f504fa95dcdb13ff84cca706d581c48d052e9ba371fa030200895700080a01030302000f0101000100
      (by decide) ⟨131, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block9 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨199,1,false⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block8 (.nil))
      14 135 0xa350101eca9df0a95d1db04a1caa503b1f0c908b69ea30564ab0ddf1900083701056001075c010856014c8adead02ebc2d581029adec28f79969cab28b289b9051cb707c703020089030300000303002600050401020306000aadcc8f04b88eab0bf18aa501bdafb908f6abb3054fc20ce4030200890022000504010303060300160101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block10 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨199,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block9 (.nil))
      14 387 0x3030200081d0107a0e5ab0175870ebc030300890d000702f301070401060003030bdabde1015ce40cff0d000601ae0121a1b69f1bfa95bb1b88fad519a6c58918b5aaa3050296ae16c11a00063e0174868901b28acd62ca8377a0ef27e0a50513c805fb0302008919a4c1a2bf06b9ad829b1cf49bc6950cb1e79e890490cd8a83050188fc0fe5380006200113f0e7bd0be7ced106d0a2bf13a4ba9b0e8d8e8905039af41bac1a000657013f80db9301bbb882bf15809eb101f9d3d695539bf2870502bfcc188f030200894681f6950107bee629e3030300890000030301e1a0b4ab36b0b096b72aa5d091b912909087bd0685b082bf0516bcb248ae51000a770105a8caded103feefe7b505e2a8b29b09a999c7e70b8cd292cd0501b08d11f303020089030366b5d7f2b7178583bbf352e6c2b7bd38abd0fad1748d8ff69b0509d0de2faf030200894800062d0112dac19d8113f786c3a50d97d3f4ab14c5a996b70de5f6c7bd0543b5977daa0302008923000601010a0401030302000b0101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block11 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩],201,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block3 (.cons rankEightThird11component_34Block2 (.cons rankEightThird11component_34Block0 (.cons rankEightThird11component_34Block6 (.nil)))))
      26 89 0x3030200081b0105bec4ff016eb30e860303008903030f000510010528010601000801010d0a010a36010600020306000303020302030c00060601010100810400150101050401060601030305000303050700180101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block12 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨197,2,true⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      30 147 0x2b1acdf010196c310980a000e2001091e01f9f4e9010184df0fc5030300890d000604010001000604010b080103010007040102030600089c88ff06b4f79b09be909505c1aea908cac7a3055ead0ea51d0006300104bb9e91015aff0e91030300890000030303fef49309a0f19704ed88c906cddcf50299f4a70555b50dfd0302008900000203010300813600390101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block13 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨193,1,false⟩],285,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 101 0xcf28c9b0102faa21e8f03030089020f00050e01020306000103008103030600030313bfc4ed35daf7d91bd585a72788ebcb0d82f99905019aac13c60302008900002e00071a01030303060002030700081601010100090a01030100810400190101000100
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block14 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨193,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block13 (.nil))
      13 594 0x30337bbce911fe6d3fd12bec4db308a87cf22e1f8ad0501c4df14e41c0008018d011d999efec91bf9b6fb8d21df92a3c309a8bcfeaf0f8e98a6e50560e70eca1e0006250116e7e887db03e091e3a715d4e1a2c90fa7c4c18d219c9480af0502a2b719a01f0006420102c596d0d5018baea2c902c7ebe5c72eba8bc301eaf7cec10501e1f216a20302008914f8b1ff5ee3ffdb5788c0d547d1c2c93ff683c30505a5d726c93c0008019e0133adc895fd16819ef79139c9c9b1ff07ab8aa7db2af3b4e2c9050ff18742e71f000a02d90106d7b2fba708f1c9b6a306f4e3e38d02fb98bce17eb2e9cb057cbc10c30302008940f2d98d0106e7a72bde03032d0006420111aca0f7db012fd39573db0b000e02c7010502c101c394a0d97eaabedd02b2e2c3f301c6bfa39f02faf7a8b5053fde0bef1c00082601060003030b9cceb725d0a6b303deefbd32ea92b110f8dbbb0501b8d814c71e000801950109cda1bdc7048ee9e3c31bddbdd1ed01afcdf6c118fea1e4eb055af00eb61e000625011acefef4d511c7ff96c925cca8d1c722c9fe87c30bc3aa82c1050290d118fd1f00074a01d3e6e8fb68b491c702fc8fb8a90282fec5ed0496d9eccf0501d48616840302008902889db6daf1258ba0d4d55889e7c8fb01be86f5b1c701f185bca5ed0504fc932694430006270103031efbf8b0d304cd96ddff32e3d9baf115e1caf4d507a0c3d1c7050ef4b9428c0302230008360108cefb9ac90df9b1dd8d0cb8eabbc309b7dbf8af07f794d6e50574ec10ad03020089449298c30106b1f42ba2030300893000080a01030302000d0101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block15 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨193,1,false⟩],239,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block14 (.nil))
      20 433 0xac0f5fd0ac8d08107858deb0accbd830788faed0567ba0dfa03021b00062501054a0107460108400106ea93c50157fb0da50303008903030f000554010550010991e3cd0af6cff10b9ce1f70be986830c8f98890551fe0cfd1900075301052d01060002030203060002f8c5b90aedfb9109f898fb088cd4cf0796f2b90548d00cb321000626010203060003032bbacb932a99a6ff20e981f10e88b7d504d892c70501cc80158103022200067d011af69cd4b310c9a9b8df20bbe6fc911d8295f2f509d687a6a70564b10ede1e0006250112e4bc8d990886beaa9d14829284b302d7bfb8df0ed39392f50502ad9319c31f0006590109a5b4f702f48884b301d9e7e6fd04a9b9ac91038f998edb0501ea9d16c1030200891b9bc4910105bed826ff2c00085e0116a1d2dcaf2c9bf2a7cb2ff0a29ee53799828d993aedb284b30510bc8943c51f000a5e010ac6f99a9d06beb684b10cd7dce8df0baa9be1bb03e3b3f5e90501818810db030200891feddadf010787bb2c9b030300890000030310bbc4958d12cea8b6e112fc8ebcaf13d7dac7cb1485c0cd990531b49d74fe030200895800080a01030302001b0101000100
      (by decide) ⟨119, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_34Block16 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨193,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block15 (.nil))
      14 440 0xa03ca0105b3eacd03d7cccd04ff96ab07cea9e708f5f3c50578d90ed8030200891d00070397010504010603990105c0bab304e593df07c187910cf8edf50fd4e1a7055fd50d991900062001108080f921b7cf9d05aad5d32a93b6af0e86bce505029f8116ed1a00063f01018abdbf019ef99b68a19501a9978972bf83051496068703020089158bd2a4b9439fb2bd1af2cf9093148593bfbf10ceb5d79505018d9d1084390006490107cfbfb4bd129c9cbfd102c59591bf0689b4959b19a4dac789053cc30abf030200892cc4aeffab138b81edb702dedaddcab906aeaba4bd02d1fe8781bf0503a7d81be24300085a0101bf87d38502bba8bab901f59fbbd7698dbe932384bfb10502c9c418be0302008936e1de930107dccd2ab52b00085e012997e4abad34a9f9ee810ddda1b98f39f384cfab13a6ac9ab9051795e849bc1f000a5e010af3f8c5b70381d294f30bb1c4c0bd04f0d49bd101d09c899b0501b5ca129703020089318fe8bd0109f788308c030300890000030306cbe8e28708cd978a8308f889bbad09cdee9e8109f8e0cfab0545c1b87fa10302008958000601010c040100000303030306000303060b00100101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block17 : (⟨[⟨3,6,false⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨31,1,true⟩,⟨193,1,false⟩,⟨199,1,false⟩],201,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      21 415 0x3894d90118a106c00303008910ef91ea9b03c3c5c7e716f2e4fe8909e886dacd03a2d7c8ef0501a9e711992b0008460108f78687e7159597dee302fd8282cd1ba4a0caa1098c8aee8b054cf40ba103020089389786d101909eafb512dd829b308a8fe701caf8cacd05049ab21de5030200894200084c010203030300001bb70800050f011bb60402000000001ab10a000508011ab00402000002030303070003030b01ff040480028905f702b001e0130d01e002a10c2300050101090c01f50401030006240102030bdb0401000003030303020302bca6d6810175ab0f950303008902031e001a0101064b011d92ffbd2ee8a6d159e6dabf37d2fa9b62d1ae890509e8a02dc01a00086e012b9087feb723e986a3f336eab3ffbd2095c5b6d13396f3929b051db8e24ee81f000a6f0109a4edf7b5018bdecca909eb8b97e7078db0dee305dec3c2a10501e6de13c0030200893e9a85f335ad939f5382d3d130f6d9f54ecc9aa7050ccf9833cc3d0006280103030a9d9afba50d86b3fbd910f280deb704ace6d3f30898b3b6d10558aaa80188c2030200892600050101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block18 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨193,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block16 (.cons rankEightThird11component_34Block17 (.nil)))
      15 506 0x698d5c10101b8b410f7030300890e0007640107040106000303030306a4bdfbe901dbb690c7ad0180c2cee9a302c5fef9ed8f01eb8bb88f85056ab80e9428000a24010eeaf3db0c91ae871ff496891f80feed0aaaffcf0502d38118c2030200891e000803a1010c039d0108d38c8505f9adb90dabead70cb8cb930492eeb1056ac90ddf19000801a1011efaa2930102c5bb17e70a000801c7014986c0cdd91fa7adfcdd38c288f5f30ab7e4d49f23d2bfcdb50516f006a81e000624010adfc4dbef57a4c98b03cac1c9a509b0fbc9d90ca498c9f30501a09310da1e00064501148b97a58b0481e8e29706d987e1d90c87c5e0dd0edee4e09f0544d10a1d0005210101d8b6bbcd01fcfbe7a1489293ef028f9ebd8b5ab4e9d90503e0b91cf70302008921000561010301f2bbd18301afd1abef50e99b8103899fb9a502aab7a8b70502f5d719c11f000637016ba199a50108e1872c9803030c00066d01299fe0999b11d6e08ae70ddff5b38905f2a083cd01fbb5abef051aa3954cc51f000a6e0102eaa29ba105e798f6c504c285958b01f7ddd29752c9f0dd0501cdf412f80302008951d8bae758b383e33aafe78d5be0a8a13ddd8bcb050ba1ad328e3c00062801030303e6b99bd10aa5e5c0b501a293899b03b7a1eae70ed08383cd054ee9bf0184ca0302008926000601010a0401030302000b0101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block19 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩],181,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block18 (.cons rankEightThird11component_34Block11 (.cons rankEightThird11component_34Block10 (.cons rankEightThird11component_34Block12 (.nil)))))
      19 431 0xc0a010a3a010189ccc7ad01c3828a812deeed8f01dfdcebab4ac9ceb905389d09d00302008920000f039b010704010500030306a8b6930ea1a1bf0cf1d7b10a92c39508e2f98705699b0dc51d000801a2011b8ee3b924f08fbd26c0ac9329e0e5bf2bb182950502bbd3171900073d010192a19f56abfb30e0b5018b99a965cde3051698069b0302008951e0b8d910ba8bb3dd1ba092f318aea0f19f088fb5d0b505019ba910b9370006430104a496f3dd01eaf7c3f117c493d19f4ea7ebfb16a7c3f9a90542c80ae203020089019caea28b1afadb9701ef84d0d966b8ebdd2292f99f0503d1fb1cbe3d00085e01020303989284a501aef5b8d901888681b73aa792f313b7dbd10502eab519901f0006370133c0eaf30108bfa02bc20a00085d010ed4b2a6cd3bf480fea119dede8cef13fc80aa8b30aec5b8d90519bde14bb11f000a5e0101ebb78b9708d78cebd34ebd83dd06c9e5d3f109c7b9fbfb0501c7d912d30302008935a5c49d010af5f231ac03030089000003030b8ed1b3e713d3defae30ad3d9a6cd0dc088bea104c082ea8b054cb9a40182c80302008958000601010a040103030200130101000100
      (by decide) ⟨90, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block20 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨173,2,true⟩],229,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 161 0x5b9b1f10101ac9011d9030300890e00060401000003030303060001010081030d000b0801030100060401065501faafd3017aac10a208000659010488aad506a6dff90481fbc307b5facb059196950575ff108c03021b00063a01060006d7bce30483dc87029d94a106e3d2dd04fd8af7056ee10ff6030200890000020306000203030302ddbaf9015cc80f920303008900000303010300813e003b0101000100
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block21 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨167,2,true⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      33 159 0x3030200055501010081030400050a0108080103010006040105610105dad9bb010183a510ed03030c0006210102ffa1f105c4aaa505fac18306e6eebf079d859d057ecf10d619000828010303060001ece8a2c901aafc858d4ef88bc3018a85f6af2e81fce50527cf09c203020089030300000000020306000203030304e7db850163aa0fd7030300890000030343000606010103008104003d0101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block22 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨167,1,false⟩],169,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block21 (.nil))
      23 254 0x198a5e8e5c55e84d48bb901b981af8c9701a5cbd2ee9337999bcfb10526d107ac030200892500120601055b01032fc79af3018b83f49f7ecbd9d165dba4b559a389e7054afe0bc4030200890000000023000c6a0101eea3f18895018bb2d5c8c901a6b3d1cec701dcb5c9dac301f7b6c5e0c1051ae606ba2300086e0103d9d4930101eadd13d50a000c6e01059889e101b4f0ad03cfb1c302aea98704c8ea9d0545e90b8303021b000a49010641010303060001d3b1dad8a501eefcdce99946bb9e9db74fd49ef8b30281aede9f910511c505cd030200890303060002d9d39d0101b8db12ab030300890303000003034100250101050401030305000400
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block23 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨163,1,false⟩],333,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 81 0x30318b5c8df1afcd29b1bb393e51ca096f91cd6d8c305019b8714c0030200890000030324000d01010c040105180103030200061a010203060001010600060c0103030600010400810800230101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_34Block24 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨163,1,false⟩],285,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block23 (.nil))
      19 481 0x397ccf99b01aed7eae70297ca8d893a9da3cd01a38fc5ef053ffe0c1c000701ff01020100051801020306000ea3ebc1010385f61ef00303008903030615000502bb016ffee98cb72fffbfa9f35d9fa68fbd0fffeab8d13d9fd19e9b0501b6e015a303020089230006028a010ee2dc849706aaa7b8d304f69ed6dd028e8d92f15a84b0fb0559f60ef61d000625010dbfcdf4c51785c3f1f91faca4fc9707d796d0d30ffdf7daf105028de319ec1f000647013ac3f78b72f1bc9713c1a7d903c9afbedd02e9ffaa9f0501d1e916e503020089028caed8a5a148f58884c559ba9db78b7ac4c89c97018b89ddcedd0504f5bd27bd41000801a70110c0a9afe324b1c1ddcf05c08de5a12eaa8df4c50fb8d9fc97050ee0b744b11f000a4c0104db9dcdf90282c3c5fd0ac299dcd35696c1ff0995ecd8d50573cf10f5030200891d92adc2cf2d9dd9a5eb09dbb9ebc501a7efe3b7f90184adc3fdd30506a9aa2ce24200087e01060601000000000303030306000203099e9dbd1ca489b128f592ff09b6d8bb1687e2890501a2c714d82600062601030322a6c5f3fd23bd9aad910bb7c1fbff2488c4c9db0c82ec98c9054ffe0ec120000624010ea28bbbf7068ece87b304e0d993fd0284efad9156fab9db0501effb1991030200892200210101000100
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block25 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨163,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block24 (.nil))
      13 676 0x30307c4d0bd014dd30d870b0008029f0171d0f0d4835b90e49eef57b0e296814ff0de84a54c90dbfbb70501e8fa16ce1f000801c10141a7f10110b005ff030300890ebec6dae301ee88c0cf0efd9fe2a10ae2b5d9c517f1ccfb970572d00fee2a0006250105938fd4a916caa491ed01dbdac6e31fa5eeb0cf0ab7a4e5c50502d7f21bbc1f00074301dbc68fe703baa9c6e30491c5dacd0193b8c2a101ead4d68b05028bbc189d030200893f8f8fb53dafe4a93d8ac7e73cc08ee33c9af2a10506a2b429fc3c000801b20115b6b78e9f01eda2bcfb079292afb511dbf294a91780e286e30512e79e48d91f000a5e0107c1ee99ed08a7fd92c10ab6bab0cf02e2d4b0eb04f191cef9050193b011fe0302008931a9f0cf010887d62fcb2d00086a0104a1e68add0e84eef6f101b5f7ae9f0ab0aadcfb0eedc4b4a90538b5db7df41f000e02e5010602e10105e7a5ab0683e8870688c8c1069289b50696e9ef054bbb0cf519000801a30106000303109ac8f90101dad716af0303100006018d010d90b2decd0a88f6dea104b090f4ef188bec9a8b12b386b0d9056bcd0fd81e0006250107befbdbe718838982e30ed1da9ecd20a58fd6a116f3e0f28b0502c2e81b971f0006420102bca4f28936aa9ecd02a6f9a68301cfd0b4ef03c09fbca50501fb8917fc03020089588cc69b14cc93e76db9f2892ef49ecd0fd1b4ef0505f19d29c33c00086e012da1bc82d113b2f593b52097fad69b06bbd1dbe713a0d79ecd0511d3d947f5030200892300077001facffae303b7889ccf01a8effea1099e8999c5078ff0fb9705018aac11e5030200892fcbe2f521df97a94e939da749c4aee318c1baa10507c8b82f8a3c00062701030309bed1a7f310a3c1ba9f0ec7d1a2d10b8ff0f3b509b480dbe70534fb8d7cc9030200892500080a01030302000d0101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block26 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨163,1,false⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block25 (.nil))
      19 493 0x3030200085201069a8ed309dceab705aee6e906c585b5029781e70568930eba03021b000e4c0104efb7bb03c8e8ef01cfe7e9088d9db506949caf05618a0e8f03021b000523010504010301000506010819010a978b870155ff0dbf03030089030300100005040102030600030302fafd9b0690dee706d4af8907dbcfcd089f9fef0550c20d991f0006200110f0d3d114c2beb51590909b16abb3e716f985cd0501f1c716ee1a000741019b98c701a68ac301a7f2ed01abc3c101adabeb0510fd0687030200890bf6af8bf109aef189d503fce583fb16fdd798c711cbcb92ed0576ee10843a0006210101e1c9e3d360d6bcff4b98cbf1209ce9d50adef8c70502e4ca1be303021d00053301d1eedbdd03fee8cbf10486a7c99f0495a5c3fb049ce4c1a9050295ab181d0005350142eeb3fb0106c0822ab7030300890000030312bf80b9c51df4cdaaf9069580939709fc99e3d325c380cbf10513c08849bf31000a7701069cb2fcff0180e09edb09e9b5e9d5049af2bfc901b3d0eac3050198e912970302008903031099e2eaf92992cbe2fd2da6dda1d335cf809eff39e391ddd50508addf308e030200894800062d0101a29eeccf0aa7f2c0eb068fbad9c50eeadcaaf90ad2a4c3d3053ac0997fa60302008923000c1801030302000c010106080103030200050101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block27 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨163,1,false⟩],229,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block26 (.nil))
      11 438 0x303058cd0f106a5f6d506bfbcfb06f2c9c7078c8fed0564ad0eae1b000a01db013fc6d3d30dc4dcbf558ee8f124bd9ad50c94b3c70502c8c718ef1a000a01e0010181eee10117f106cc0303008917e7d5e1b306cdc3f5df10aad3ef910acccdf5f514a9ddefa70501a79c11b92c00065a01148ec29ddf19bcf2fabb06da9689f51c948ba8e909b1aeb8a30547d50bb5030200895ef6e1f50103f5d51e9c03032e00064f01020302c690a1f701cdc685b3039fd6b5fd02f7bdd7917d94c7db050386971ad3200006270103030cdb81e5e531b69b9099049eaba1f743e3e7e5b316cbf7f791050992c72e9421000a770125e4fff1af17c387b0cb1dd991a5e52a85a59099309baf85b3051bb7d54ff91f000a780106e194d19d05daa1cfb102a0b1c5df0596e88ebb01dcf884e90501d78013e4030200890303149bf7d4cb5e95d98dd756c5cb989947a5afad9d3fd5a1b7df050be18034ab030200894800062e01079fdfb48d0ceffbf1e10de880d1af0fd88a90cb10d08ef0990552a781018abd0302008924000601010604010a1f01081d0106cae7e7017abf0f97030300890d0006040100010005040103030603000a0101000100
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block28 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨163,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block27 (.nil))
      15 412 0x30309cefedb0161e20efa0b000812011bedd2d10102bfbc19f40a0008670168ec8701188806ef0303008901aec2c48503f3ae87b93a9696d710e3e19d930daac9acb10501a8bc12962a00086201128cf4efb907e0fb9dbd0f8cafa59302cafeb4bf09f6b2bc950548990bf30302008901f19c8d930103f9b51fbd03032f000856010203020302fddfdee1029cef8485028cdc9fcb01ecb6d6d701dca3f29d0503aeef1be10302250008018d015ee1fafca312d08c8c8f1fcba8fee139c1e2e48546bcffd6d7050a8ccd308b030200892300080199011b93e2d4e912fbd6a4ad1a93b29ca328c2ea8c8f2fdac68485051f8e9353a51f000c6a0101c288ceab01f8ec90b706c5ea9fb906d88bb5bd029daebcbf0501efc114ce03020089559080b9010d8cc836c30303008931000637010203058e92e9febb12afa1c4ed870b928abbd4e918ffe8f2a4ad11e2d1e98c8f055daaba0190a2030200892b000a53010e36010834010281f7d19901ddc7d09d01aca9beb349ed9adf18cf88f5052fd1099d0302008920000a040100010005040103030603000c0101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block29 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨163,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block28 (.nil))
      18 423 0x39d89a903ffda850592a5b301aac8d702bd94850548e40ad1030200891d000b03aa01070401060003030b91ecc308acd5af07f191c106fa89e506bec5f70561840fb31d00083a0117d094a50102b6fe1ad70a000a02c5013a85fab18f2eeedd87ab13acd3bb8529a38eb2b90de184e6930517d107891e0008270111d994d7e90debecf3ad14c09afda30bf599818f12c9c78b850501a6d612db1f0008450116e1fbc3ad09e0ebe6811091dcc18f03a0a3f7ab09d194d2b90549880ca00302008942c2c7bb028cea8a87169697e959ce83ad7ba9f98f0503ffb820b53d000a2b010203020301a0dafcf57e89c7e902c0bfd4a702b4f9eda366fdf9e10503a0e71ccb21000a4d014be4b6df658ff7bb19a1bcf571e5d7e925f79da30509e2b631c203021c000862010cc6c6e49d2a82e886b115a4a8f6df1f8dded7bb0aaf9fc7e9051ee3cf55e2030200892300095101e4ebba870488b0c28306fafef3ad049a938681078ce1b7ab0501ef99159c0302008921b9c2ed010d8ab23892030300893000061c0105fecd97bb0162faec0194c60303008910000801010a040103030200070101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block30 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨163,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block29 (.nil))
      21 423 0x160a01060401060003030aefe2c1015ece0fd20d000802f0010b96a5ff1cbd8ecb19eae0b514c6848911f3d5f30502b2841b8b03021c000802ce010ed28ba8e91bcd9ac0ad1de1dd84a3228ae28c8f249fa4d0850517ab07971e0008270112ca8085df04f6d086bb0da39acdf508dcdff8e91189aac0a30501a4c213801f0008460105ac83c2bb1487f981870a89ca80e90efdc6c0ad04ff97c08f05498e0cb80302008944cba19d45b9afb116eeb5df01d288aabb01a3bdb0e90503ffe320f5030200894200070182010302035ad38db35eaac5df02a191af9102a2aec1f560e4eba70503a3dd1d831f000c2b0132fc86889941e8f8b19d10fed7adb3499fb1c5df18b590c1f50509eb9932a40302008923000801920108d890f8cb03dcd0b3d7258ca8a899019ef0919d22cec885df051e9bf1578b1f000c630102f7a0ebb10796edd39506c0cac6bb059484ad8704bde1a0ad0501ece715c60302008950bd94bb010cf9d53981030300893100063001108592c9e101fedebb8510df91d8cb0c87d5d3d709dbf7d19d0563aeb70196ec0302008924000801010a0401030302000d0101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block31 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩],165,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block22 (.cons rankEightThird11component_34Block19 (.cons rankEightThird11component_34Block20 (.nil))))
      23 155 0xb06010701840103d289e905c4fa8104f6cf8b03d9f99f038bcea90501f1c713a403021c000a3f01018be694b8fd63f493bdd12eccdc92ff01dbf8b8c29b01a6d18197c90518fc069d030200890303060004d489eb0101dadd12fe33000c150102e0dcd50141880ad2030300890d000a040100010005340106000101008103030609001e01010504010606010303050003030507000c0101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_34Block32 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨157,1,false⟩],333,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 166 0x3031af39ba90bc3d4ed1bc2ebeb03ebf1cf13eb88cd0501a0fe14f21c00062601030316f9dfbed11e9bcac7b507d39fea9b21ecc08be70ba495aecd054f9b0ed320000625011ab3cee7f311a488ba9f16dcb4c2d121cd8cd3b52785b8dbe70501edd319b00302008923000701010630010c04010726010dc5d5d3010189c31482030300890e00060c01020100050c01050101050401030306000103008108002d0101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block33 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨157,1,false⟩],285,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block32 (.nil))
      19 289 0x2e7a484a50290d3c6d902829bbcb701e5aba7f301d6f39dd10542b60ccf1e00062d01020100092d0102cfc1adcd01d2d0c2a103a7e093ef02fe8ff08b7faffad90539ea0bf21d00073201050601020306000303030306000203169fbcd311ac96ef2bef85d12a9df9850e89fdd70501a8e2158a2600074b01031dcabf9ac316d7f3e3af219bb9abc1139ece87e51de293cff70553850ee41f0006250120da94dbc925babdde8d269fef9ec327ead29faf28d083dfe50501f99119ce1f00064b0103efae9cc71dac9ec302fac89eed03b4d5dfc10191c79feb0501c1e216cb030200897095c8d5d501e28fc0dbc9018da096bcc7029b8cbcdec301c69d92bfc10504c5a8278f030200894900061001020100810000000003030a00190101000100
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block34 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨157,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block33 (.nil))
      12 374 0x383ece10380c7d108fc998308fb8cd302feaef1054eac0d9419000601a601000003030600030306929cb10589fa95028689bb0d8daa870a89b9ad054bd60d94210006360128c9f4a70101e38416e60a000801f3010fbcf18bf306d0f9ce9f0f92ebfad1029afdefb50adcf09be7056fdb0ffe1e0006250118ddc4f3d914cffbfadd089f96fbf312c997be9f0698b2bfb50502cf931bd91f00064a0102fccfb6b7038deffbf37eefe7bd0184cffed10399b0aa9b050284d618b60302008903032991b983a526e88ea3d93f91fba6b76fe5d5abf301888fc2aed105068e822aa70302008948000601890110f888a9ef2ac7eedb8b168fb4e3a51ed4d6f3d90a9c9cfbf30512aa8749a4030200892300075e01a2e9e2dd01b3bfcef1018bcdf69f3beac4fb13f8eca905018fd11290030200891b9defdf0107edba2ffc0303008900000303039bb2edcd08b7e3b1a1018990f9ef02e7f6bb8b0bf5aeb3d90536fe967ef6030200895500080a0103030200090101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block35 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨157,1,false⟩],271,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block34 (.nil))
      11 708 0x30302c3b3d10153cc0db90b000604d40129f08bef2bc5df8b0dfad9a52cb0c8d90ee5c2f30501fae417a51a00070386018996f952e2fd65d7d3018bc0ff019eb5d50511d0069603020089109be390cf0b86b584eb0efcb9d5c516e8c2f6f91adec7c7d3057bb310ab380006200109a391ed0be0bec10c95b0cf0cff94eb0db486f90502f29a1c1900070287010489c8c6e302f5b5b0cf01adedc2a102ababe5c563e3f79705029ff818fb0302008959d6c4a959f5a9ed1df296e31dfcb8cf5a89edc50506dfe82b9e3c00086e0118cf90fcfb26e5b8b5c72993e9d4a92df0cc91ed309efdb0cf05149fba4af11f000a6f010791a4bec10387b49ae5068ea1a4eb0182bc88f70489a992fd05019ed412c30302008935c5b1c74caaedc350918ced57ddcbc15bc3eaeb0508d6cf318303023f000602a50106b2c7c6f10c93b6f0d507cfc5fcfb0f83eec5c70abffdd1ed053cdeaf0181da030222001002ef010502cd018ea5bf03d3de9b0feff59506e6e98902a2a3830550cf0da618000620010dacc09d0ca1b6a922fcbd8f22ce8f930bc4dab10501f1ee17851a00062f010196c0cf011180068d03030089188784dd10ebe6d0f10882ac9f1995d6b6fb08b1f292a905778110942900064c011ef1acf2f11bfacbacd515dfacb0fb09a8eeb9c7038dcfbded0533800aca0302008903c1bbfe94970297cfb398d30195e9aa86dd03f39583d2f102f1aefac0fb0502e5841bff4600085a0102baeaffd902a08ff6dd68f8fff30292e2b29f5bcbbbb5050295d818d80302008934c89a9f0106c18a2ae12b00085e012fff98bda10dc187acc50fffddbf8b14fd89e49717bbdff6dd0513c39e4a8903022100084b0104e9d4fad308cdf687ff099ed0f4f10ac086ced50b90e1bbc70501998112a90302008924f786f10108af8c30be2d0006140103030e99948497013ac9da0180a503030089120006010106040103030200070101000100
      (by decide) ⟨135, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block36 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨157,1,false⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block35 (.nil))
      18 169 0x30302000901820182eabfbf0196b8a49b01b2bcaa9501eac4b6890286c8bc83052ab208f7030200892100080401074c0107480108420108a8aee9016c900ede03030b000e5c0103d5ccf102fffa8104c6e9b707d4c8a3099bb7d90564e50eb2190007330105040103010005060108290105d6b0e90a9ff49901f290a307889fff09d3a7ed0559a40ddf0302008903030020000504010203060004000e1001030302000d0101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block37 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨157,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block36 (.nil))
      16 455 0x3030200091e01b3f5e5010194af10a5030300890d000703c40107040106000303029491cf08eca5eb09fafec50c98aff90da788d30562f60ed01d0008220122f1fb8d19e3a5d124f185df159bfaf320a9db810502bff019ab1a000840017884cb0184c7d757aa99018ae99d5dcbdf0517fd06dc1600054801f3f29c8d07e086a5e151a689af0ad690aacb03c7b08e990501a7ec11e31d000847010eb89a8de10a9fdeaf850ea4cae4cb16aea3cfd71ab390859d0548c40bd10302008901c9d9f8a701cecda9a301fe93988d44ef8de174b4fccb0503fbe11ee53f000a6f01020338dc95c918a7c08d02bad29cc3088d95af02aab7f1e50503958c1b931e0006200143ea88db3fb298a73ed3c5c93d96a08d3cb7cdaf0509bfa52f841a000627010303039e85e2912bdff0e0f52283bba0db0ecad0a0a704ee9ae08d051cbdef51bb21000a750163b0bda32acbd18f06c99cd5e10e999b8506acea9fd70501df9b149403020089030310a6fe84f569ebb6bde952a8f1bea723a3e7bfa30be1a2bfe1050c9ac235aa030200894500062e01099cb5a6b303f9f2a2df0e86ee829101a8d0e0f50bb5ccc0a70555b9cf018d8d0302008924000601010a0401030302000b0101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block38 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨157,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block37 (.nil))
      17 389 0x3030bcab6e50160ef0f9f0b000812010fc9fbaf0102bdc11ab30a000a02c20140b6a0d8ad48c2bcbf812fd5fbac8f4cc8cab2ab33dc899fb90517a806ff1e00092701eaf782bb0bf296e9870bde86e4e90bb5e6dcad0ba1d6d88f0501a6f712c21e000846010c90ec91870cd7bbf58315c0eeb0ad0cfae3e78115e496a2ab05499b0c8f0302008901b9d8a7b127c3cb953df2e2bb6ad19187018180a8ad050480bd20893e000a750102030282bc95df34ae92bb01deb9f1f50199dff0e902c3ebd0a3050398901ca5200008220172cdd99d75e1cfb14e9fb5df77abcabb4fe9b0e90509fb9730ff03021c0008610125f8d9c3d71eb0f5e6932dccacc19d1acd83f7b129e8bad2bb051e91c754ef1f000c690107b9ab9503e283c38905ebaba18701a0d6c18303a9fe9f810501ec96141d00053f013ffdafc7010cf59e37c7030300890e0006390102030cfda8db8b851593928ff2b90db5cdfbc3d7199e86eaa69311c0c2d5f7b10560f3810192ff030200892b000a01010a040103030200050101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block39 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨157,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block38 (.nil))
      17 406 0x593b8c103868c8103d6cbd704f7cb8305c88ad90501e2d912e3030200891e0007038e010704010600030305f388fd09b5a6910a80aaff0b96b4db0be1b9c9055dc90fd91d000845010bb1b4fb0102b4931b970a000801b701498fad0116d90707000502890114e9c6e8d702f2cfaf930dfcf3e09d0f84a88ab10581b883bb05019eef13881f0008490116e1d0879310e8b7debf0fe9c982b10debebca950cecfcee870548820cbe0302008901c288f28501f3b1b5b901fbcdc0d7028c85d7930294a1e2b10503f89321830302008945000766010302a89dd1cb02a4a390d762df9b9961b6b09d02a1d1badf05039cfe1d901e00083b0146e0a89d0109d6fc32ba0a000a62011c87eedea3219acb968f09ada4f4e10b88eeb28524d1de90d7051eb6d057b21f000c630102fdebf5b903d0e6cbbd03ded0af9303faa3f6bf04888dda950501e8f015cf030200891afef593010cde94399a0303008931000630010eb5d4fae90d9ebb92ad0aa5f58ea304b4e9868f01bca382850562aac10197ae0302008924000801010a040103030200070101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_34Block40 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨157,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block39 (.nil))
      21 377 0x160a01060401060003030897bbff015ac80ff80d000812010e8af0ad0102a6d81bcd0a000802a9015ed2bb0116aa07a8030300890df3aea5e111d3e68f850bbabfb6cb13c48283d70daadbab9d05019cab13ae2b0008480115e3b0a7851783ebfeb90f9fedd7d717d489ea930ff08bc3b105469a0cd6030200891e91a9a301d597a58f01c4fafde101a4c2af850194a687d70503ebb821c50302008944000777010301e1c6f88d2b9ba5e101c7f49daf018b90accb02a7e9a49905039da11dca1f0008220142e4e0a772b781a366acd08d4e97ede1428dbccb0509e0ff339d03021c000862010e8ab398f51493f7d3e91595c388a71798d9f1a3189aa5a5e1051df8bd58de1f000c6301029fc5e58f039fad9fab03b4d3e98503dfa0fcb903f4c7c6930501e5b415fa03020089418dc1c5010cc5ed3a8b0303008931000630010accf48adf0bccffabbb03c4a6d8f503eeffe3e90ca2b1c1a3055e8f8f0199d9030200892400060101080601060401030302000d0101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block41 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨157,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block40 (.nil))
      16 343 0x3030ffe9a9b16a4c2a70eaabe9919b7d6ad11bdd29f0501fac41e8403021e000801810103fada95eb01d994adf701a8f3b1f948b1b9fd1890bdff050187d115891d000827010c9fc7d1c110e9f8d9e5048ac2c5eb138f919df706afdb89fd0503adba24bf1f00085c0101f999cdcf10b6c5eb5388c4c501d8acc1f9029afec0d30502e9a92097030200891bb5d9f90108bbfc37df2b000a620125a5a2bac70ffdd7f4c32db0c4e8ed05a9f2d1c122dcdfc5eb051adbd160c71f000c630102e3dda1e50586accc9905b6e4bdf70697d4a1b306c88c93910501cbc417f20302008951d69db7010b90de3f9b0303008931000630010babb9afd50bf5c1cdc903e3e8bac703fcc0c4c30ca6f1e1c105589ec101a79f0302008924000a5d010e1b0102fccf970157c70ce40900152301061f01fc95c70155f30cab0303008903030000100008040100010005040103030603000c0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block42 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨151,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 101 0x8060103030603000b480132ea83c51e8ebaf937e88d9730f49fd310a6dff105018efe14b403021c00081a01020100051a0139b6878d010186ec148b030300890e00091001050c010303020006140103030600010300810000010700810e002f0101000100
      (by decide) ⟨169, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block43 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨151,1,false⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block42 (.nil))
      14 551 0x30303030600020316f8d99d0101afbc15bf030314000601910115e6f0c1810e94a9e7a507a2a5c0ab1b97f082b714a5ebdbbd0556ac0f891e000625011cc2f0a38306cb85c5ef09c0fae1810face597a512a2dab2b7050283841a8e1f000646012efbe2ad6c90e1810fd3f68f03bedca0ab02e29fb5b90501c9bc1784030200896cafc8a78701f7b2838301f3ecbfa2ad68c0e4a18122eaf6e0ab0504dcb527f240000801a20122d5f7f5950888c6e9892ba0cda78712c4eaa3830696f8e181050e95a0458c1f000a4d0105c6cce5ef0691bce78b01eceef7a506b6f4e7d90292a6f7f3056f81118c030200897bddf1df8901bfc0c6a7cd299fa5f58301e1b1f0cbef4b90d099a50506898d2d9d43000e0297010602910125f1a89b279882c70cd0b8890d8880ed2887948f0501a7b115a61a00080197011a8dbe96db0b9888aea708d9ea87c903ddadba8d019f8f93af0552ae0ef81e000625011d9dffdc9123bead82f524c3df9edb26cec3d6a727d3f5f28d0501f78b19f01f00064c0101cede9cff0498c89edb0295fb89d50383f3dfc90181a6cac30501c09716e91f00055301bea0e9d6fd01d9bec3ac910292f2e1fcff48bfc18edb0181f3dfdfc90504c0c627c4220006520103030200075001e6a2baf50d8da2ede901a28bbea704af8bcfa305f5cbd7e10569f210f80302008901c8d1e1f4b3799de383df01e7adaafa9101ccf1aba9f544a5e3e3a70505e5a32ce9030200894700080a01030302000f0101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block44 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨151,1,false⟩],285,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block43 (.nil))
      15 397 0x298c2c3f701eab287b35dc0ebfd01d3a9e99146b8cddb0545880cef1c00062d01020100052d010203060027b6b1af0191bfd8cb01a396c9e501c6c4ac9901d89b9db3053c900c90210008260106000303108fe38323abaaef26c5a1c12cf98ee5309385b70501c5a3168d1e000801950109e3e0b8a308dfa5a08f03a1a092e11894f9b08512d6f4a2d70561890fc01e0006250112d28e88e91da8cca8ad12d3edd8a322d3ebb88f17ff8ce8850502a39b1aed1f00064a015f88a3a702a2b7d8a303a48ce18d60e7f2e101e2bcfbcb0501e2c017d7030200890187c1f4d9f56496cfe8e9018fb3c1e3a701e5eda5d8a302918a97d2e10505a7c0298203024600065d0126bebdbddf02f4c19abb2cc3b9e9f520d5bb88e91adebbd8a3050ff6c047861f000a5d010ab898c0ad0bcaaf97810be2ddd08f0c93bac2ab0cabe8fbb9057ce711ca0302008911e6a58f0106e9d22ec103030089000003030fc1fdf99d0fda818fb10aba80bddf0fe682dabb0ac68288e9052fe3c27b88030200895700080a0103030200110101000100
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block45 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨151,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block44 (.nil))
      11 401 0x18acdd7c502c1fb8cf902a3a0f59701e5ecc5d301c792adf1051b9307df03020089030324000802f201060003030f9ec3fb06c3f8c71087b1a90296d2ed0bda8bcf054ed70db51d0007460189c3f120ccffd505adebfb28eeddc70dcfc9ed0501ec87179f190008018d0117dbe4f89112b3aaeef511c1f6c2db0fdf8deaa70eedd9be8d05749310a71e0006240110ffa688b307a4a2ccdf05d58cd89102b6e0eef567cafaa70502dcbb1c9f1e00064301029ed8a2fd01c692d89103beeee0ff03a1acf2db018b8efbc905028f8318f41f00056e01eca0f773a7f8b36784bafd4ebdc091429a82db0506ad8b2b921900086e011ccfe6bae52e9da6999919b1f4e8f71fa18a88b30ab5d8d891051387a34adc1f000a6f0107c59a9cdf01cffae5bb0a81d5bef504a5a4d1e901b78c9ba3050195ab12be03020089448a9f99459bf8dd54fdb1b31789a89f26eae0f5050895b330f53d0006280103030985b5b0af03f084cbcb0dc9e9bae501a5ac99990aff9188b3053995eb0181b603020089260006010106040103030200070101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block46 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨151,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block45 (.nil))
      11 399 0x30302e8b9d50ab5bfc906a7f4c70e9c82c30a8eb7c10553e90dc803021d00050183010324db9898ff0fddf88adb0c9eb2ddd5059fa883c901dfe2d6c30501fbbc17bf20000801a701020310cc8bfde93fe282f1ad05c483ffa357acfeab8f1d8effb9850511d6069d20000624011aadcce0df13adeb99bb1bccc6faf50fedfab5e9188cd697a3057bde10bd1e00065b0106f68de90102f39c1cc603030089000003a3ecccb303dad8a0df018bf9c49103f68e8af501a7afaea70502a0dd19962f000676016decb6a59943bab5e29d5495aeccb375cba0a0df0186a6998af50506e2972bcd20000a7501119d99afcb14fbf6a6d725b8ade59916eba4e29d27a7dca0df0514a6c54bc31f000a76010199ffe4b141fff49507defe91bb15fffc8707b2fe99ad05019f8c12d80302008903033385b0eed70683a2b99335ffc68e9d26feebfcb156fb8fd1bb0508d9d431b8030200894600062e010b97b58ee102c3dfb485098192efcb068ff6a6d70ccda9e29d053cf3d00182e803020089240006010106040103030200050101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block47 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨151,1,false⟩],243,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block46 (.nil))
      19 465 0x1a5cfa4bd01eed29fd101fae889bf029393dd9b029fa9c7890525bc08d60302008922000803bb0108230107eaf0e30168e50ed6030300890303001000050401030100090a01060601020306000203060003030a87cbf70287b7b30def83fd05f8dd9101fdc9db0556f50ddb230006200114dbc3e51bacbc9906f3ebf7098ee9b31fe2b791050284e017e01a0006260102030ea1bbf4932fd7dddfbf04e0bed1b10ff2c9f59545fbf4a7870512aa06a620000625010483d0ed8509cedc9cb90ac5f3b9d70cb4a1f4930dabb991b1050180a710d41f0006200115c5c78f0d8fd5ab10a0ed8516c39cb919d4b493050380f51cee1a00074201dfe0d3e13db4ed85019ff5c6cb02e4f6f9d703c7b7d39d0502abb019ba03020089568a93a3479baf8f1cd8dbe13fe3fd8515a1a9d7050782922c8b3b0006270103031fd2cdf1e928ddd3d5ad0ac699fba32da396c78f0f8bdced85051586b64cae030223000863010298bcd5ab05c79d9bb704a996dcb901ed89debd4f839fbf0501a4fb12f203020089030342f4c5fdad1cd6c2c8813ba4cd938f09c7c0edab2895cbb8b9050982e031fe030200894700061a0106e6e1c78f013f93a40184a10303008910000c180103030200110101000303000000000700
      (by decide) ⟨121, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_34Block48 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨151,1,false⟩],229,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block47 (.nil))
      12 430 0x3030da6808509c193b904b7aad707cedd9302c4f4b1055ce70ef51b00095501c2a1ef149083ab1be6b2e506dad6b90eb185f30502b4c919eb19000833013ebdb50117b006ec0303008914ebc18bef0fcd84f58b06f995d9a50cfde6e9d904a9f7cdf30501a3d312902b000847010ac08cd58b4c90929715dcfcf1d909a7ecb0dd038da4909f0547e80bee0302008901accabbcd02929dbfa10196fe8bef01b8ef8d8b3dcfd9d90503f6d91fb23f000a7101020348bcc1835c839bef02b4d4eb8102bb9789a56987d8b705039acf1bd81e0006200152bac3891296dbcd43c3d9832e8d8bef5fba89a50509cfee2ffa030200891e0006018b012ad1f5c99b26d3aefae72df4ccc3890cf18fd3cd1492ad9bef051dcedf53881f000a5e0101afbcc7a105e5c6fec53abeed8b0880cc9a9702d5c488dd0501e88b14c60302008934f1c98b010cd8cd36b0030300890000030305e3c9dbd10780b2f0b50cbec5c99b07cee7bae70d8cfa93cd0558ec9d018ff00302008958000601010604010720010b2801068ca9830101849e0fe3030300890e000604010001000504010606010303060003030607000c0101000100
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block49 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨151,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block48 (.nil))
      16 366 0x30305aabfb7015be00fc50b000812010884d7e50102ae961af50a000801bc0162c5d301179a0791030300890dfbf38ea90987df83ed1380a6a4e311aef4f6cf05e4fca7c50501a2b912f12b00084d011882b5d3ed18d8e3c8c110b3fec6cf1983fac2eb10df95c0f90546cf0cae03020089030302c288948afb018a83bfbbc76badb1aea92e819593ed0fab8786cf0503eeaf20da45000c65010203198d81b542f9eea9028ecdd5e7029cc7a4e35eed8ca1050394fd1cec1e00083b011ba794e30109dba731fb0a000a620125dbbd8cdd24c596e0f11cb5e7849f0c9787cafb0487d7eea9051deb8b56c4030221000a4f01079fa7bbc705c0c2b9c302b58d93ed04d18ff8c101c5dad2eb0501e4ae15b4030200894391fced010cbec538d3030300893100061c010eaf9e8afb0160b6af0195f10303008910000801010604010a20010303060300061a01b088fb01019aa210ce030300890d0006040100010005040103030603000c0101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block50 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨151,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block49 (.nil))
      18 432 0x5b3f1d7038ff5c303d7f18d04e7e8a105afe3eb0501ebda1392030200891e000703b1010704010601000703a10106e1f5bcbd2daba9b7d102a0d1e9bf0f8eb8bd9b4786f6df890502a9941bdc1f000a01820148bbcf0116c207ac0303008908be8d9bdd1291cdabf109cc9da99f0ce88883fb04a2d881a905019dd3132a00090199010aa7d3abf115b38ec9d513a4c3e3fb0f87ae98c70cf8e3b2ed0543c80cdd0302008902dfacb5f3970196c9f2c3d3039995f8fbdd3298d0ebf102b4e4d7a3fb0503d8fb21d745000a7501020302a2d5e0d9029bcebbdd02d8a4caf35ec4e99f019b9af8b5050391f21dda200008220174828a8b659aa39776e188d921de8bdd33a4f19f0509c78c33b91a000a70011ddbc3e6a11aa8f699c529cd91a28b18cfcfb39727f3eabbdd051dc2b5598e1f000c7101059ffee3d3029fffbcff01dfffcbf15fffe9d51ffff8c70501e0d316860302008939ecdb8533bea5b932b6c79730a78ad32f9facb1050ca4c73a3a00052a010630010bd58df2e307a1cfcccf0eb9dca6a10cfdf299c504a9fbb397055ef493019aab03020089240006010108060106040103030200070101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block51 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨151,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block50 (.nil))
      21 388 0x160a0106040106010005038c010cacfecb0e89d69718cdf4d90ef881fd19bca0bf0502a2cc1c921a00083301518aa90115c407bb030300890bd5aecd8b07e88d929711829aa9d90fdde4c0dd059fa1c09f050196e213df2b00084d010883fffa9712f3c6d302d6d5a8dd07de98ecf10aa1facefb0544e20cf61d000601b70102c4bff397a12bf8f0aec501db92f29d8b01ecce92ba974eefb0e8dd0503e1b2229922000d66010301c5bcc3ef01eef39d8b41e9c1a54fd189d9028ac2adf305038db51e941e00083b011baeb9d90109a8a0349e030300890e0006790114a5afe2e72ad4a185e326bb8acbcd1e88ddd7a119efc79d8b051d91c15abe1f000c7a0102d2b2e6c504c1e3f970e6a29702c9af9ed303b5d3dcf10501dafe16b10302008903033de1a5bde31abbfde3cf14cb8cbfa108e9a9f6c502f8b8d297050bfcf33b9e03020089460008300108b596e8b50cd4c2d1a9088b88e2e70ee498c5e30a9aded7a1055db2a5019cdc030200892400060101080601060401030302000d0101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block52 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨151,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block51 (.nil))
      16 346 0x3030cbdafb50101e6be1ed003030e0008019201028ecd97b903a4b0b5bd5a99dd930c98d7dcbf09cec18495057fcf15be03020089210005019801f59dc6ab0d9fc2b0b7090005210111b4d4e5bd05e6f1ccbf05039093259b100008440153d68c8501d1df97b90181a9aed70290e3dd9301c0adf4b10502dba520e80302008974cabc8f65b9a6ab26ee948521e8b7b95baded93050891f038ec3c000a720118f3b6ecad18a0f0d38127ffe2a48f17f7cdc6ab27d6bf97b90519a7f162ba030221000a5f01049cdb90b703d5a6ddf305dec8a5bd03b1ccc4d105baee8c9b0501c3a618ae03020089568d8581329fdce53bebffeb4f84c5f758d0e8fd050ad78d40ba030200894100061c010b82b186ab0153e88301aac40303008910000a5d010e1b0101c780a10154d40d840900152301061f01fa8f890154900cca0303008903030000100008040100010005040103030603000c0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block53 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨151,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block52 (.nil))
      17 307 0x30314a8ef8b0101d29f1f9a0c000a0182010286f3d1870ed0a4c5830683f6e8ad04f08c97810ca8cfa2ab0575df15f21e0008270109c4b2bb9509b9ef87890fd9b6e98709b4cdad830fd4958f810502f0e925f51f00085c01028fd4cabb4ac5e98701bca398e97ac8f8ad01eca6a88f0502c68821b8030200892395b8ad0107d29a39f5030300892f00067a0116c2eb9e931e83e1b1bf17adcbdfb10a81a0bb9503ab8ae987051882d964a91f000c7b0113cfc78901eda4d7cd049ccb9d8302da8f9fef0589b5e5a50501b78018e90302008903036debe189bf3ef6aeb19b24cecb83955ef8a5e38944d0c2b583050a818441d60302008947000830010ebde4dab90fa1ad94bd0fb1f99e930fd391b1bf0fe3ddbb950550f9d201ade103020089240006010110060103030200050101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block54 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨131,2,true⟩],285,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 178 0x20306000203060700052b010185d6d7830180a7c6ef63e5f0812ae2c2a50ea0ebb70535e70bc5030200891f0006040100000303060064bed3a15d909ec50196a6e58b59b984970192cfcadd052fee0b9c21000a250101a692c1bb479a9c8701aea6a3e917de89ad7eea918f052dd40b900302008903030000000025000701010304b384f301758112bb03030089020304befa8f016eac129503030089030303032100060601010100810400410101000100
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block55 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨131,2,true⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block54 (.nil))
      28 220 0x65c0157e3abefed07918dfd8164b1ef9c8f49c18ff5eb01a6e1f194f9051cc007921f000a5c0152cdd6cf68e1d6eb1bc4c7c573ebd6f926cec7d30554950dbf030200891d000801c101075c01072d010ac898edf569f18dd5a903c2ddcfa723a5d9f1e301a9b7869aa10518b706e41f00056a01060c01050601050e010303020007040102030600038de9b10147900cb40d000d1501cfe0af0144cc0ca203030a00062a01062601060028c680b16782e8953fbce7bb0186a19c875edb9bad0540b10c910302008903032200081e01181a0103030200170101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_34Block56 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨131,2,true⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block55 (.nil))
      24 302 0x4bd799d951f290dd3689ebf354ffcc9f3997a7b5053cc50fff1900080285010f01ac01afd4bca934e5c7a1018ff1bee302c689ade703a195a5a90545db09da1c0008240102cf91c9b7029dbce0e76fdb98bd0284d2acbf56f0e495053ee409af03020089200010060103030303060007e1b9f903a9e1fd24dbb7d3018df5ff22bfcbd50519d708be030200890694ebcbffeb05c8e08484f704aaae9fcaf901edcad6d6fd4f98f29cff054d870ed945001601840157eeda8a9d25d48284b152f2e1919f0cc6d681bb39e5b58ea9052bc6089d030200890303060033ee84fd61cefe9111a4d6ff43dcb0db5cf89dc9054fce0ebd0302008943000a3101082d013fd7f8c93ba1ab8d3ac2f3c3398684af38a7cce50552b60e87030200891d0008060106040103030200230101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block57 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩],133,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block53 (.cons rankEightThird11component_34Block41 (.cons rankEightThird11component_34Block31 (.cons rankEightThird11component_34Block30 (.nil)))))
      20 70 0x100a0106060105040103050003f989dd0158e50cc6030300890303000014001220010483a2cf0101fcd514fd030300890e0008040100010005040103030603001c0101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block58 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨127,1,false⟩],423,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 48 0x8040102030603000f18010201000c0e01050a01030300000000030306000103008100000104008114002f0101000100
      (by decide) ⟨211, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block59 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨127,1,false⟩],385,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block58 (.nil))
      18 387 0x801dc010ea6fdaf33d2e4cb04e2a9e5119bcc9917b89db30501929815b31a00084b010dd7bdf58f0180c4fbab1b9ef9a7850bd6b3feb903f291aa930547f70f811e000625011ca2f5dfad06b6bdf28123fdf1f58f0fb5f9fbab0591fdfeb90501d7e61a801f00080191010198bdb3e903fdc5dfad02828f91a302f991f58f7ddba7850503f7c427db1e0006390127eaf58f010be6ce44e5030300890e00062d010c86d09e8703a2afd68304829adfad05c1f0f28106a1dbfbab050587b42d841f00127d01067b0112d6c8db27a1d8a7069cedc931c7a08d10c2b5af050187e6158a1a00087b010ba9a9dbbb13efd9de8703e38df3e906cff39fad19c9a4b58f0542e90ee51e0006250126eafe92b116c0ef9a951ad084dbbb22eeafde8726fdc59fad0501c8bc19ce1f000c560103030000030306000303318280e72d91c7e335effdcd0f85eda117e4a38b050180a114e42400062601030323f1ccfec70589bbc8c30bfb99d4ed19ded5edc120d0b3f9eb053f8e0ec9030200892400210101000100
      (by decide) ⟨192, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block60 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨127,1,false⟩],355,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block59 (.nil))
      15 527 0x3030303000502820111c2f8d90101aa8116a10a00085e010ed1f489ed06a38d96c119ecf6d8cf028bd9dceb15d5c39ef90553d30f1d000702b60114dedc9dc70e93a7c3c306f4f489ed1da38d96c11684d9dceb0501fafb1b851f00096501c0a6d8cf0104c9cb29a703030c00065201049f85cef112fd94d8d50ee1acc4fb06a9dc9dc7028df489ed050ddce247c61f000c02a40101feecd8d502cdd6cac908ecb49dc70986d7c3c303829d96c10505f0f32eeb1f00086201030318e0cb90ecd30590c5be89ff08a09985cef10ebfc094d8d511cf93dc9dc7052996a67bf626000634010c028701020302030600030313d2bab90fd4dcbd28acce932782d9bf0d80f3950501a0aa15f303020089260005019b01c4c9c8d926edc3dd03ec98c2f30af6eec19f0ebc99c0b5054ef20fae1c0006250115f4aada8b24c7c4cb9707a6e3c8d918eee1c3dd21d2e0c19f0501ecd61ace1f0008260102f0b8fcef498ada8b02c0ddd4a501dea3c8d903d5f6c2f30504a89f28d31e00085201199eaaf6cd21d9808ea1238db8fcef25f6aada8b27aae3c8d9050cf8dd46b40302008923000840010bb7948ea106daebe1c50ca1aada8b0ad7f2cb9703c7fbc3dd0505c6832e8b030200890000030309cbe2da8b0126ea9779f90303008936000830010303000003f5dd8ff701d783abb304a69faffd47d6b9910396f2bddb0525f70ade030200890303062800140101000100
      (by decide) ⟨177, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block61 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨127,1,false⟩],333,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block60 (.nil))
      10 319 0x30305f5bcf31ca7939f2084e1d127bffeb52b9dcce70501c782179d1c00084b0109b4e1b5d310b5a296ff0391cb91f105bcb687d5158af882c70561f610a51e0006250110ff92a0f902b9c5c4fd10f8cbb5d30c8c8796ff1acb8d87d50502a5e41c9c1f00082701029efff7c50291f2a0f903bfdffd97028babb5d303b99991f10505adc02b8d1f000852012789cfe6cf10dfc6e2eb27dbeff7c505cac2a0f91cc6ebb5d3051088c04ad5030200892300085501078ce8e2eb07effbcef702aef8a0f902cffec4fd08b28896ff0506f1ad30f01f00062801030306cdbfb3ed0cae9ca8c10b8cafe6cf08c8d6e2eb07a6eaa0f9053099c10181a903020089000000002a0006060100000003000706010303030306006ff6dfb7028195e8f325a7cabd55dccdd102e1ffef9b0530b00bd3030200890303062800100101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block62 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨127,1,false⟩],313,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block61 (.nil))
      13 595 0x3030a8eeecf0101eac7188d0303008910000502a201c5c8c9db10edcb8da701979898c917c1ccaf8d07eb99baaf0573b510f41d0008500118a89ddd9117f281a7f5088db4c9db07fbab8da717cdeeaf8d0502da9f1da41f000a019d0101c4f083fd02ecdddd9101e595abff03c0d4c9db02b98c98c90506a7f42cdd1f000801d4011dd4f08bf701a2f997b309f1d083fd1b8efddd9123ddd4c9db0512f7de4dbc1f000c02c30109dfcda7f50496d7fee9039fef8da701b29daaa33bb4b8e1050194b213950302008920b3e097b328cab9f7df0ae6cadd912cd5e6e7f50ef1f7cda705088edf32dc0302008945000701f801ad80a3e50a93e3c69907f2f88bf703b1a197b30190b5dd910538e79a0186981f000e02c4010802c00103030600020322fcbec91bd2bd8d29988fc317fdbcaf25c38ee50501d0d117b72000084b011aa4e2b0e9079b8df0ad129cb890a30beec6d08f16eff0f0850566d410b81e000625011f979b92bb08ceebd18720c69eb0e90df9c3f0ad04d396d08f0502b3fe1cbc1f0008240171d4d5df30db92bb01d2e6f1f5109eb0e901b2aa90a30505ced12b1b0007019f01030320f1de819d02d3f1b7b125d3f4d5df1bc9fb92bb16c4feb0e90510ebf44bab030200892500087a010abc95d18701a9aeb58307979bf0ad07e9b8e78102cde8a2ab050183ff12d20302008934b097f7b15997aaf39530cd8692bb3cefb7918714a592b0ad05079bfb31a9030200894600062e010be1e283d70cd59ca69303f5f6819d0d8ef9b7b104afd392bb0532c3de0182bf030200892400060101060401030302000b0101000100
      (by decide) ⟨156, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block63 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨127,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block62 (.nil))
      13 433 0x6d9be8b0160ed0ed10900070380010704010601000502df011bb5feb501028bef19ac03030c00062801020309bef8daff34e79794db1fcc8cf3d54abba6b1c935a09c90c30513dd06dc2000087e010bde9cfcf908bfdc90fd148ca8a9d3138292daff06abb0f3d505018a8d11e31f000657011baddaff01039ea91ee5030300890000030355aea3c563fcfcf902c4a4e19702c994a9d36ddc8df10502c29f1b2d0005770172a8d2eacf75d1def6eb268dc6a3c577a6a4fcf927e28ca9d30507c6df2f851f000a750119f080bfed05afa4e4c115fcaaeacf0f91b6f6eb1fdebcfcf90516d49f51bd0302008923000878010992f0b2f7019baebab309aed490fd06dc93be9105b2f394db0501b1c814940302008906909ee4c102d08d98e50285b4f6eb7084b2f725ac90fd0509dafb35ab030200894400062e0103c3d1bfc70b85b6adc305cfe8bfed0890b4e4c102dae6f6eb0543fcde018d900302008924000852010643010000078ac0d301528f0e8403030d00062e01020306000303020306000292d0f4c709b3d6c301d9f1e6ed01ffe9c7c155a397eb0547bf0d9c03020089030300000303063100120101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_34Block64 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨127,1,false⟩,⟨271,1,false⟩],273,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 337 0x303000005e4c9f9010283b919f30e000802c70102034dc58188cb15c7ed83d750a785d89922b5a7819d0bbcb7d5df0513d406ef20000827010fd7afbc8d03b39399e1059d8fe9af08f18988cb0adb85d899050189d212951f00082201158eb4a718cdcda3108ebc8d1aad99e111ee88cb0503b0d51fbc1a000a49017ee6e1c97387bc8d2aa2a0c302c1d7e9af01f8f2cde50502e3fa1be00302008963b7a4a4db2acec6b4a72192b6e1c90e9a97bc8d04de87e9af0508abef30893f000a77010b889cee911bcfc39cf51184b4a4db23f396b4a719a887bc8d051983ce53a10302008923000866010195b9cda3038beda18f06b88399e10487878b8507b39d83d70501c49114cd0302008952cbbcdcf516869ae7e93ad692b4a726bf878da34b8efed9e1050adcfd36c1030200894600061a0104c0b6b4a7014b8aeb01909b030300891000060101060401030300000400
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block65 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨127,1,false⟩],243,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block64 (.cons rankEightThird11component_34Block63 (.nil)))
      22 408 0x39a838f03ca8dab03d28f8503e292b903ea9493050185d610b01a000b4c01064801eeb5db017ccc108003030a00053301050401030100050601082901048e939f06e9fdfb07a3fab50897f3a908d1efe3056eaf0fa403020089030300200005040102030603000502b80115f2e1fb01028cb619cf0a0008450165888d01149406e5030300890efbbba6f70382b0feb30cf4b28cfd08f6d9aa9112e8dab8db05018d8c11fc2b00085e010d86ca910103b6a01f9003030c00084c01029394daeb01f284a6f701ecc1c8f901e1bc8cfd01dbf9aeff0502d7a51bb9030200896dedb690c1409efcf4e54cd4d4daeb65c084a6f771f5dc8cfd050885ef2fc642000a770117b39ab1c30fdfe6deaf1592de90c11ff8ccf4e525abc4a6f7051891cd52ad1f00064e01074c01ebb7fb99068694909d07e5e1feb3028286dadf03e1d4c8f50501bd9414b00302008942a685deaf44ba92b1cb54b1a8f4e516e8dbbb9926dff1feb3050aac8e35f5030200894500061a0104ccccf4e50148b4e8018ed20303008910000c1c0103030200150101000303000000000700
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block66 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨127,1,false⟩],229,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block65 (.nil))
      14 396 0x3031cbbf5a714fbfaa313dbfb8d119bfce10ffbfdcb0501f2c61c961c000a29010caafb97870ddb9ad383119c80b2ad04c988f1810889eed0ab0501868813e2030200892300072b01f4d9c59507b2eaf9890ffe9397870a91f3d38312dd9bf1810503a1f1229e1e000c4a0101f69ce0bb69c397875289cae92396b2ad0bdce68f0502e0c21e98030200895ab1f6a1b115c9f1c595469694e0bb2f9e9397875feab6b2ad0508a1c734a53e000c7b0113b1d2e49313dfeccfbf13e7c6a1b113f6f9c59513fed397870518e4d65ac91f000a500105018a01b88ef98905ede1a1cd03da84d3830788cab5ef04f4ede7a50501c29f16b40302008952d28ecfbf4bbadfab9b59ead6c5951993cab98927c3c1d383050acfdb3ba6030200894500083001078598acb906ea95eebd02acb2e49306dcd4cfbf029ef1c595055480b8019cf10302008924000a5c010b35010b3d017acbe4dd0194c8d8f128eecc9f31c2f2fb01a5f1a6a90534b409f7030200891f000a04010001000504010606010303060003030607000c0101000100
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block67 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨127,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block66 (.nil))
      16 378 0x3031bafbab10fe2da951bfdc3bb188ece870884efad0501e2bd1dad1c000a4d0101c083bed108b4b3bfb506c599ea9b02e6e6bfe777cceacd057dab14cb1d000826010fcd92bbf34fecbe9f0599dbbed10eadb9bfb512f7a8bfe7050384cb23d5030200892200064c0102a6cae7bd028c9bbed101d0cea2bf59b3ea9b1de6ce890502ce911fba0302008950b9e8b6b7678ffabbf36af3d2e7bd72bb83bed1769edbea9b0507eab436bd40000c7b0121f981a3a519feb7b3d9268180b6b7168192bbf32283dbbed10518a1c85eae1f00065001094e018f84be9f06e8b3acfb068b8dbfb504d0c1e4a903f39bf6e30501bb8917ac0302008907e395f3d92bafe2badd21de85bbf30ebacbbe9f04e8eebfb5050a9dc53de303020089450008300104a58be9ef03dfa69b8b0aa9c9a3a50a92a7b3d903b0e2bbf30550d9fe01a3b8030200892400060101080601000002000a2001081e0102f3d2830101b7b5128e030300890e0006040100010005040103030603000c0101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block68 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨127,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block67 (.nil))
      17 386 0x7ca3868576c7f9b929b6acd727c2d39372e0c6b105438e0c86030200891d000d02ff0107040106000303109689850ec788b917978dd70ddfc89316afcdb10501cfdc1e9d1e000a4f0105cdadeaa511878df6d901ef8fa3b705d7d9fcf307cbffa9d10573a9159a1e00082701050183010ccef9e48b0c84e5eaa50af0bdf6d90aa6a9fcf30502e8b524dc030200891e00077801f182f88167a5eaa501b8c0fdab22b7a3b773d2b6bd0502bef820b10302008952a4b8e88367f4c1beef43bcaaf88172dcc5eaa54ea4afa3b70507bce9388c3e000c7b0120c99ab889089ed4bccd189a88e883108bf1beef2087a5eaa505178ad861950302008923000a7e0101f3ede48b04d0babd9702edf5f6d905fee0e9dd049c9ca39f0501b0ca1885030200893e9e91bccd5db495eca114dfb0beef3ea3dae48b5385eff6d90509d4893fce03020089460008300106d09fa89b06d3bdb5e706d482b88906d58cbccd06d5d1beef054ef2d101a8a503020089240006010108060106040103030200070101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block69 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨127,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block68 (.nil))
      20 340 0x160a01060401060003030dc994d70101c3b71ed803031000084d0106acb9db8302dc98ddef028ee8c98174889fa526d88ab7056dd615c31c000827010e849f918908e4f499cd04d6dfdb830ff086ddef0be1f29fa50502dddb25a5030200892300064b017bf9ff87358fdb8301f3b3aaad11dac98101cffe98ab0502b4ac20f10302008968e1adfd952cf2ef91897380e9ff870efbcfdb835589cac98105079d8638fb3f000c7b0104c599f7bf07d59db39b01c1ddfd951d9fdf9189178c9fdb830516cb8562d50302008923000a7e0101a5c299cd04a09f9da104dfaeddef05ddcddf8b069cdd9fd90501ade318b4030200891ceab9f39b5cb8948ce728e0bc91891ee886d9cd48c7a99def0509c0b840cb03020089460008300103dcb5e6bd05b49099d105d889f7bf069ffdb39b06c3f79189054ca08c01aaf2030200892400060101080601060401030302000d0101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block70 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨127,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block69 (.nil))
      17 288 0x60296010785848ce10181e8aa850782bcd9cb0581b3b8d70b8287e89d0540d017b60302200007780190d8a6a30d88cefe8f0185c88ce109e9faaa850e9c93b8d70501d7dd28ca1e00083801019382d9cb0105a4bb3dfe03030089030324a9ea8bf51b8188f2e90c8df8d9a716acd8a6a307b9c88ce1050fedb26bae3000084a0107150193aeaa850106c3a346a4030300890e00063901030304ddbbbea3df10d783dad8bb07a399ca8bf505c7d6c8f2e90d9ffdd8a6a3053aa7f701b9fa030200892b000c018501102d0151a3c9cd1396cda11b8bedef2af6af8b32ebcfd90545ad0e9b19001c350112b79df507f38ce954c4dfa702d184a34fa2d6e10545bb0ddc030200891d000a06010000030300050005040103030603000c0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block71 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨127,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block70 (.nil))
      18 446 0x3030200060401060003030203219418aa0082099fa5d69f0eea99a4fb0893ccc7b50a81f38ca903aba6aee3057aa02a942a0008490125d7f3f301b9e5d69f5bdda6d1018d8cc7b52f8497e70503dba240b31c0006500112a287dbd9028df182dd13b7d7f3f30e86a5d69f1fb08cc7b5050b91e66fc51f000c510102a6ad82dd0394a3eef10492e1d69f0186e1a4fb02859f8ca90506adc349831f000601ac010bc7e7938b08e29388970cdfe7dbd907afa982dd0bacfdd69f052cbeda01c199030200892400180286010601f60107a6bee7df08f5b1acbb0bb7fef7f502fcbb8ee905bf88daa305398f17ef0302008907aaf9b79d0392b485b102b8fde7df018691acbb2cdb8ee90501abad29ac400008490143e0d69963c9b79d01bb95c7b373bde7df01cb89f7f50504c6983f94030200890303148f9282cb259caca5d706dab0d69919e0b9b79d23a3bde7df050dd2ca6db2030200894500095d01a4f6a5d705969f9093018ca7b79d03bdce85b104d6a1acbb0505caa947ce1e00062e01030303030cbda687e10e94a394f1850b81c68282cb04dc8bdca5d701c9aec9b79d0533fa9501bdbc030200892c00080101100601030302000b0101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_34Block72 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨113,2,true⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 215 0x3030303000501a9013bf385cd0580a1a174b5f1ef31f2c38b10d0ebd90534b50cad19000a7e0103f382c7010194a61588030300890303030374e491af5ee0f6cb018f9fb3e553dfa99901849de6b3052d890bf12d000a240121e6ebdb0198d3dda776ddc8c932f19f8d10fb8aaf0529ef0bda1a00082301030367ca85e773bfc1e322c3accd26bfeba17bb8bf8b0527c50bc503020089030300000203020302030303030305afb6e10182f5e9853de7fccb67d4e2d722c6f69d05669613970302008902030101008151004b0101000303000000000700
      (by decide) ⟨169, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block73 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨113,2,true⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block72 (.nil))
      26 222 0x2030200067b01020306004dfdf7ed21b5fcc161a4e2cf0b91feeb4b80e4f9054fff0eb00302008921000c2b016bc6cb972e8bfbd348a49edd0faed3f129c6f6fb0551db0e9c030200890000000021000a4c010303060002e283ed0156c40e8903030f00093101050401020306030005290107dfa5fb389d85c702cab7a912df81ed58c69acf0548a80db1190008290106250106005eeda5c960cbea8d1fcf8cc32099a3af61e097e50540a90d811b000c250156a3bdf35df6df9f1ce194d11fa7cab56383cae7053dae0cf20302008903030000030323002f0101000100
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block74 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨113,2,true⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block73 (.nil))
      22 242 0x384e2e8cb6293c5c103c18bafd501c0bbddc94093f4c3053ac409c51c00080188012daacc8529f2bfb929a992d72896b99327cd8cb1053ebf10e41900142d011590ffb120efbf9522e9f4bb26dedf8728d994ad05449310a619001a5b010180d587b4b54ded8fc5e92af1d7e6e70183f7bef4a360fc8795a10526a708a320000859011bb8f6a718d786a327a5958d44c1b2e1538fc1cb054ae40fd203020089000003032100064c01054801072c0104918bbbfd1af8bac7d176eafe94ff7eb88dee9b2a92d9fa890520eb07ee03020089032300060c01050601020306000303030306090007090103030200210101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block75 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨113,2,true⟩],137,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block74 (.nil))
      25 181 0x60a011001af010eabefbf0ed7c79b2ccfbd952cde85890ef4d7830501989221af030200891e001201b80112180102031c8b12c400820800100188011cdcf6d101d1a5949d09c9d29b02abc9a38363ede181055dd90ba01b00082601019cc8ecc10296b8f2fd02aae0f48702d3b0f69b02e7d8f7a50554b00aee03020089220010060103030303060024f2c4a304f59f8f0ca696e11b88868522b8fdd7055cdb11850302008923000c060103030200270101000100
      (by decide) ⟨68, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block76 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨113,1,false⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 67 0x52c010d1c012c811ec8008206000b1e01132c010b16010d0e01060100062001070c0105000303060500050e0103030300030305070005070103030200290101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block77 (hcut08 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩],127,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨31,1,false⟩],115,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons hcut08 (.cons rankEightThird11component_34Block57 (.cons rankEightThird11component_34Block56 (.cons rankEightThird11component_34Block71 (.nil)))))
      21 143 0x30341e5ebff25ecc9db42fbced539d398c9139bddc3050184ab1fb10302008920000e0194010e0a010c1a010601000a01010d060103030303060013d8f98d41debee106c8a8af30d3b3cb45d8f9990550c510cf1f00142d014e8ef2e72db1fae31a84fbcd46dc80a133af818b0555d410a6030200891d0008060106140111010105040103030503000a0101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block78 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨103,1,false⟩],613,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 48 0x73c010e1a01080801071801020100081401060e01070401060003030000000002030600010300811000330101000100
      (by decide) ⟨306, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block79 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨103,1,false⟩],543,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block78 (.nil))
      23 120 0x303030325f198f28920c68aaecd26809686830aecd8e4ef10a6e4bca5052eac0e99220006250128afe2869b17d5dccbe72b95e2828925cd8aeecd0cc4aea4ef05018b8418cc03020089230008380103030003000a1e010912010101008100000007000504010201000904010600030304002d0101000100
      (by decide) ⟨271, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_34Block80 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨103,1,false⟩],493,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block79 (.nil))
      18 452 0x3030303138dd49999089891e69d06af9c88b302ddb0ccdf74baeef50538a00eef210006250104a8f59bcb0dbc90c2d701b8a789991285de969d0681f4dcdf0501a8e219e01f00076f0191bbc0af01ac879bcb04acffeae539ad899903baa5d8b3050389e527ab0302008943e38cc18d06d9fbd2e116cbd9c0af36af959bcb46a0f3899905099daf449140000a01b2010abef9e2e14ffdb8850881e8bbcb099efef2d7038aaaa69d0503faa62ccd1e00064201030302000c01af010201000904010601000501a3011cb5daf5911be3b7cff515cdaba1db09a192c5a7038b86978d0531f30ec21e000625012186ecffb326c2a8ffdf199ccbd59129a086fff51bfaa9d5a7050195db19931f000701a301f8a1d3f76ab2ffb3048e9f9bfd23bbd59103c7a7f1db0502ddaa26b6030200892000062d010999acbe9907fff7df9d0388b9bfb307b39dafdf02bbdf8ff50503c1912bc81f0006320100000200085f010303030322fcbedcb70efebfb9f3189aa2d1bd04ffbfe8d10e9ba3809b052fdb0ea322000625012985a4fda511cbb4b5d91cafeed4b705eebc91f310d2f6b0d105018f9218dd030200890000010400810000010700810000000003033500170101000100
      (by decide) ⟨246, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block81 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨103,1,false⟩],459,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block80 (.nil))
      16 621 0x492dbe1f703a4caedb301b0f3f5fd02edc2b39179ebbbdb051b8f09f3030200890222000502d8012cf0c3a1010184db168003030c00064b010d9d88b7d513bdb5c5c90f93a9d2c706bf91ecc3029585f9c10541a60fb71e0006250120a1aae6ff1dffecd0db0ae0b8f7d509fff9c5c91cbeedecc30501c3f41ade1f000902c801c7f6c5d303dd92e6ff6da7c1f104a7e0f7d501b7f5d2c70503c99028eb1d000625014de3d3d0f90cccd8b4fd19f6c6c5d334caa2e6ff41f490f7d5050adbb046de1f000629010502ee01889db4fd04e9bcb29106c5f9a6ff09fef390db0bdbb085c90504cbdd2ea71e000801d4010386d8b2eb0986ca9ef704d0e1d0f906d0dcf4fd029af4a6ff052092917ac2030221000e02b30107dfff98bdb70894bdd1bef302cad58894bd08aedcedffd102e4f4a4d59b0519c509e32300082b010dace1caabcf0396c6fd9beb10a9ede58ec506ffd3cff3f902aac6c5a6d30517f109c42300080288010303030311a0facd8d07b2d98ee11186b4a4af02bbc8afcb0c8fa3c599053b860f86220006250123be93a7a703ef94eca326a4e98d8d1bdfe9cee116bda9efcb0501b1931a881f0008730102e3b7dbdb02c9aba7a776bd9ec902bca58d8d69b784af05039dad27e81d0006250116bd9f939176d5c9f5f56da18fdbdb5ab89ba7a75183e18d8d0509d88844fc0302008923000640010cc7c5f5f50994d084e90d80b6e7a707bb958ca30ba6fbeee1050493ba2d93030200890000030307e6b0e7a7011d889977ba03030089360008360103030000118882bceb8709fea590b78305d880e9cead0fe7b4d8bd810bc190b1d4ab05169709a6030200890303062e00160101000100
      (by decide) ⟨229, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block82 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨103,1,false⟩],423,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block81 (.nil))
      18 334 0x30100060c010506010203020300072c01060001f0898e8f03d5aaa8ab02a5e48e8504c7faf5b90398b4db93051cfb0a9503020089030306000303030344fef3ef8333dde8adef16ffd1a58178d7a287a55bf98afeb70501889a16934b000a0197010f8390a3e306b899a1cf1a9bb691a10292dde0c515f5fad0970543820fc41e0006230106b8989ba902e19cd4ed0292ddb3e375def1cf279fd0c50501c9881af4030200892100054e018fd1eab503dba99ba902f1d8f8e7019eb8b3e334e891a10503d593298d1d000626015de49abf9f018ec393d1fb7ee2d4eab55fa1d79ba94fc198b3e3050affbb479903020089240006540104fcd3d9fb05d6e5d6c701d49bf3a90683eed4ed0281a4f1cf0504db992ece1f0006270103030acba5fddd068b88f5f103c3e1ff9f09a0e0d1fb06d9b9dba90520feb37ba8030200892500080a0103030200170101000100
      (by decide) ⟨211, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block83 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨103,1,false⟩],399,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block82 (.nil))
      14 539 0x30302000602a7012bf8abd32c9dafff0ed2e3f12caff2950ee5a6870501a7b917b41a00084a0114b18cd5f34ce6909f10a4d3b4d11397c0b5b506b2c091e70552b210b61d0006250120ef9591d909a9aad0dd16898e85f30e9cbff09f1afca3a5b50501f7971cb91f000902a601ccd6a9a503cbc191d9039f9db8b70e00052c01029ab2acd10504c0e12bb90b00085101158886fbef16fc86b58b11eedaa9a507d48291d902c6d685f3050dc2a44ba11f000c02a40102b4f1858b05e5f78a9766fb81d901f7a7d8dd0886d0b89f0505e5c631a21e0008650105d7b0d1d90128c6ee0182ad03030e000e02b901019a80a597038194edd333aae1dd03f4df91f101a6f585fb05248d0af2030200890303060003030ec2b0ff19ea82bb23ab9e9508ce80e9128f9cc305019e9217894100084901199d9edcdf17afe1adbb1bf9b7eef507e5a0b9e90caef6fba3054de810971e0006230168d0ee9d0f87cbf8b122f0a4df0582c3fdbb18c6f3a9e90501e9b91c841d000825010188ff819901d3e3ee9d2dd580b301f996a4df5387b6f50504a0dc2ae91d0008520117f8a683cb0aa1a2cad712e9ba819903b5e0ee9d0bfdf8a4df050ce2954a9603020089230008550104cb8fead70a91a3d19301c3dace9d0798b2f8b10a82df8dbb0505bcad30c71f0006280103030ad2b68ae1099acaa08503c69283cb0388ee8ad708a082ae9d0526a6bf0180bd030200892600080a01030302000f0101000100
      (by decide) ⟨199, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block84 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨103,1,false⟩],373,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block83 (.nil))
      16 573 0x2030203000502bc011298c2a10dd79a850688968b2082fdd718b3f9dd0501afd518a91a000a02c2010bb3edd4c104f1d3c8e515b2dce6eb01d0c6c2f71291cfe0fd055fe311871e0009029a01fdabcdc313aee3eaaf15f782c4c11b87bff8e51dcfded2f70502a3e91dc61e0008250101ffe3dfc702bcafcdc355a19fed69bac4c102e4e296eb0505a8f52d911d00085101128c959ed515d99ee8c910f089dfc7079ddfcdc302b4cac4c1050ffae14e971f00085201052601b7c3c8c91f94ff8d05f4cabdc306f999caaf02a8b398e50506ebbc33971d000801ca0107cbc5dbff01da92f9db0692b0ded504979fe8c908cfbdcdc3052ff0a40187b520001002c1012a85858f01da88cfab0e81d78548d89ab902cfb5d693052ee20bf6030200891f0006060103030600030311c18f8726a99ca3149bf5cd1b93fa810986d3ab0501b0dc17e103020089240006019c010dce8cb1e719c9f0f8e30de08bd8cd11ded7f0a105f4f2d08b0558d910d51e000625011bdaa0e5b5158fcde2a9148395a1e711eaa4a0e310ddebe0a105028a8b1cef030200892300055101cbd9ecd1039dc7e5b502c1d4a49b0189eda1e72df9e0cd0504ecef2c8d1d000851011dfcf5c5f30cecb2b09f1fd781ecd104a490e5b5178ee0a1e7050ec6cd4cb103020089230008540103f0d5b89f06a4c8e6fb04f1e3a5b5028c98a2a959b2e0e305069ea132811e0006280103030aa6fad1d90ace9790dd03b7d3c5f30ae1e5b09f03cba1e5b5052bd3e80184a7030200892600080a0103030200130101000100
      (by decide) ⟨186, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block85 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨103,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block84 (.nil))
      19 308 0x30302000a2b0101aacbc0cf10b9e0eb01bd88c9c50189d7fef902b6a6e7d3053bd30cf70302008921000606010303060003031f91f4c10101ae9218db03031200084f0113f3c4f3f5019d8bfae90f93d691a711b9acfea305e8b9d4e1055ff911ab1e0008270108fbc59bdf1dbfbbb0bb16f8bcb3f509eabebae903a3bfbea30502a8db1e83030200892300075101f4e6ebb31aa59bdf03b3dcf99102c09cb3f50286bc91a70505d2842def1d000852010ecdfcc2991dbfdfd39d1ac7aeebb314d6cd9bdf11de9cb3f50510f68e4fb903020089230008550102d6ead39d08a2e3d1b107c5ab9bdf068abab0bb05ad81fae90507a0aa34811f00062801030307859d86cb04c8bbf9d705faf8c29908dff1d39d0a92ae9bdf0532e2aa0189ce0302008926000a1601130101000303000000000700
      (by decide) ⟨169, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block86 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨103,1,false⟩],333,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block85 (.nil))
      13 253 0x30305a7a5bf0101aad219e503030e00084d0106cdf6dfcb02eac596d70299fcf59978ecb29d28a490df055eca128b1c0008270106badee6e106d8fdac8514bdaaf7cb14c7b58ed706ed91da9d0502a3d21fab1f000a280145cfc58d038dd1e6e101a69eecaf0184c5f7cb02ca9ffd990505fde42fef1e000a560107e6c1cfa707fee6b4a318a4f0c58d18acfce6e1088efef7cb0512b6f852f41f000e570105c9b2dca307cfe0ac8f01ede69ee108d2f7948502f0fd86d70507e2fc36a3030200892300062e010494d2edf503aac0dce908cececfa708ab9df4a302e3dfa6e1053bb788018fcd03020089240006010106040103030200050101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block87 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨103,1,false⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block86 (.nil))
      16 245 0x30303030600020311a8efed0101a6b31a8303031400084f0112e386f1d1159cb5deb50df8eacb9b16b98d94e70f95c281cd055dac12a01e0008270118c1cfd4f31689f4db9f0895eff1d107adfc9eb514ba8db4e70502a3c21fcf1f000a2901019bf19bb701bb9dd4f302ccf9debd01caf3f1d102dccffb9b0505f09530a61f000a550117c8efd2a50a8cf8fed91dc5d59bb703aefdd4f316e7d9f1d10512bbd653d40302008923000a440104b6fbaed901f2fe81dd04bcf1f4f350ffab9f039af39eb50507eab636e2030200892200061c010aaa98d4f3013ea6e40190f303030089100008010106040103030200090101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_34Block88 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨103,1,false⟩],285,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block87 (.nil))
      19 312 0x2f288c703d787e306d4b78d0489c7b10786f6db0565a00fca03021b00061b01020100051b010203060007eae7d30158930ed7030300891100060291010600030313aeeef320cec6ff1d92ff91169befb512e0a7c70501a2eb1ae11e000a4f010d978aa69308e1e7d1bf12f7a7e7b111baf1cb9505e8fb9987055ab312e21e000827010eeb8b8ab914f9e384bd15fc9cae9318818f81bf1983c8ab9505029ac420c21f000a27010198c5c38541b08ab901b7dcebd715e5ae93018c928fb10505f1d431d51d000a530102d7afc98f05e6839fab72bac38517cfb18ab912dbe8ae9305128ca156830302008922000a430104ecd5efab028a809db701cef1fab958d5b4bd1dc791bf0507c8ff38a8030200892100061c0103f2a4cab9013deccb019581030300891000080101060401030302000f0101000100
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block89 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨103,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block88 (.nil))
      16 265 0x5a0c2af04bfd3eb04afc1b5048f9cc903ff8a930577b6109f0302008903030020000704010601000501ee01030302ddbed2e109cfe7b88507be89abcb039acd92d70188ef869d05549113df200008270114b2c4e8a30c8594888f0ebfd6a2e113b4dad88515ef9cf2d705028cdd22991f000a290101e2adf3a702af84e8a302bbe8d18d02d5b0a2e102e2948bcb0505c7a9349e1f000a560118acc9d9f50ab7d6b8e9088eedf3a703bd9ce8a30194b4a2e10511c3d15abc1f00082d010729019bc4b8e905a5a4b8ad07c4d288a304aa94b88f06c9c288850507a9bb3b9d030200892200061c0107e0b2a8a3013c85b4019cda0303008910000601010a060103030200070101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block90 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨103,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block89 (.nil))
      15 225 0x303000003030fa7b68c8f11cbfceeab058d92848512dea09fb9069fb5b5930552ac13fa240008270108dbbdd4ad0a98f6db810ab8c09c8f0af7d39eab0b979cdfb9050284c222c81f000a27016ce0c4e901c5eed4ad028fc4eca341fa9c8f018bd0b4850505bd8334e61d000a56011cd190cebb1eee9dfd8714b1ddc4e91ffce4d4ad15c0a49c8f0511968c5bb90302008923000a450106d8c3ad8701e5a8998307a0b6f4ad038df2fb810184d0feab050797b13bef030200892300061c0104ef9494ad013bcc89019eb20303008910000601010a060103030200050101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block91 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨103,1,false⟩],251,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block90 (.nil))
      22 345 0x5b2a3a7048da28305fdb7ed03bae1b105aaf79b0501a4e9129803021c000e440101bb90edb10127fb0aa0030300890e000902c001050401030100050601081a0104c7ab8b0101888b10fc030300890303001100050401020306030005028a0103030de3ccc0950ba6d9c0890af1f180870a88a0808309d3b7c081054fe51496200008270108b0e6c0bf13b2a8c09b11c5a7c0950deba5c0890bfea4c0830501feff22f91f000a28016d84c19301f486c0bf0197b9c0b102b7c7c09501dafac0870505a29535b01e000a5601099c9dc3b916c5a3c1bd0389b4c1931d99e6c0bf09ddf7c0950510ffa55cba0302008923000a620106d581c1bd01e6e480d104d6ee80bf0387b9c09b05f7c3c089050784873cc3030200892300063901030308b6d6b0caab03cea582c4b71295a995c3b9019a8cabc1bd0fe190bec0bf053ab5a201a091030200892b000e1a0106140111010100030300000500
      (by decide) ⟨125, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block92 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨103,1,false⟩],225,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block91 (.nil))
      16 307 0x288ba2dd11978ef10daeb69f05dd84fb01f4aca9052a9a0bce19001902ac010501e1014696899f04e6a293fb05c0f9c0b506f6a899a907d0ffc5e305358215f91d00065b0105acebb9a90101b284268103030d00064a0101999cf8d901bee7b3dd3389d2f33fcd919f01d7eeb0b50504ba953a881d000601bb0107ae8cea8b1ab28b9b970da686f8d913d286b3dd06c682919f050daec064ca1f000a5701056701efe3a39703b8b883d301a5a18bdd039ce2b3f10189cbbbfb0505b8a441ec1e00062a01057301e4d7bea107c6fd91c502a1c7ea8b02c2a9db970888c0f3dd053197f001ae9a0302008923000a5e010d35010b3d0115dca1e557aac09943f6b1f71d8e95b309da87910529e00b8303020089030300002100080401000100050401060601030306000303060700120101000100
      (by decide) ⟨112, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block93 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨103,1,false⟩],199,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block92 (.nil))
      17 250 0x20341bd28e2008201b8d68ccf0102c8db3ea503030089020307da9117bb200008200132e2c10104ebb246d10303008903030303020321efe1108b008200001c001801b5010575010320e816ed00820303020376ca1aab008211000637017abfe2d30103b9c03cbf0303008925e7d3c6ed19d6dfe7c138e88997cf34e2b7f7eb11cbbda7f9050aacc268e32d000a500173b8e7c104bee3f7e5029bcfe7eb03b4de97f70191ca87fd05049b9844cc1e00062801030302ec89d4c70ac1b3b6c304c7f286ed03c0bbe7c108b2c6f7eb0529a9e101b5be0302008926000601010e06010000030300000303030306000303060f000a0101000100
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block94 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨103,1,false⟩],169,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block93 (.nil))
      19 143 0x2dd0d79b0161f01ab203030b000e01a401170a0107018c010f0186018201bef3fb01068ad96dc70b000825010582eba0c7010497e147dc03030089030306bdd5dbf1011da6a801bde10303008921000601010806010c2901528bf6e7589ee5e344d0ebcd1db4f7a109e6fd8b057bba1796030200891d00060601000003030005000504010303060300140101000100
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block95 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨103,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block94 (.nil))
      19 73 0xf0a01077301076d012714010e060108250106d1d0ff298186db3dc9fdd50dd5d7c9229ecec305559a1bab030200891d00060601000003030005000504010303060300180101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_34Block96 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨31,1,false⟩,⟨103,1,false⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block95 (.nil))
      20 71 0x400062c011030010620010601000b4001279b1a95008203030609000938010303030300071e011a01011010010a0601000000030005040103030603000a0101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block97 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨101,2,true⟩],403,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 310 0x28c993f36dbbff9f0dc386d14fbafbb570b6f5e70534b40d8c19000a710175e4a0df1fc2febb53bed9f536dea3e96ad9ffa30531c00cf419000a2b010203020006018b011be2fde372e1e4cf09a0ffa156a0eac57ce0e097052ad10cb21900082301020354bef6d562de98c97db6b7c720f4ddc33bccfcc10529c50ca71b0006260100000303030311f2bca75facc5a3398e988d018689c9e15feb9ccb0570d814e503020089030366b0a0cb15b5b1d756c3e2993bc5bd9d7cd3eddf056bad14c50302008902030303030326a1eeb310b38adf7acbf69105bbd8f56fd4c4a7055f9d14880302008938ace0a501aa9caed94bcbb0b738dee4f30184c397d1055b8713dc0181000522019e9abd9b01a6a1c6e701a7cdb38901aaa58bcd01abd0f7ef0558b813cf030200890101008125004f0101000100
      (by decide) ⟨201, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block98 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨101,2,true⟩],295,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block97 (.nil))
      34 212 0x20302030600030700051b0102fcc69b015ac30efc03030b00062b0106790103030600499fd6d13d9be3b53b9b909b3799e9e7359996cd0550c20ec71d000c250155edafcb15ceb5d74085c2992ad0c49d5587d0df054ce70eb719000c7501070101032888eaf563e985e90dadcea747ebefa3658affe10541ce0de91a0008230102032accafc167ccd5e53683a5eb4aae87f718e4d7fd053df00dcd1b000a2501030309f4abe7288090e356ddb4cd378683a165e3a78b0538b50da50302008903032100122a011a1c0103030200190101000100
      (by decide) ⟨147, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block99 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨101,2,true⟩],229,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block98 (.nil))
      25 205 0x46a3d69f1e8fa4fb17b6c7b50a858ca903acaee30557ad11c003021b000a01bd010c019c010188dafbd5e512aac3e7995cc4eda4b76485f487b321acd1ad9105298d08e603020089032400060c01081201086301030203060400077401398d9f9504eb891384b5873983c9834c8393810542b5108b180010290130819a8f14c9d4ab4aa3ac8506edf1b93cc7c9930543d80ff50302008900001f000c1d01030306000287a9ed015ff10fdf0303008903031300082801030302030605000f0101101201030302000f0101000100
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block100 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨101,2,true⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block99 (.nil))
      23 248 0x1909c849a9b0fe2a1efe765e4dbfe8970d7c0bacd25c7eae8ef0551c723f703020089000025000c6c01028ba3e2eb0199f798b90290f0cdad01eb8cb4c74eaee6ed0575a40ccb1d0008210121c8ebdf0eb1c0bb0b98a3f504e5eae901cccea30569cf0c93030200891d0010060103030200063d0118bd13870400123d0173ca88ad02c3a6a1e702a68596bb01ebc2ffe301cea1f4b70549a20ad61d0008610102031ed712e200820800101d0113989dd5014ed7129e030300890d000a06010000030300000303030306005ffc9cc79d3ba5bb9ff14aafa1f09f68c2ef90fb77ccd5e1a9052ffa09a10302008903030631002a0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block101 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨101,1,false⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block100 (.nil))
      18 91 0x303000004000c5401019eb7aef5018cdca1a76db9c4c92ef48b8d0fd1aeaf0501f0d71086030200892000140a010604010600030303030607000501010e140102032cf524ce008203030a00061c01190101050401030305000400
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block102 (hcut08 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩],127,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨31,1,false⟩],103,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons (rankEightThird11component_34Block77 hcut08) (.cons rankEightThird11component_34Block76 (.cons rankEightThird11component_34Block75 (.cons rankEightThird11component_34Block96 (.nil)))))
      16 119 0xb0c01054a010a18010e4a01076b010b0101072e0102bfe5e601be8c1fab030300890d000a0c01030302000749010504010303020006370100000000018ad5f0af3bb78bcb01bbeefcd913e7d99901949fcaa70501c0a30eac03020089030306000303062c000801010504010303050300100101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block103 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨31,1,true⟩,⟨89,2,true⟩],579,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 265 0x2010005680103031b82eb8760c2b7833ac6fead0183a29d815da6e4ab055da1159103020089018c89c0a526cb9dd960dd90b73ef384f37984f7d1055be015833a00062201020311c1e5ef018bf8cf8b39abd3a52ed2efd976c787f30555e514dd1c00053401050401030302031eedade1014e8114a0030300896883c7f97399eefd22d6c2d326b3a4ff7ad3b3d5054c9514892a0008420116bcfc8339fc86ef3ff19e814bdbcca551d0e3b70547d113e703020089020324dfebc5018bddf7f90c9ff99768b7fdd30196c3fff105448913c6030200890303030302b6bbdbafcf0495cdbddfeb03ddaade9ac502ece59f8ff902b4c2bfcad30515ad0b8d030200896900590101000100
      (by decide) ⟨289, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_34Block104 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨89,2,true⟩],435,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block103 (.nil))
      42 269 0x601920152d2ca9b33b590e740efcb895be4bfcd699ef9ef0536f30e8719000a6b011984d1dd6bfb89f108ac9b9f23feadfb31e7b7a90535bf0dfc19000a2501030315e2ccd53cbafac956e5c1c71493d3c32ebe9ac10530b00dcf1b0008230103032c99bec124b3ece5609ce8eb5dd0a2f71f9ae0fd052e8a0dba03020089030300002300065e017ed195eb7fbce5f77fceddf97ff2cdfd018084c5ff057ad216e2030200890db1a8ad3ec398815ce6a68f14ebddab338eebb90575a116b10302008954aac5934ab5e8bf48e2aeb145bbba9543e880870571f216a103020089020303030303020370f0c9d91c98abdd54dda6f338bff29f7184edb50566ba15d6030200897d00510101000100
      (by decide) ⟨217, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block105 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨89,2,true⟩],333,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block104 (.nil))
      33 224 0x3ae4a7c33ccddbaf2f91e3c11499f3e506ddfbf7054e9810b01900062f010801f9010701010338ca8ffd258cf1914eeb9fff48ac95db188edcc9054fb20fd8030200891e000601d001020347c99ca92bf8ffed17eddee34ccac6cf38bfa5c5054fd80fb81b000a250103033df6c7bf449ee49b3589dc9516dfcc8907cac4830548d40f8b1b000a230110e099ab15bfe8b748b492b949fed7bd18d4f2bf0543bf0eee19000823010303418997f71bf1d3b3388aa2fd09a5f19125bec0db053fdf0ed30302008903030000020302032700300101080a0103030200070101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block106 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨89,2,true⟩],253,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block105 (.nil))
      27 173 0x636010201000b660102031c9f12a0008208000c0181011ed71286008206000936010742016498c8c2c949f7dfa18d01b285eeabc301a9a5cba0af38b7998ae50521b511ef030200890000260009390109060102030600030500052d010e9beecb31fae5d737f5a49943eaa19d49e4dfdf054bf110fe19000e2d0102030303060013ba8ab942a88abd3ccc9a933194b9bf2bb8c995054dea10c2030200892300060601030302002f0101000100
      (by decide) ⟨126, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block107 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨89,2,true⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block106 (.nil))
      26 267 0x806010901fc010501010c35010182b1c5df0da7adb501f291a49167e2eaf522cbcea7055eae0c8e030200891f00054701032bc824f3008207000a2f014dddf1f1e30a96cac7cf0185f1d8bba139b0dce2c513909ef6970557e723ec1f0016560102c3dd86b902ecd8da8501efdbbfdd038196c3eb028499a9c3053de00ac11e0008560123e7eaa527b98bd931b699b70d9383f3179091d1050188d222b4030200891e00050601065e01072c013799e6e4ed46ce9de18112b3a2a1cf17c4dfa0ab50f197deb90534f709fd030200890303060003030303060004b6f98d8724b59cc28329dfcd8aed34b4ae9cc139dedee5ab050f8005be03020089020306000000030356002d0101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block108 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨31,1,false⟩,⟨89,2,true⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block107 (.nil))
      21 139 0x105a01409ba48708d2da9115b3e1ad2ef5efe53bd6f7810502b5fb129b030200891e00180a010606010303060003030607001b0e010a06010303000000004bdfdee320bba8cf60d9ce830ae98dc54b87b2f9050197850ea4200008270101d0f1faad01dcf8e2d901def9f48b01e2fc96ef01e4fda8a1050188830de5030200890303062600260101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block109 (hcut08 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩],127,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨31,1,false⟩],91,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons (rankEightThird11component_34Block102 hcut08) (.cons rankEightThird11component_34Block101 (.nil)))
      26 128 0x50b01070a010604010301000f1201060c01050100084401090c0106080106440106520114ed81b163ada7c35babc6f74ba885df43a6a59305018be512cd03020089030306002200051e01062801c19c03a6ed008203030900061a01060100061401081b01820303060400050a010303050300050701030302002b0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block110 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨31,1,true⟩,⟨83,2,true⟩],655,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 409 0x20332b09add3debb8f16edac89f43c987fb74b897a90559d8151a000501f80131b2fa8129d4bfa510bbd3ab6dc0c8b754a7dcbd0557c915c2190008400131be86db54a8d8a772d5a3c91c8dc88d3aba93af0552af159e1900066d016fb6dfad04cb908157c0d28f66a0bfab228aeab9054ea214fb190006019b0103032aa8e5b78701e3a9d7e38301b0e7c4a2ad4be39da18119a189e0ab0518c60bf3030200896bc3afeeb903d3f0e0b8bd01c7effbda93019bfaf5bdbf02fc86d3ff9505189c0bed03020089020301a5daabc6a5018ebab6c2d901ddf6e297b702fcefb9c0f303ccabe595d10517b20be10302008917b1f8c4ff01e286eb96db07e5fdc1d54bacf987c902e994e2a2c305178b0bdb0195000b2c019fdcb98da967a7a5eeed018ac9bdd9e301d18dedafcf01f4b0859ac505159a0bbe0302008903030203030303030f99a19ccd02bfd0ef8ca10588b5deef03d7ecd6848b019da49cd6d90513c50b9e03020089048c94f3d38b03b0a7dfb8970593a491cbd90382b195aadd04e5adc7be9f0513b30b9a09aa030200897b005b0101000100
      (by decide) ⟨327, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block111 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨83,2,true⟩],501,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block110 (.nil))
      44 244 0x6630169e0b5815d8ea1a56dcbb0ab1f84e0b72fc1efbd052f800e8c19000601a70100000bef84d557bc8fc92ab3b2c743cd8bc316c4aec1050186ea1880030200895acab0eb4891e0f74588a8f93ef5b8fd3bec80ff050182fa17ef3a000625010601860133a4a8e127c6b185118c8dcb5f97a3d748dd809d0575e7179f03020089021e0005650103036ce1f1ff1c90d7db24a0d0d534c0c2c93cd0bbc3056b9d16d40302008953e0c58d5bf289e1738386af1ed0d8cb35e1d5990569bf16c63800062101020375cd8ba71f988ca32799d98d379cf2e13f9ebfcb0562d3169c0302008903030303020303032700550101000100
      (by decide) ⟨250, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_34Block112 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨83,2,true⟩],385,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block111 (.nil))
      37 240 0x30327f9d0f74dcf81b329c693fd368da4911284b6db0540a610961b000c250116e091c32f929baf24d5a3c10fdbb3e5059ebbf70540d30ff819000a2501030323acafef02a8f88b29dbd2a51edabfd9468d99f30540ef0fda1b000a01980102030203020303030303189bf2b3269cecdf0889a6912d9da9f50f89e3a7053f900f8a2300082301020333c3ff852498aeb95380afd74df1ea9319fba3b1053dc10efd1b000a2501030367cad9bd0edcc0d122c3c8bf4a91d89b5df8e0890537cf0ecd1b0008230103034091828939f1aacd5ca7e28336e1beef5997f6a50534fe0eb70302008903032100470101000100
      (by decide) ⟨192, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block113 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨83,2,true⟩],281,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block112 (.nil))
      32 129 0x638013ba7c7f333a8e89f13e2c2d1118dcdb52dfefde7050180c32198030200891e0007750109060102030603000616010501010f1e01050601020306000203169a11c600820c000a330107010103020302030ca3ccb14ac9b8953a809dbb18ede88708a4cdad053f8010c70302008903032400221e0103030200210101000100
      (by decide) ⟨140, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block114 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨83,2,true⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block113 (.nil))
      28 260 0x200103b010199ffb59902b7ebef9333aabcb301dad6b4d702aeacb0e90547810ba21d00073b010601e00182030303000701ed01072b015f98cedb02b9a1a895029e83ed8501e7c8f6e501ccabbbd5053cef0ada1d00055201055801030306000defa1bebf4284ade49b27d6bdbfd55c8ef3f78941e183d2c30511a005f103020089020306004fa0c6a9a760fac7d8a363f49da08d69e7c8afe16ce19df7cb05108a05df030200890303060002510005060103030203060027f0fecf3295baeb33f0efc537a7d8f939838dd3056fba21f51f000c250121839bdd16cdb4f10b81899f2efcd0fb23b0a5a90577f821c5030200891d001e1c01030302001b0101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block115 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨83,2,true⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block114 (.nil))
      25 138 0x87c010601001c0e010f68015bca99855cc79dc5019af4def35d85dfe5019bb3a1930501add50fa91c0008240150eadcc3019584ac975dd68c9301b79194817fe2f3fd05019cb30ee5030200892000100601030302001231012ef5c1cd148de5a101bcc8f4f306d9f78b01af9586dd056cbf0cfe030200890303062200090601030302002b0101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block116 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨31,1,false⟩,⟨83,1,false⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block115 (.nil))
      20 152 0x4df2e4fd55dee681019490d5af01e7a8bf970290f4b48b02a5daaec502cfa6a3b902e48c9df3080e8b03a201f92d00065a01028e9e01fc8c00820800051d01820100064a0121e517bb00820600050801064001096601085e010000000036f2af95078cbdcb38d0d9ed28d9b3ff5a9dd0a10502e4b213c30302008922000e0a010606010303060003030607001e0101050401030305000400
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block117 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨71,2,true⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 694 0x1ef79ca71be086f3079ee4c923c4d3cd0f83b1a30bec9bef1d96a8e5073bbd09c80302008926d1dc911e83948540dd84ff26f1acdb49cb9dd540fcd5c915d49cc30703a0ae19a847000702d801e2f7f6bf34cfd98b0898a7b2b107c89ac29505f186b3bb02c2de96876bca87ad070287b51491030200895cbdddb9b90d82caafcd29ca9584d74cadaccf9368f4f7a49d19b9e49ab13681aeefbb070eb3f435a2530006300106a7d9d68f09daeb959b0bb4b3f4e1028d9df28503e6e6d1cb0799f890d708f3c0f09d0764ebae018cf82a000a03e10100002296a1d5f31cc6b6f39d11a6e1adf12e99d8c3f122fa82fec51daa989bef3783a9ac9b31b3bec9c52693e9849920c3fea1c30a03bce71aa603020089023f000703ab0103032fa395a705ccaa933ee39ec90fe1878d48f7fbc31fa190af0ab5dae50702f98218f72400065a017db8b98901f5c797dd07a1e1978729e8938305d68292ad06ce90f181029a85d0ab0701eec213ea03020089779ab38fbf19d5bfe28b2f989aa5b127de9185953da0ebc8bb68a6a0cf877de8fb92ad070d85d434bb5400063901030309cc85e98cb905f594858acd0489db9389d717c1fa9b849315d6c1a9839d11ffcfc581b1109496d380bb075ba7cd018a32000501a0010801ef0123cae2910102d0b8189a0303008901b89b90a509d389caa903b5a8d7ab07afc3e5b70191e2f2b909acd1acbd038ef0b9bf0701d4ed13a0030200897c8a80da834bac94889f32fd9ddfad29ae809e8110ff89f58f68ebc5d7ab50bccfaeb9070bd1fb32f9640006300109bc8ace9508e4fdc9d91299dca7bb1094b59a870688c9b7e905b1bcb3ad0ee69b918f0751bddf0186e62a00063a0112380111ae99dd06bdd0a117bcb4b323d8e9df07e9bc9129e784b50df7d6e70702a8d8179e030200890000000003030303060001030081030306000203063b00200101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block118 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨71,2,true⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block117 (.nil))
      16 506 0x2b0c39317db9ecf12fca5fd15ab9ef110cca69f078eb4fb02afbca90756a00acd030200894aaa979f0104dbe41c882f000a76010480b59dcb038ffd9d8706c4eae8e503f3c2e79907a8b0b2f706b7f8b2b30292d2e691070387ae16a929000630014ac5a1978d0186a8d2b3b11bd082cdc346afedeeaf64a1c6bcc117bacfa4e535aca7f2f70715b3c33b882a0006660110e496fcc1010195e8d9019ca203030f000a01c1010c81cfed04a7cdd110b9e5e319aa91cf05bdf7a11de2a7c509f68d9707538a0ab4030200891dbcf7fb0ad4d4f728a1d8b53deb99a90db5f2e748cff9e3189ad3a10704c5c71bc54700063d010485b9af0102eff615f40303008967d1d6f6b35dabf1bc8f13f3eac4fd7dcce2ca913494dbd2ff29eef698db698197d5c907148fbe39fb370006310112dc8da4e50caae5e8e912f2b7aaeb139f8bb6f706a692b8f913b5b5bcfd06bcbcbeff07018cecb20199ae03020089000000000303000002ae87b1db0ce7e893a521dba9d6b91df5ede5990888fda5dd12c2de87a726bcf0ce9306969fad8d1b89e0f0a125c3c1d1eb0a05c8801f826f000c44010f949fa79302d8f7c2bd17d1e284c107dacde7a11cd3b8a9a5109890c4cf219395ffab14d7ee9ad529d0d8dcd91d95b0f8830a05819d1df8030200893c000e0a01050601090a0102030303060003030609001a0101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block119 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨71,2,true⟩],433,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 364 0x30302000a01bb0109a4e7e90ff1bca70cded7e50301d3e11bce12000618010ff0f9971588ee99168dd2b30301ceaa1bb70303008916000801830114ee98cb14b584a708a5c58506fa889912d0b3970ab3829f12979ef31689ad9d0687dfd109f9edfb0a01bac91ae00302008907e18d950101b68b1ad23c0006710105cbd7a3bf04e1d3ea8b04acd28db101eec7e19501b9c684bb72eeb3c34fc2cb873decd6e91ac0eead08eafa8f0a01b1df1ab63300067301060101030003031795f48b0f96aad50dc9cf9703019dd619e8030300890c868cdd1181b4fb17a586b9030196e119b003030089030320aeb7cf05d4a6acdb01d79893a104c4ebcac547ddb18b01f7ffa39305fbd5a69704d1fb9dd901fec78cdd54ed849f0a0192b6199f0302008900000303068fa1dd01018ba218f00303008901abc1b9b501defbbbf964baba9b01fee8c1e70184a7c08901b7e1c2cd3da0c0ef070189a818df030200890102008101ac004d0101000100
      (by decide) ⟨216, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_34Block120 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨71,2,true⟩],337,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block119 (.nil))
      31 447 0x30348eedebd03ebe796a101adefe89302f7f1fbbf39facdb1048186e0c903dcf3859501c38fb2bb019efbd7870394cbcead0a02fdc120943800066e010000020304ab03ab00820a000803bd010c0e010702aa018201000a600102b0c5c68303adc88c9f03ec89afad02a4f5d28102e3b6f58f03b6e3a3f703e0b9bbab03f5a4c785049efadeb904b3e5ea930a02c5f41ee838000860010ed594cb0ac1b3d509d786d70302b3ac1ea9030314000702c1010a4201a2ade3c128aad6f501e1eadbcf60e4cbeb029aa4d0c573cd9dbd20a1c3f902ad8da29701d9e1c8d303e6cda6f10a02989e1dd033000646010601f901030302de85d7d503e7def19904accbbdfb02c9f798c7038ee3e5a90295a9fb810498bcfeed02da96c7e304dda9cbcf039f8394c50a0284aa1d9803020089000003030cddf6d909a9ad9d07cf88bf11fb9ec310a0f9e50dfdf3bd0cecb0a90ca3cedf0b928bcb0ac9aa810a01f5ef1ce27000067f012f010107530109a0ffffcb8905b1b89785f71ae4c087bad3178ff281e6b30fb0e2b0dc8f0bc19ac896fd11b68396b7910dc6bbadf1ff05e7abdce7db01f7e3f4a2c90a15a707cf05b30302008903030303034c00060101000100
      (by decide) ⟨168, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block121 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨71,2,true⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block120 (.nil))
      20 280 0x3030286ab8bf501e3b0b39b01dcb1bb890302eef023bc030319000601bc0118edd4d0a532eba692db26b4ddbdc703b283eea737ada6f39310f98cdbc92c879eb68d05d3849ec339cea7a3af139a8d8be50a219408c4030200893b00070189011426010d0601030302030605000d63010301000a6301c6eae9b572f88bf902bdfbe69b42a3cde7028da7a88902f8d8efe101b9b4cacd59e2b8830384b8a4ef02a4e692a50a02fe9121af34000a6401068003c104000e64010856010203030306000000030301aac0c5c703d7b5c3b302eaedb4a901e5c1f5ed78f9e6e302c1c7e5ab03a5eee4cf01d4ffd6a102b9a6d5c568b7c7970a03829920b90302008900000000020304da03b0008203030303035500240101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block122 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨71,2,true⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block121 (.nil))
      23 416 0x59cdf0f48150cdc3ceff3ecce984fb79c4e3b3db67c488e9d75ec3dbc4d528c1cbe6c91fc19ec1c70dc0c3f7c304c096d2c10a1bd50780030200893b000c01b2015abfb7ccfab90fd5d3f5b8c735a9d2faeae349cea1d7abc311cebdc2c2df24b8bd859bed37e0d6fb97c14acad6bdf0cf12caf2a987eb25b4f1ebe0f90a189206f041000701b2010957010eec0be0008206000802aa011fe9868ad51adf99d8ab10cbc0f3d729f3c4e2b71fdfebfde31ad5ffcbb931bddaa7bd2cb3edf59322a09590bf1d96a8de950a2cf309b137000d01e4010f5f013cbcf1c9b5a135e9c29ee6df28c2e3c9c9db25f2cedfb8bb18cbf08a9bb711f8c0dfccf551ea859fcce94b96d5f4fea73deff79fe1a3379cc7f592e10a16d706c4030200894500061c010301000b1c01077501070e01000002030205000606010306000303038ac9c6d701bcffe7d93efff7f30302e89d23ee03030089000000001af38ebce7349ee8ba9927f6a1c4fd04b1e58b9d378999868111b4f893b32bbb9ea3df05e6fdb19138beb1abf512ea90b9a70a22b008d00302008903030303036100280101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block123 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨71,2,true⟩],157,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block122 (.nil))
      23 644 0x20314f10ba908000914010602b1010318830aa005000c029f0109f797d6c906ffa7c7f7018fc7aad307ca8483d701daa3e6b309bac098b502c3ac819d0aa3c8b39f06aeb2f58704b3e895fb03b6c2e6b501bbf887a93ed2d7e30d40dd09ad45000753010604aa01820100050a0106039a01056b0101ffc8dff57c91f08f038cddc68703b3d59fb701ace7bfeb29b0d08502c3da9ca901c0a3acc303d0ef82bb02cdb892d50a31f408d035000602d101060044ddb9f336ecd9cf61ebc9bd3899a8d1639898bf55a7b89b1cb7e889070199af2adb24000845010303060300054d0101a9f1b78d01eab4bbb1028ad5fdc3019dc490af01bde5d2c11f80aed901fea8d6e53fa1f0eb029eca98f75fc3b2fd0a01a4872abf35000601a501020320d906a8008208000a01d8010296d7e180e903bdd7b7f09702b095d7cbf37b89f1afd303c9899f8eaf0194c7e7fadd01c7c3d590f102eec3ac809f71d791e78701e181cbdbfb0298d6e8d6b5038881a2cba903bfd6bfc5e30d28b707f6030200890203060068edf2cb64f0f68701fef78be501f380969954fd83f702a2aff69f518087b30184ace3fd01eb869d91029eb2f9db0a01c2e329ec018d000601820120e3b8d3af0fb0a1d3d11af3a4cc951ab8daa0b525fbdd98f914c8c6999b08e89e8ae725deb8838902f88a83cd1feea3fbef0a2a9f0a8837000e01840103030297a3aadf02ab94c6ab018fda929101cbade4f52ff3b0db01abb699e343e4cca70ffbe5c901f3909c8d01bfa7b5af0a01f18c28d203020089000000002387b29eb326c1be9ccd2db5d6998102bcf0e4a109b188e0d50ceb94deef21c7dcd48b2581e8d2a52bf680ced92fb08cccf30a2c9409e30302008903030303037f00280101000100
      (by decide) ⟨78, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block124 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨71,2,true⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block118 (.nil))
      17 332 0xeafa5db014fed0be50303008932dddbaf3fb8ddbb1ee589c144f68fe524a2bbeb30fdbdf710a9e9fd0704aefc1f9a030231000801cd0101a8bfdc8754add7f32aa4d5e904cce2c9ad04a2d9c7a303cec7c38f03a4bec1850716ca9741d527000801e20110e0c1c7a30101a8d3cc01addf0d00060187010801e0010bc591a8d30389eebbed0cc09ed9b108ecbee0a112a2eefde509e7cc90ff0bdde6f2bb03a2c485d50cd8f4a399049dd1b6b30a0bb59327c50302008902030600024100090a01050601090a01020303030600030306001882d5a30156c90ae80303008917848bf50104de801ccf21000a5b0103978ac59b0103a6bb16e10b000846016ab99f98ef7e8b928afb43cef7aa817ec4d080a54488b59fab57daa891b71d9e8db0bd07178d9e3c9c03022b000615010ca498bfab0101a1dcd6019fac030300890000000003031700130101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block125 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨31,1,false⟩,⟨71,2,true⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block124 (.cons rankEightThird11component_34Block123 (.nil)))
      20 150 0x30100057701064b010203060004000661011ff1b2db0a9acfa1950abfa8a9990ce4f0e9b90d89c9f1bd03b3c58b8704a1d0a3930e9cae91cd0ec18799d104eb82b39b0a0e8dc92dec03020089030306003f000a3c010544010718010d810bf500820207000a1801071a0112e80b9d00820303060900050c010303060300071401020311d60bc6008203030303030d00260101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block126 : (⟨[⟨3,6,false⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨31,1,true⟩,⟨71,2,true⟩],735,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 89 0xe3c01090c010b0e01020303030400090801091c010303020010080102010007080103030200052d018274e9ecc2f303faf2a7d19f26f8ceebd101a8fbb7f0b501e9fcecb2e70515da0cbe0aad030200892800590101000100
      (by decide) ⟨367, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block127 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨71,2,true⟩],579,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block126 (.nil))
      46 229 0x801d4013acd90c7198ee2c352e3faed08afcbc14284e3eb050192c51abe1a000501ae01a9af89f9e554d68ce49902aadc869df7018082f0b1b32ad6a5bb910541ad1aae030200890000030302031baecfaf27f3cecb4aeed7e52e968e99519197b3050186e819fd440007440105630102031fd380b51ca8fea90ac6aae74ea6f6e33cc4a3a1057ac919b10302008923d29cb90fa39ebd2ef7f793058bdfbf24e0b8950577d61994030200890303030339f2cdc309b1c4af5ba4a0c1278fc4e50d8596f70570c818ea030200890203020303036300070a0182000003030500570101000100
      (by decide) ⟨289, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_34Block128 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨71,2,true⟩],423,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block127 (.nil))
      46 180 0x20302030400052a01070801020302000501a30182010006180124ca1dc800820303020329901d9a00821000085a0130e41cc4008239c9de94ed0189f8bbddc101c3b184d1cf2dfdbec9eb67b687bdf90535ad1c87260006260154b8feaad301bcf18bffff1c92ffb8f101f18d92ead550af86a3c70537851bf42000062f0102030303030302037b85b6d09901fe8686899d2981e7c5b301b2d0c6dddf01f7b7f6a9f5053d811b95030200892d00590101000100
      (by decide) ⟨211, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block129 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨71,2,true⟩],251,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block128 (.nil))
      31 76 0x60a01081001062c0102030203060500075c01020100134201020306ad0691008203090011060102030603000b0e0106100103030603000708010f1001820000000003030700370101000100
      (by decide) ⟨125, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block130 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨71,2,true⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block129 (.nil))
      28 187 0x6a998ce32dc1cecf23b384a10f95efc50587a5970501edaa11f41a000a01c7010600159ef0a70101d5df11a403030e000801b1010c01ab010c2e012ee390b70180ddf7fb018eb2b3f101a9dbabdd01b7afe7d3050194a20f971e00123a010e360110b9bee301dfafb4b305bdeaa14ababc916cf8e5890561850d961a00073701080601063501072901318bc1bd01b4eeffc910aec0bf01f6e0decf52a09fc50553970cc1030200891f000606010303060003030600350101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block131 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨31,1,false⟩,⟨71,2,true⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block125 (.nil))
      17 391 0x303000073a0aca309afdfe19d0588d1a0f102bff19dc108e8e9b2a506d5a2928f04affda69b029cb6868508c5ae9ae906b1e6fad30a0ee8843eb53b000801e90108530102ee8fae8f02eeeff0e902f0b0f69d02fcb9a1bd02fdfaa6f102fedae9cb03839df9e70383febcc10384ff95b90385bfc1f50385dfd8930386a084cf0386c09aed0d22f7833a9a47000c5c0167cbe5d7011c9ef135b403030089020306000213000546010df8b8a6930aafcfe3fd039dfedfd108f791eeb101e5c0ea850df69f949f089af2f3cb04d28ab1b50d9a8099b909d197d7a30a0fe0c033a503020089030306000303060044000801920117f690870eccdff309f887e93bfea1ad37a9c9a32e80998f29abc1850703a2e522d30302008926000666017ab89e9f50a193eb02ffdcded1028197bfb504b0d38a9b0486bbffe701ace9aacd0712938648f627000833010ddbec93d90a9ee4eaed08c0a196b711c9d5dbf30feb9287bd0cae8aded10acfc78a9b07018ab09401c0f7030200892f0006080103030200150101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block132 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨31,1,false⟩,⟨71,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block131 (.cons rankEightThird11component_34Block130 (.nil)))
      23 132 0x30303030505000901c3010f01b301bcd2d9950103b39d53a103030089000008ffcad481118784d3b50baabcb38f10809ff1ab0aa3d7d18512ab91d0b90ccec9b09307298bfd01dca6030200893e00124401060601000000000400080c0118ba15c1008206000606010303060003030607000d0801082a01270101050401030305000400
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block133 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨31,1,false⟩,⟨61,4,false⟩],63,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      22 473 0x2030ff00b8e060009080182030303000a03e10117f009db00822aea99ff2bc9f0c52d899dd1398486b13ac3b3bd3ba38a833fe191a740c0e7ed14e0cc89428094f915c0a2cf42dfebbf169ff9950d0190f00abd40000501bb0185b4909705b192f911e9f3c575aff8a50181e8d8f101e5dbd3278ffdb72dacaddd35d298e539e58ea93beec98b4081becf428af9b10d7fd40a840302008971c0b1ef5fc6ecb53bd3e1c128f9e5a90586dab579acc2bf0dd3a1e30181f989ed6a81d7f55e85fef9588892bb4c8cb9bf468ecd810d789c09ea0302008908aae8d931b196f70183bdf3b37586f3bf40f4a2b769fad0d553e28b817ce8b99f2da6f48348d5e89756ada2a171dc96b57fb3d0bf0d71bd09de0302008901849dc79135e7eadf1f9bdfbf76f9e0c760add5a711f7f8f554b384d905fda8a77d94ceab75d0cacb2edef1f9279aee9966c8c38b0d6b9e09c70302008902031fcba1c4d30ceaf1aaf50f97b8b9d121fbf1afb124a8b8be8d11c888a4af18cdddd0c305edadb6e50899f4c5c11da6ebedfb0a579309a603020089030301bb9dbbfb038480809501fcc7d2b901f2ffd0f96bc7a39d02b4a9e7b703b6fe94b366e3a2bd03f8a8aaf101a88db8fb0a4b9608e2049e0302008902f20027010100020305000500
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block134 (hcut04 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨31,1,false⟩,⟨67,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut05 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut06 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨31,1,false⟩,⟨79,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut07 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨31,1,false⟩],83,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut08 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩],127,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨31,1,false⟩],63,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons hcut04 (.cons rankEightThird11component_34Block132 (.cons hcut05 (.cons hcut06 (.cons hcut07 (.cons rankEightThird11component_34Block116 (.cons (rankEightThird11component_34Block109 hcut08) (.cons rankEightThird11component_34Block108 (.nil)))))))))
      29 139 0x2a6da9bdd03d88dc1e1629e899f53eee79702bedf95bb01c28fada503acffdbc902b0aff3b30809b202dc01e30302008931000511018203030604000816010b5d01050101070a0106060103030600040006270112c9a1bfad76f8eb810eb2a4a2cf10dbafe9ab05c98ff8b905619c158e0302008903030624001a01010504010303050300180101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block135 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨59,2,true⟩],253,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 623 0x3ca3dba2930b87acacad34c7f3dfc122dd91ebf106a186cfd51b81aaa99f0bc9dba3fb20a9fefdc503edf3e1a918ce97baf30a029eb118a0380008460102010005049301099c95d8eb36f6b1aba545d7f7e6a922bec9eae931a090a5ed12a7bb8eb73ecc8ebfc31fd3b9a88d2eb4ffe3910fbcaacbdb0a01fdd7179638000802bd011fe58ec50102b1b219da0303008901eecca5e974949bbd36f896a706dfacb7a306a290b28d05a7d8a7e104eabca2cb0701c19a14b9030200894adb89d0df46d39580ab44cf9ad89138b7bce6f536b3c2bedb32abcdeea730a7d3c68d070ac8bb368c6200067f0109e9e79edb0149fba2018f910c000a7f011ab7cfff0102a6c319b603030089089ed69bcb34e8a3870198dbb2e505f08e919906d481a0f7089be7c0b308ffdad0910701baaa149c03020089329bb8ad8d049ecd95b11cc5edfbc34fe685fcaf09c1f9fec13a90bbcae552b7dcb0f7070a98ab35c163000601d8010d83bf9ec10147aaad018dc903030e000801c60109f682e8a337f7a9c89d40a9f4bfe12feec9b3d138a194ab9512d2b8c2df2bea99a9ab069bbdc0f50ece88b8b93ccfaf98b30a01decf1697030200890303060016d384cb1be8df871eb3cca507c6ac990a9199b70fa6f3f311f1e191070294bc19940302008908ebc48ee508f9e1dae90980f0c0eb09abc9a4f709b2d88af909c0f5d6fd09c884bcff0701aef4148103020089178a94d3c30292b3fbdf26fc9a81ed46e0a4dec10cfede80cf56d2aa8ceb1cf0e3aef90709c8b234f80302008901c000070101050e0102030600030302030600010300810303060026df80830101e78617f5030300890000000003030627002a0101000100
      (by decide) ⟨126, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_34Block136 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨59,2,true⟩],197,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block135 (.nil))
      18 892 0x10e59bd49b20ded889c517bcd0ada91fd693d9a916b48bfd8d26adc8b2b70ac7b19de31ac0edd38d119ee5f6f12198a2ac9b0a0584931fd203020089020306000203060015bb90b90aa3c6cd04d7e1d71995869313c9a19d08b1d7b102e5f2bb0749e60bab0302008913c9a19d010484cc1e8073000902cf01bab1faa106b98e9ed50197fc90ef03b3d0de8b04f2fef0a501919af4d902d0c986f30702d9b517ee030200895cdb8dabe747fc96a2d33dccdade895dfba2a6cd53cbe6e2833eecefd8ef34bdb494a50712f1f43f9155000701df01a189e6d10597ae9ec50492c0babf0bb6aea29b0ab1c0be9508a7e4f68907a2f792830701849daf01a78403022c000a01c0010a9fa295119b89d914d8fdbb0cfaf5c710b8e9a917b4d0ed1af2c4cf0745cd0b81030200892bcec5933194b1ef33f7a89d0ec4ecb111a7e2df16edcfbb19d0c5e90703e79c1d91470007028e01828cb0dd02c1d6f9c106abd485f35684909f04c0819cd104ffcbe5b501d599a1e70702b49e17960302008929a1fce58b2393baf2c7208c99f9a50de0d4a1d90ad9b3a8b704caf1b5f301c3d0bcd10710edd73da754000601b3010786c8f8b70175ffe701a29b0303008910000a02b7010844012aadb7eeab0f80aac7a50ef5b0bfe90e9de084890e92e5fccd29b4f99c9729948b85e30de6fddedd0ddc83d7a128fe96f6eb0a03a5ca1bbb38000a02b301060011a4eac316e480bf09ff9e8d1abce0810dd7fdcf139793cb06b2b199073db00ac8030200891ec1bff52e80b2b935dfebdb2e98c1a735f7fac90fb2eb8d1792a4af0703add31bfb4900065b01028bb4859b019a92f99761c2b39505eff5e78905b7a5a18704c6849583048db3cf8107028fe9169f0302008944cb9bdcbd41b7b7b0a13fedc59a9336b29895bf34e8a5ffb131d4c1d395308acfbd87070eeee13aed5500063901030306ef88d2dfab04f9e2afa1e71090c2d783850ab0cfeccab915c7b094abd713d289f0ee9306c683a5cfb1076887aa019bda0302008937000601940103030000030303030600228198d3e31bb083b4bd0e8dd8f5f11d83c0efb10fe196b0e509908191bf1ded9fcceb179c8aadc509f9dfeef903a8cacfd30a02e9b01a8a420008450103030203060020e58bbb1e83e2d8d516e9cf87b91ff8c0e9a918dead988d36c1aae5a720f2eff1d33ed5edbeed37bbd9edd112bec8cf9b0a02b39f18eb030200890303064400200101000100
      (by decide) ⟨98, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block137 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨59,2,true⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block136 (.nil))
      20 485 0x30314caa2f90103ca9021920c000a02d80102b1d690ad32aca5d104f7c9c0a304bebe908f03bee99ae101bfbfb0853feabad70702e2c01aae270008310152b7a89abb0e95b78fb74acfebadf53b80f1d4e918eff98fa73399b4e8a31188bca2e10713b1c045e029000802a70104fdfebba7010196878401b8c703030f000c02fd010efab79bb30299a1bc9d06a4e8ce8109b3af8c910dbef69df55de0bedf0d80b5f48b1fa094f504aae7a6d91597c497d30a08878a25aa36000c440107a6e6bb9b04d19fdab51f88b49ed91491ea97e90ee6dcd69d0c9195f5b71bf28fb6c3199cc8d5dd13f1bb9491119bf4b3ab0a07a0cc2484030200893c000e0a01050601090a010203030306000303060005db83ef0fc5a49b07ada3a10ad1e28502b9e18b0ca481b7048c80bd0748ea0bc1030200892e9bddcb0103fde61ebb03033b000862010492d6eee701cbcc99d32886ef8905dff7ffcd04bcb2d58301f5a7ffef51e2d5a50702e493189d27000831012bd2b2ebd11ad5c2e3c541bce191bf0ec690f99b35adafa79524b0bf9f894b97ddcd830713bd8a408d030200892d00063c0162aa97b5b710c9f985a8e30e9fbf8be2b920e3b2bcbd12b2ec99f6930dddf8a6e9bf0bb3beada39507019283e101a9ce030200893400060801030302001b0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block138 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨59,2,true⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block137 (.nil))
      19 414 0xee7f7b5cb05afce81b504deefebd911f8f390c911a894faed07efebc6d705fdd185c30ee59ca3fd0e94be8ea104dc94da8b0a10c3fb2fcb03020089023d0005180106000303000a1401090a0102030200060401060003031090ffad0103b5c322b80e0008730150c9dcf102b7fdb9e503abd7a89f03d0efdefb04c4c9cdb5019afacaa9028ed4b8e30702c7e81bb22800062e0119dbc4c69771b0b8c35387d395d908c996ecdd5adfb9c9f341f5a5bc9f35c09bb5b50712d8dc48bc280008490107dab2fdf301018f899601bfe003030f000a01ca01062c0125a3bdfd2de1d1e116fedad330b995ff19d69ef12294b2d50bb1bbc70703ccd021e30302008926000601980101c09ffa9301efd3beef04dceabd9d408ad3b103ada1d1df03dcd596bb019ef1dce90702d7b51aee28000831012fd097e3853a8b9388891082faa8cb2fb3ec97d705abd3b8990fe6cedd9d44a9e2e1df07139ae4478929000833010983cc81a30d98e6f0bf08c2f4888d07c1c495e102ebd1adaf0780ec9ccb02aaf9b499070192ded401bc86030200892f0006080103030200150101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block139 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,true⟩,⟨59,1,false⟩],1231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      30 42 0x71001141801051401080a010a0c01050003030400060601030303000000010200810a00390101000100
      (by decide) ⟨615, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block140 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,true⟩,⟨59,1,false⟩],1109,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block139 (.nil))
      32 87 0x646010ae109d504000d1001cf09d103000c10010aa809cd0400081201063a0109fa09c004000614010303020008120109d009b600820600081001050002000514010a06010000000300050101030502003c0101000100
      (by decide) ⟨554, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block141 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,true⟩,⟨59,1,false⟩],999,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block140 (.nil))
      31 85 0x3030ed20aa30600106e010808010560010512010d8d0a8a04000e12010cd20a8104000c1401052201f309f403000c10010bc809e804000e12010bb309e400820303030003030000030303030513003c0101000100
      (by decide) ⟨499, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block142 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],885,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block141 (.nil))
      34 102 0x77a6d4a302a396dfbf399ffd8d01fd81b6e1138ad4af01befadfcb0294f2e5990750a717ed030200892900081a0119870b8b04000b1a010b240116be0afc04000c38011014010801010a06010500030303030f8b0aad008203030300030312003f0101000100
      (by decide) ⟨442, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block143 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],813,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block142 (.nil))
      24 196 0x760010506010901dd0182030303003bc2c7c75b8dfce961b6d4a30303fd9139ad170010280106010005220133addfd559e4fdbb61bce9e90303f29c399212000e28010826013d82fe9356e1b5dd1cf5e79f0303d3b938910303008916000a450106430107cd079c00820b9ea9bcc90ec4aef19d1097b1cbc709a9fae9c30afcfdc3ed0ea382f8c10ff685d2eb0703c0c037c7030200890000350008240105010103399aa3fb4fcde0f53ec0e0a70303bab837af03030089000003031b002b0101000100
      (by decide) ⟨406, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_34Block144 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],741,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block143 (.nil))
      21 198 0x5018e01094c0139a211d30082060006018c010cde91babb60d6efb701f7f5c9f50983ade8e90a9accc3a70cc989f8a30de0a8d2e10704baae3c852800060196010a2e010830013ac511b80082399ee69d29d783f34bca96d10304b5eb3be60303008900001e000a6401051801175601030100065601820303030042c0dab746f3d1e3498d8db956a5f3bd58bfaf933baebedb5cf2a6bf3dc7fab15f8be2953fe1b6870a04a8bb3ad303020089000003030000003e000d060103030303060500260101000100
      (by decide) ⟨370, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block145 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],679,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block144 (.nil))
      22 207 0xf34018814a6008249aec9bb44f4f3b53390bbe70304a8f43ecb030300891b000932010f380137f313b00400083801030330e20e970082030303000c000b59010b06010601000a4d019712a90300084d0109f9f8a5990cd095caad0dfba49cf707fdfd8cb309a98bdefd0bffa984910daab7d6db0704bbd33ce229000c4c0106460103030300030339cc128b00820c0005320182078be195a70ca89d929367e990c902aecb878d04fce985c30a99a582af0ce7c380e50704bb933cc3030200892d0006080103030200230101000100
      (by decide) ⟨339, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block146 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],633,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block145 (.nil))
      18 159 0x303030305000600111a010614010801a8010b4d01060100094701064d0103da99cf810c85a48ab509f2dbe88f09d3c59aab07c0fcf885039becb3b90189a491930704a9cb3fff2900104d01084f0135c915af008206000533018209d7f4f9f508dd95b8b901e98597db0be6a7d3a704f297b2c903f7b7f18d09f0e8d0af0704b0a43fb6030200892e00050101070e010601010300030304001f0101000100
      (by decide) ⟨316, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block147 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],587,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block146 (.nil))
      21 198 0x50601061a011101a5011601a3013cb1b48b03eba0cdc705c2d89aa50482f5e6d905daadb3b709899cccf30ae0d499d107048d9942e428001101a3010d5d0106ae81a7f10bbed880e502ac80ad9f068381b7fb08cbace4b5028180bda904c9abe9e3070494e642ba2900095c010b1201050100050c010300030304000644010303060003030600093a01820bf4e591d309d9dfe4af02c8df8ddd07fecb85f16dcaaf9f0ad9c181fb03c8c0aba907049e9041c0030200892d0006080103030200210101000100
      (by decide) ⟨293, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block148 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],511,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block147 (.nil))
      22 117 0x860014fc12aec00820303249115d70c00121e015ae726f00082030326c415a90c00121e015ee72582008203032793159a0c0007520111320167ba20fb040012160169fe1fdb040005200103030200062001051801030306030005120103032aad1486008203090005050103030200270101000100
      (by decide) ⟨255, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block149 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],459,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block148 (.nil))
      22 90 0x52201061701820303188217860700156201132e0131dd2cb3008203031dd716bc0c000f2e010834010b1e013cde2bef008203031fff169900820303030000130008160105060106000200060101030003030400270101000100
      (by decide) ⟨229, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block150 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],391,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block149 (.nil))
      26 103 0x810010e0189010612010810016ee251ac04000c1f0112d50d820082060008250101a4ed4dff008207000722010c0601050801060100050e010303030300062601051e0113ad0c920082030306000a00060601050e0182030200050501030302002d0101000100
      (by decide) ⟨195, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block151 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],337,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block150 (.nil))
      23 153 0xc4001020313be08ea008208000901cd01092a010501000822010617018203030604000d12010a20010601000507010c1801090c010575011f0101075b010799aaeb92a108c3da8b9ddf0b98b8cbb4db0ca78280e9bb0efbe0c180b710a68fe18bf5048d80d5cde905b7aff5d9a7088c8eb5f0a309b6bdd5fbe10a1eee0996068e030200894700060601030303000303050700060101000100
      (by decide) ⟨168, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_34Block152 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],281,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block151 (.nil))
      19 124 0x2000a520108018e010fde0a9304000b5a01096e01072e010b0e01030305030005040102010005100104b19d02b5b706000620010601000b200106a7b601ebd60082020312a409d30e000b3401091601020303030605000d2201030302000617010203139e098d00820303030303000303051100200101000100
      (by decide) ⟨140, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block153 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block152 (.nil))
      21 94 0x30302001a38010a9d07e50082030305000a00192e01071a01062201050100073801020306000203060700050a0107200105040103030603000518010ea10aaf040012180102030f9b0aa100820303030303000303051100260101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block154 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block153 (.nil))
      22 105 0x2030182e550d30082030a0005350101b2ab47a3008207000868010510010e22010b14010001000504010203060300050e010516011f3a01020308f608b50082030305000c00060c010600000003030303060900101601820303030303000303050a00260101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block155 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block154 (.cons rankEightThird11component_34Block138 (.nil)))
      21 380 0x8b2d3b3eb01cec7af8509e5e5eb990a81b5fb9907a8f994bd44ed8fd703ab91feb307b6e19cbd04dea4b5e108e9f3d3eb0a0d80b53ddc39001501ca01075901000001dacfbec50106c9df57e00303008909d987cbf107a18ff4e5068594899f0c9eadc3fb0b82b1d8b508caba81a907aebe95e3072e849d01e8963b000c01fe01070280010b6f0108db03fe008203030800065101060100055d010203060002030600000054d0e5e306f59a86bd05ea90fec10adde4889109d2db809502a788d7bf0cd28988fb05a6b6e0a5049badd8a90abbf6f9830a0dd3883795030200890303064800070195010601000901910102030303050010f194f50102adad25c6030300890000030301ebc1adef04a4fddffb03ad89f9810286f78fa5018f83a8ab03c8bfdab702d0cbf3bd070ebee54f8341000832010be6a0c18903c683dfdd0696b5cf8708b7e0ab830b88929aad02e7f5b98105b8a7a8ab07759ab501d18b030200892e000808010501010504010303050300140101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block156 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block155 (.nil))
      22 144 0x2000501010801c4018201000e2001060c010fb90f8600820600065f010303060300050601061c010b01010f0184010c2501020307a006f80600052d01c9b0cefb0106cec94b8e0a001a2d0109af06840082000006f381a7c30109eace46860303008903030500030305000000002200050401030100050c010000030303050005040102030603000e0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block157 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,4,true⟩,⟨31,1,true⟩,⟨43,2,true⟩],445,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 152 0x3030fb183e6ddd70119fd09d60d000611010b8780b086810119a709ce0b0008210133c385d90116f109af090007100193a5e9b50115e609a009000a330105a884f8cdcd0113ab0985030300890ccfd185e9db0112bf08f1030300890dcd96b7aee50111fb08eb29000c170110ded0a8c08f01109408cd030300890f0007010103099e9283e391010eda08b20303008910005b0101000100
      (by decide) ⟨222, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block158 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,4,true⟩,⟨31,1,true⟩,⟨43,2,true⟩],285,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block157 (.nil))
      47 142 0x6350102e8a1e39ac70137940bd80b0006200104d9a4f5c48d0131880bae030300890cc1f1fec09f012ee60ba11a000c5c0104dbae8cd1a10127fd0ae50b0006110105e4edae83bd0125da0acf0b000834011f90dbbbcb0122b00ab00a000611010ef4ecc7dfa7011ff70a9c0b0006110109c6d0b4e2e3011e940a89030300890f000701010301005b0101000100
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block159 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,4,true⟩,⟨31,1,false⟩,⟨43,2,true⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block158 (.nil))
      45 219 0xea3a0f1010581ca1cca0303008906bfc28b0104db941c86030300890899a6d70104b8a51bdb030300892a000606010303030306000dacaae50103daf61acf1000053801d4e4ff0103bdb219f50303008912df90b10103afea19e30303008913acadb50103a2e719c20303008905e7b6eb0103878219b1030300890d98ed8f0102dcf818d341000813010d88a984810102b3db17d5030300890f000d01010321f98eb6c10148f40cc70303008920c192eea30146a70cb603030089030307e6e880fcdd0142800ca5030300892e001a1c01030302003d0101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_34Block160 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,4,true⟩,⟨31,1,false⟩,⟨43,2,true⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      38 337 0x3cab2a3dd01348bf6448b0b00050f01eec1a0df012cc9c541e00a000501c201a8a8cf870127a3d43efe0a00053c01e995b49b0124fee43ddc0a00053c01c497dfa10122f5a43d8f03030089048a9de9950120ffa23bfc1900052d0195f1c4e3011f9f823bb50a00050186018ca7f7d7011ae89d3aad0a00053b01e2dcf199011790d037850a00051d01bde8dded0115b8c33699030300893ed4c6ef01149ac834ff1800051e019780c6950112caa034ce0303008903b5bbf5eb01118da032e81900050f01e7b6c3f101109dd932bd0a00052d01c5f1f6b3010f84de31c10a000559018fbbe6ad010e91bd30cb0303008905989dc5c1010da8f130801900062c01b8b8c3010cb6cc2f940303008927a5e6bd010bf0a52eae1700050f01d6be96cb010b90e32e8d0303008901d7b7c599010ab8982cf103030089028db8cca7010a8fbf2cd3030300892c00490101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block161 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨43,4,true⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      39 266 0xce4f8b10105c6b31a0900051c0114e0e1f5010592c61ac60a00057001e880a70104ecd219fb0900051c01d7cfcd0104bad419e30303008910bab48301048da718f2030300890bd1f9b90103f2c518dd0303008913c3e9bb0103cdeb18a003030089118190f50103b29717e6030300890aec91a90103998b17c10303008907ffee9b0102fdd4178d0303008905f8b2850102ece516db0303008906ceb4f30102d5ef16cb030300890eb089d10102c0cf15fe0303008919e6f386850167cf0cd0019500062401000003031ce6b2a299010299bd15c5030300890fbda5bdf50101fb9714f51e000813012ec783cea30101ddc0148a030300890f00050101030103008105004b0101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block162 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨31,1,false⟩,⟨43,4,true⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      36 418 0x1848ff0d147c9babf70efd9f50325bff239e2130005019d01e79e84fb0282e3f2b50288a588a703208b9037e50303008931aaa2e6f2ad0125a70522000702c501060001c197db8701bcaff38901f0e988c3031ad0aa34af030300896dced0ef0194c5fe8131c1ffab0302a4bc0fd10303008906c0f0f0ab0119919a33ed3d00065a0101bbac82c97db3a48701dbea98ed0317e08e32f0030300893afae2cf019db388c101e6bfbaab0316bed832b42c00051901aae7e0f90289b0b5b701b1bcd89d0301e0cd0ef6140005018401f8dc8b9d0113a6d831c10303008900003fd5b4d74ca8dab919b89e930301c1df0e8a0303008941e6b7a301f192c9ad01a9b2deef0301b3cd0dee0303008904b8c4a10190e8da8f01e2a6d5c50301a9a20dc752000660010dc7b5dbeb01018fa20d80030300890294c58dc39f02b3e097e49102b9ff99eadb030187fb0cf40303008901abaab4d1dd01bfd6c5ddb33ff2979f91037dfa0cd50303008934e9e0a3a301aa8dcbe0cd38d9eecaef0376b40cb65a000610011393da98c301688b0c880303008903030303010300811600450101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block163 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨31,1,false⟩,⟨43,4,true⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block162 (.cons rankEightThird11component_34Block161 (.nil)))
      31 263 0x11c290910103e7a822980c00081b0128e4bded0184d4efe32c9ca5a10327b2f73b9b1300087f015182cdf796b927d6f7f5d0970d9cfda79add0313a303d41700081f013493cca8a7f15cb1c9b1bcdf64b7c8e6c0f5030fb003b517000813010cffffb4a5af010cb703900b000a160102f7afda9bf58701078d03810c000e3a010acad2990105bffc1df80a00077d0107060103030200061601019a87e68fa6cf0106d402d8030300890303061300090101060a01099007e80082030303030cbf07bf008203030d8107b9008204f5cacbe7069ab4ce8904e8b4daeb0329fe07a7030300894e9bcac301858ae2ad01bae4bc8f0327bc079604840303008949003b0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block164 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨31,1,false⟩,⟨43,4,true⟩],53,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 300 0x4000606010502a2018201000601010601cb0125820b84008202030192cc9adfdd44a1cc8aa3789ce3e4af76d5b7ab8f01aad0cf859b5ca680afe127c792b98501a9ecf8e8cb0d97dbbdd7018fbdc1ed9d0a78d10e8d0302008914bfce93e913eef1959712cdb797f308c1e7add307a0adb0af06cfd0b1dd02eba2b9f1029ac5bb9f798bbdfb28aebfa90a6bd30dd87c000845011cdce7d8af0199abb4ba9101a2d2c497f501ed8bc2869506bcc7fe9901838b94dffb019f80c3f9a72bd986f5a9358096d38d01b1cee3b4ef0a5ef70d920302008903030344000506010203020303031fa4fe95cb06d9ff9db518a5b695891fbe8482a90fd8e0c5fd18bebc81e70abfac80e313a587bccd03bfe480a10ca5bfbc8b0a43bc0c8a06e10302008943004f0101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block165 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨31,1,false⟩,⟨43,4,false⟩],45,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_34Block164 (.cons rankEightThird11component_34Block163 (.nil)))
      21 265 0x30302000717018189f7c30112f9dc4ce20a00063b0107019a01d6de8b06a295a104a89e970301d5f809f711000a01990175fd84f90196bd80973294aadd0322a2cc44c2130008610101e2caab02fcfac9039beacf03018e9c08d0120008620145c09fa08b1084fdaee505aca9e4f70301cdeb258f1500062a0101a8c1bda301f4a7938d0283bbbdef0303c1cf13b10303008906b2878baf0126d1ed40a624000a2f0102efe58f04e2dfc103e8b6f70360ad07b40303008903030600000019f488f7010380c823c803030089290008540103000303070067b9a1a101f9eace8f01aca5b5e50303b59712c9030300894ddc9ae50125c9813dcc030300892c0025010100030305000500
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block166 (hcut02 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨31,1,false⟩,⟨47,1,false⟩],49,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨31,1,false⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨31,1,false⟩,⟨67,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut05 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut06 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨31,1,false⟩,⟨79,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut07 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨31,1,false⟩],83,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut08 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩],127,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨31,1,false⟩],45,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons hcut02 (.cons hcut03 (.cons (rankEightThird11component_34Block134 hcut04 hcut05 hcut06 hcut07 hcut08) (.cons rankEightThird11component_34Block133 (.cons rankEightThird11component_34Block156 (.nil))))))
      31 232 0x303020005160168c6aca30787c04898030300890d000c160102030200075c010504010301000f01e701018ff28d92991484ccaf9741a1bfd3b3018690e58af320f1ddf9ff37c097cc8d2cdaf783d143a9b0d5df70c6a3f9fb018794ddcc890a068901ea019a3c0006630103010007080102030200060601055101820303030302030ea40af40082030314dbb496b10bf0ffb7cf2ad1e7838b2ecc8eb1eb1cf7a4f4a7148cf095c50fc484e5f906d9d0879725bab7d2d31cd082f3f10a3cda0ad805fc030200894c0011010111260107060103030003030306000504010203050300100101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_34Block167 (hcut01 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩],43,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨31,1,false⟩,⟨47,1,false⟩],49,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨31,1,false⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨31,1,false⟩,⟨67,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut05 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut06 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨31,1,false⟩,⟨79,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut07 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨31,1,false⟩],83,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut08 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩],127,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨31,1,false⟩],39,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons hcut01 (.cons (rankEightThird11component_34Block166 hcut02 hcut03 hcut04 hcut05 hcut06 hcut07 hcut08) (.cons rankEightThird11component_34Block165 (.cons rankEightThird11component_34Block160 (.cons rankEightThird11component_34Block159 (.nil))))))
      28 152 0x30302000501b201053a015db4cfad0106dded4be40a0008270112dbe8f3010185ec08de0303008903030600000004b3d5d9ef010ccaad48cd030300892300076901f59dc6e90110cffb45e50a000d340182030333af1ecb008203030303060010cd96e90105d9e01dab030300890cc48eb30105b4c81d92030300892b00250101070a010604010301000504010303050300060101000100
      (by decide) ⟨19, rfl⟩ (by decide +kernel)
end

theorem rankEightThird11component_34_closed (hcut01 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩],43,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨31,1,false⟩,⟨47,1,false⟩],49,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨31,1,false⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨31,1,false⟩,⟨67,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut05 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut06 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨31,1,false⟩,⟨79,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut07 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨31,1,false⟩],83,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut08 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩],127,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨31,1,false⟩],39,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankEightThird11component_34Block167 hcut01 hcut02 hcut03 hcut04 hcut05 hcut06 hcut07 hcut08)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
  change (rawFangClosedBelow [(3, 3, false), (7, 1, false), (11, 1, false), (31, 1, false), (41, 1, false)] 43 3 (10 ^ 21) ∧
    rawFangClosedBelow [(3, 3, false), (7, 1, false), (11, 1, false), (31, 1, false), (47, 1, false)] 49 3 (10 ^ 21) ∧
    rawFangClosedBelow [(3, 3, false), (7, 1, true), (11, 1, false), (31, 1, false)] 53 4 (10 ^ 21) ∧
    rawFangClosedBelow [(3, 3, false), (7, 2, false), (11, 1, false), (31, 1, false), (67, 1, false)] 69 3 (10 ^ 21) ∧
    rawFangClosedBelow [(3, 3, false), (7, 2, false), (11, 1, false), (31, 1, false), (73, 1, false)] 75 3 (10 ^ 21) ∧
    rawFangClosedBelow [(3, 3, false), (7, 2, false), (11, 1, false), (31, 1, false), (79, 1, false)] 81 3 (10 ^ 21) ∧
    rawFangClosedBelow [(3, 3, true), (7, 2, false), (11, 1, false), (31, 1, false)] 83 4 (10 ^ 21) ∧
    rawFangClosedBelow [(3, 4, false), (7, 2, false), (11, 2, false), (31, 1, false)] 127 4 (10 ^ 21)) → rawFangClosedBelow [(3, 3, false), (7, 1, false), (11, 1, false), (31, 1, false)] 39 4 (10 ^ 21)
  intro hcuts
  rcases hcuts with ⟨hraw01, hraw02, hraw03, hraw04, hraw05, hraw06, hraw07, hraw08⟩
  have hcut01 := box_closedBelow_iff_raw.mpr hraw01
  have hcut02 := box_closedBelow_iff_raw.mpr hraw02
  have hcut03 := box_closedBelow_iff_raw.mpr hraw03
  have hcut04 := box_closedBelow_iff_raw.mpr hraw04
  have hcut05 := box_closedBelow_iff_raw.mpr hraw05
  have hcut06 := box_closedBelow_iff_raw.mpr hraw06
  have hcut07 := box_closedBelow_iff_raw.mpr hraw07
  have hcut08 := box_closedBelow_iff_raw.mpr hraw08
  exact box_closedBelow_iff_raw.mp (rankEightThird11component_34_closed hcut01 hcut02 hcut03 hcut04 hcut05 hcut06 hcut07 hcut08)
