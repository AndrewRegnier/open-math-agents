import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
  private theorem rankEightThird11component_41Block0 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨127,1,false⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 300 0x682b6ff01369d07b909000601ee01000001829cb5a6fd011a8505940303008901e102029b2f1d40162701843c180d0a0501df020300270006160107008101cf0201070005019b018001000601b201070001b9020100007949146110213724019424180606010e18000576010800000001b5027d37126325011e102f020a1200051501af022a79440808420f50018807040d0f0005150101a9020a4e795808613b0190040808010c0502130008200101dad3ddcd01ac949ac339b1b3c10315c88f3a97030300891800120101060601065001000003030ba6f1e88f010698e71cbe030300891300063b010aeffcbae3010ca4cf288f0b0006220173fa8fe90105f3ad1be6030300890281f1b7c1970105edba8502b9aa03030089000000000303030003030303030000003000
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block1 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block0 (.nil))
      15 173 0x30303032e9bd9a936db86e748e2cccd030281be10cc0303008900001c00073201a1019400820bc7f0eba9a10105a6eb1afa1100095901060f010b7401062f0101aac5c7fd0117f1058b0303008907b8fcb3950116c9fe3882190008200100010006490105430103030781d7d90104e3df19e3030300891000060401030100051f01000001b7aed08ca501138e04db030300890303030303000303041a000704010600030304001b0101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block2 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,4,false⟩,⟨29,2,false⟩,⟨61,1,true⟩,⟨103,1,true⟩],139,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 252 0x601de01030003030700070a4a01811b2126317517394016030e1600076b01604b033949243f092639182f16040e0f00051901030304000303030700094f01010600810400063c01029502010000061a4b144c121e0c0c260b01d7183018011000000039351355370d01b7671d2500050f01583c1802b4247e060903010a0c000a6e010700810000028f0204275a3b040191432c10010a05028d0203000002810201000001f30261460f382a5547323a1203020c0501f1025b2707165702bb4a4104010a05040000450009010103008003030406000d01010c250101a2dcb5d501caad8bbb01d2a3cfe9031acba040cd0303008919000b0101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block3 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨29,2,false⟩,⟨61,1,true⟩,⟨103,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block2 (.nil))
      20 237 0x30302000c3901054601af0401000007af90cd0128ec06ae0303008912000f01f7010d0a010604010701000815010005a90300062701a80402000005000a0401008002000701920107018e0105870200053f01058604020000390f0c029201a94a1506080a2e0713010e0000001517757a08421d5b043337190c00000001070081002f0009550103990200050d0103980402000002fd080005080102fc04020000030307002d0289141e0d4214018656050c0c0a030e1b0005110101c00181190f02842d100d080c000720010400030300051b0101060081000002cb02010a000c0e01030302000f0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block4 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨103,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block3 (.nil))
      15 165 0x30302000a06010700030304000501a801072b01068b0401040005060106018c01c904010000030304a692d7013ff708a20303008914000814010e0101065b010000049adedf0109f202f0030300891782c5e70109ace61fd0030300891d00063c0109af8881db0112c5fe2cc60b0006230103f6e5cef9010afdfa22a40303008901e7ffbf80af0108ebadae02dbf603030089000000000303030003030303030000003100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block5 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block1 (.nil))
      14 196 0x2cbaf3c6f50498e0a9fb1bd7f29f89030194d60ba015001227013cbbd3bab514be95c3fb3fb89aeee9030185960aeb150007018c01050190010600020006018201078cc591013eee07f209000e470107e2b69330d5d6dd38ecdd9f0321f705e6030300891500062d0102f9f8cbf0b5011fd805cd0b0008130105c98fde8d011dfaee3dd7030300890f00072c0105320103030000030301e401a30082039896de91890107d8951f9f030300890303060020000606010303030003030607000e0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block6 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨101,1,false⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 245 0x3084cfe8b0c30109b802e00303008923e6b7ad0156dc08ad18000d0186010721010000138d0400050801138c0402000500060601050196010700030300800303030900055d010699040100001dedafab19d1928518e58c97032abd06be17000621010b0101052e010a8e93b2df81012bdc05f70b0008130113ffe6d2f90129aa9b419f0b00062d01030100052d01000000000303000004c495d9010cc603960303008905e3888da6d1010beefc22fb2100083801060601030303030005320100000297cb870152f208950b00061701736c008208f99edcff0104a0d3c801eced030300891500080801030306000303040000000a00
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block7 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block6 (.cons rankEightThird11component_41Block5 (.cons rankEightThird11component_41Block4 (.nil))))
      15 96 0x3030200052401d2ec839d0139f406e1090006290103010005290103000200071f010504010303060001c7cfe9b9013ddf8151a3030300891300063e01131e010e0e0107120103030700030307070008010105040103030403000c0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_41Block8 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨83,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 227 0x18df2909504d4caadbb0b8cc0e9c90303f6f612d90303008919000601da01055c0180000000040006018201cf020103000901ac0105460102010003000810010532010303030300070401070003030aff0285008209a2f8c9079bb8870db38fed0305b3f71a99030300892000067601052c01a7da82c90112cb03ef0900051001d9ceebd7c10111c99f2ac5030300890303030003030303031800053c0101838a97017d9709f80303008908c8b6eebb010dbdec24f303030089058cebbbc18f0106b6bcd602a09b03030089002f0005040103030403000c0101050401030306000400
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block9 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨29,2,true⟩,⟨61,1,false⟩,⟨163,1,false⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      22 434 0x3033286cbe48b0101b5c40fb10d0006100109d1d9e10104a0ce1ad30a0005018101051a010000028d0400092c01ff02010000050010060103030200051001db0201000001d9020100000303070001d50201f201be02f61001e0615f6e222f01010c050225001801010602bd0116bcafaadf0156c1ef78990b00061301048ac6819d010283c5cd01d0980303008911000602970106c9f598a3010ce1ec2e9503030089000001a292bcbd0104e3b81c9f0303008901e7aadff7c102c08fc5cde503f1d990faad09c1d2abd103c5b9cedb85049e9eb4b1a9018eebdbb8f101e7d0c18f9504b4c1868ce74ca9c7be8b01fdf392ead302d6d7f8c0f701d1d3d0cbab02aab8b6a1cf03dc8281ce9704b4e6e7a4bb4cf589edb301a5d9efc3d702d7a3baf09f03b088a0c6c302ab83f8d0f70383e8dea79b04b5b2a9d3e34d9aeb8587039a8bb082d903f2f095d8fd63bdbce0c501bca2a2b6e9379dfac19d019082e097c102c1ccabc489039ab1919aad01a6a5b1f2ff01ff8a97c9a303b0d3e2f5eb0489b8c8cc8f0295ace9a4e102ee91cefb857a85efd3d727068ad0e802e8cc03020089028f00050101000303000000000700
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block10 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨29,2,true⟩,⟨61,1,false⟩,⟨151,1,false⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 657 0x30308f6dae70101d0b90ffe0c0006130103030ccdd486b50104f1ab1bd80d000801f001050101030800030308060007019b0102d90201000002c10202de1201b3028b02d0019a2620019f013001a61a010e0502bd0203000002b50202b50e079301b902c306c21e49080502b302033c00060a0102a302010000060010060103030200052801f5020100000303000001f10201bf1c0289029307940d48049f0702b802010c050200000303072600050a0101ed02010000010700810a001e01010603cd0109aec3b7eb0163aba77cf10b000613010897ac8fa10102aa81f501d8a70d000803a501030303bcfeb1b908afb5cfbd74a299c505e6d9b7c904b2eae2dd55a187e101ea8ecae906dcc5e8ed04ede0fbaf019097a0b302a584e3bb0797bc81bf05e3cdacd3028683d1d7039af194df088da8b2e307cfa68f9b03f1dcb49f0586c9f7a701a9809cab08c592c0bf04e7c8e5c305fcb6a8cb029eeccdcf3087e09105a2befe9506b7acc19d02d9e2e6a101a5f491b50698abafb907ad98f2c103cfcf97c501e0eaaa8706d3a1c88b07e88f8b93048ac5b097029be0c2d9078e97e0dd059fb2f39f270ed4832ffc0302008900000180fc80b36bb087ff409897972acc9ee30380f9abff02ebadb3cb02c095c2e302aac9caaf3ecf9ac52983a29103c09498c903aac8a09502beccc69102a980cddd01fde8dcf501e89ce4c102fc9eb68902e6d2bdd502bbbacced02a5eed4b901b9f2fab501a4a78281798f919963c398e502b9f1d09b02a4a5d7e701f98de6ff01e3c1eecb77c694c761fa9c9336e2abab2196b2f701f7c4eaad01e1f8f1f901b6e1819101a19588dd02f7c3c09302e1f7c7df75fd97f52705f5ee1ebe030200890384fba8bde30106fe85e102f6d30303008903a100050101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block11 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨29,2,true⟩,⟨61,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block9 (.cons rankEightThird11component_41Block10 (.nil)))
      18 413 0x30302001403a401066d012dc4aec8b50101c18d0fd70b000610010dabaadf0104c3a71b940a0006120103033fa786cb011ed6b346da0c0006110101abb082c1015c839a7abc03030d000501f401bec3ccbf0101e18a10f70303008907d6f79da9a301029489d001d4901c000c01f3010484cfb4ab07d89af8f70683e6f6ef5be7b09b0186caf0d704da96b5a30385e2b39b06d9adf7e708c393da8d039b9493b901c6e091b1059aabd5fd05c58f96b91d8fcfe507c4a6d8fd029ca792a908c4d19ab1039cd1d3dd01c89dd1d5059be996a105c6ccd6dd1ecd908907c5e499a1029de4d2cd0487cab4f307db95f9bf0686e1f7b75ee2b0e30189c5f19f04dd91b5eb0388ddb3e306dca8f8af08c68edad5039e8f948101c9db91f9059da6d6c507878cb8eb01df8cf29703c8f2d4bd270dc9f52f8503020089000009a7d29d0105a39e1da90303008901beebf0ffa90106bc9cf202efb60303008901eb00064d0103030000000001819acc8d0127c4d752da11000c170101b382e8e50123cdd64fea030300890f000e0a010606010303060003030607001e0101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block12 : (⟨[⟨3,9,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨29,2,true⟩,⟨61,1,true⟩,⟨127,1,true⟩],169,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 197 0x3c50209bd01fb058f01e2361201c05a06010a0503c1020300001a000c06010a01b001130b150f18230b01082814041b2e0e001000084c0102e102040408021a0b08010f080e0d1d2008071300072c0102d702000a6e01000100062201cf02040404040817140c102024050e0104030101121500062e01080100054e0102b102000b2e01970208a65702860c2a029e01ea02c42401d848010c05021700061a0101070081029302010009000710010287020100000303070003030303070f002e0101000100
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block13 : (⟨[⟨3,7,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨29,2,true⟩,⟨61,1,true⟩,⟨127,1,false⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block12 (.nil))
      22 168 0x5210105060106660114f5020005080114f404020000060014060107000303030308070007250105cb020005080105ca04020400054301e504d34702f4107f1101b010310a0e000b0101051501dd010006250107520193010005080104920402000003030800061101030303f5040100000303070b000501010e1f010285a690bb83017cb9f50188960303008911000d0101000489d9d9890103a8d4a301ebee0303008900001400
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block14 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨29,2,true⟩,⟨61,1,false⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block11 (.cons rankEightThird11component_41Block13 (.nil)))
      20 372 0x30302001006010700030304000602c90106ef04010400050701d1010005080105d004020000030308000a19011e81d3e1bf0102859211b70b00071c010b02b70109cff6bd0106fb8b1e99030300890e000601f30101fab999e105b0a1a48504fa9988cd018ea8e2f103d880b6a5078de8c0c906d7e0a59102ebefffb504c6e484c75af3deeb24ebc3b303dad3cdd706a4aba18b02b8bafbaf0282b2dff705b89aea9b02bde1aa9305f3c9b4b705bdc198ff01d1d0f3a3049ba8c6d72fb8a0fb079b88b5c303af988fe7058a8c94f9019e9bef9d6893d3e5049dfbde8906e7d3b1bd02fbe38be102c5daf0a905fbc2facd34decfdf03eac6da8303b4bebecb06eaa6c8ef01a3c29e8104d9aaa8a506b49eadb72714f1a134a703020089000002babd8b85010a848024a00303008901e78da3b39b0109f9fce90398c2030300890000000001ef000604010303000068bdc8f5015191b969b7030300890303060016000606010303060003030607000a0101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block15 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨61,1,false⟩],355,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 354 0x73b0189b7af01f9a3810da4abab0336cc0cce030300892cb5f68d2b9793830eb2b1810301a3e515ec260006250108029b0103030303060015c5a5d30e80b8bd04d5bdbf0333be0cb4030300891b000802970106cdbbccd9ef07b3a39a8b0cf0f5f4aac306aaedcaeadf0cbd80f1c3eb05f6f8c8848705e5d1c78cbf0c9ab2efd4db02b9f9f1f0e908eedb9ab98508ddb499c1bd0297abf081d908a9bf96dae501e3b6ed9b8101d28feca3b90886f194ebd5078de08ea6dd47d7e4e6f936b0e3efb106eb928cb7cd02bbe188d906b79d89d0f506a5f688d9ad0cdad7b1a1c902fa9eb3bdd709aeffdc85f3099dd8db8eab02d7d0b1cec708e9e3d8a7d302a3dbaee7ef0292b4adf0a708c795d6b8c30be1c6aadcd1059bbe819ced058a9780a5a50bbef8a8edc101debfab89cf0893a0d3d1eb0badd1a7f5f9270dd706b9030200890303030001f300070a01020081000005000c0801010400810400230101000100
      (by decide) ⟨177, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_41Block16 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨61,1,false⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block15 (.nil))
      16 667 0x19a9cd39eb502f7d3bffea906b2c199be91088ff8869e850685aee882f907e2e5d4e2ed3ff7f0a885029daedd87f9038c8a93b7f304e9c18097e708a4aed9d7cf0a81e5c6b7c307f79ca89cb709d4d394fcab02b1e5b0c1c3048f9c9da1b706efe593eaef08cd9c80cae301aaae9c8ffb0387e588efef7d9bead4e302dad2d7b4d70695c0b0f4bf07f2f79dd4b308e1d2d484ad0abf89c0e4a1039c9bdca9b904f9d2c989ad02ef89aaeea104ccc097ce950887adf18dfd09e4e4ddedf10ad3c0949deb01d39bc3838f058e899cc2f706ebc089a2eb07da9bbfd2e509b7d2acb2d90aa6ade2e2d32713b6078b01ed000703b9010a01b0010735010cf2dde31ad39fed08f18acf0343800da41100062e0116b7d7e91ca4aac72684cead0301c980178012000c51012ff3f7c1010491f525ad030300890e000e530105cbf3f10c80ad9f1b9af795033ff40d9403030089030328c7eea327cdc2bd0d99ebbf0301bfde16e62900051601071e0147f4ebd90101a8bf15af030300890000100006028f0103000003000502890103030303060003030400030306000b87e6e2958104f09bc2c69504baa2b4fbed0a9bf4c780b10398b78c9cf508fa899ea1b908c49090d79102acc4f188a5059dadfa8ac70aff808c8f8b0ac986fec4e304b1bbdef5f709a79bd5e5eb038fd0b696ff02d9d7a8ccd708bba9bad19b05c1d9dbc9830ba3abedcdc70aedb2e0839f04d5e7c0b4b309cbc7b7a4a703b3fc97d5bb02fe838a8b9308dfd59c8fd70bd0bea591f905b8f385c38d0582f9f7f8e50ae4cc89fda903e18ecf99ed09c2e0e19eb1098ce7d3d48902f59cb4859d05e685bd87bf0bc7d7cf8c830b91dec1c1db04fa93a1f2ef07eafcaaf59101d3b18ba6a504c49a94a8c727108a06db030200890303030003030287001b0101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block17 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨61,1,false⟩],283,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block16 (.nil))
      14 488 0x2ebeed110b48f9f18fc9cf5031e8508a5030300893b8dd0b351b6f7bd3feeaebf035a910eae26000847011ecba6f91dd2fed7168f99fd03028eb318f01200052d010a3701c502e4008223a9819b0101edcf17a90303008901dff5bbd10105c8ef28b20303008922000510010001000e0e010b02fb010704010601000502840104010005028401088fc4a6bdb709c5f2e1aab301eee9ecadeb03a598a79ae70ab580cdbbd301a7c99dd28f0494a693ac8705cad4ce99830183f8f6a4a102baa7b1919d05a784a6eb9506ddb2e1d89103a9b59da2bd04dfe3d88fb907ccc0cde9b10982ef88d6ad07f4adeb9ef509aadca68bf101d3d3b18fa9038a81ebfca50a99ea929d91018cb2e2b3cd03f98fd88dc505afbe92fac168e2bb85df029f90f5f2db058bedebccd306c29ca6b9cf038e9ee283fb04c4cd9cf0f707b1aa92caef08e7d8cdb7eb04a0fcf5c38905d7abb0b08508c488a689fd09fab6e0f6f905b3db89829706ea89c3ef9302a3adebfab12714f80793030201f000056701071001065d010601000939014897bce96eac98e775fd91cd034ba90d1000071a0103030ff1cbfb1093deb520b8c6870301e1fc17d403030089001900072601030302e502cf008248ba89930104d3df26b403030089030303000303031d0005050103030200110101000100
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block18 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨61,1,false⟩],265,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block17 (.nil))
      12 1331 0x50a018102c2008205000e04b001060100050aae011698f085058fcb8b01dac3d903219708bc11000509ff01d9c38f39d4eea159c79a8b0363c70ed610000803ec0101cdb2e6e8eb019289f6cbdf1bb89691c701cfacfce1bb0195fea2bcff5ad5b29ff301d3a1a8d2db0197f8b8b5cf279599e5a701db8a80b59b64b89ffb83298fafddf701defeaca6bb01a3d5bc89af2d83dbcf9701e0f8c29f8b4bd59eda8510acaebcf90188f8a4efe14dcfb4d2d514a0daae9901c895c0fe8d51c3e0c3f5169af0a6e90194d5a8c3c159acb8a6b501d1f8aed99d0196cfbebc915da0e497d521f7f3fac9019ac3eaadb15f9afa90a537b7e5a9b901ebaccbf9ad74daebbf9539b1fba28903a0fdcd01b3f887cdc13da6a793a901fdb6f69d0180b7ef92f5458efef5e901bddaf5a8d10182b2858bc54983aae7890ddabac9fd0186a6b0fce54afdc0dfd901a4f7f487d369cf83eac701e29afa9daf01a6f28a80a36dc3afdbe7329abfbedb01aae6b5f1c36fbdc5d4b701edf7fdf18f01b2cf8dd4833bfdad99eb54bcfcdf01b6c3b9c5a37b9ac9a89704c8e8edff01b8bdcfbdf3239aabf8ed01d78f92c8e160bdb28ec92594c1f1bd01db83beba81019fdace9cf52988ede2dd01dcfdd4b2d147dab0edcb0cb1c0d0bf0184fdb783a749d4c6e69b01a3cefa8e9568a689f18901c2a0bd99834f1b9307d503b3001204a701049c02ee00820ea5f1d7010286bd17ea0303008902c384ba85010693b829a3030321000f05df010805f401f402c2008203030000188aa29d1692dbf32ba9d4d10360820ec203031c000605ac0143afec87d10ee88e94cd019a99e6b6b565d288c3b153acc78c8d1ee4e9998901aa96c1baf175cee3c7ed73a5fd95853ede9fa28101ca8ff7c3e90195c899d0e50183a2d899c14edafaa6bd01da8cd2c8a501a5c4f4d5a1018ba185dbdf56d9a7e8db01e28b808ac301adc3a297bf019b9de0e09b66d682ed9701f287db8eff01bdbffd9bfb01bb9796e9930186cfb8f68f1dbffd908701ddb9b3a4f301cb93f1edcf0196cc93facb2dbcd894c301edb68ea9af26c2a4fc8b01e6bbdb90f77dac9faaef48e4c1b7eb36bf8080c701f7a28dc3018da8faafab58e19cbca756b8b689bf21f0d896bb01ada2b0b8a378dad2c59f66b5918dfb31edb39af701bd9f8bbcdf0188d7adc9db6eb3bed09939ebe0dd9501c59db8fefd0190d5db8bf97eb099d4d549e8bbe1d101d59a9483b901a0d2b690b5019ea9cfddcd69e1f1eac952b684c101c0cbec99ad01aea6aae28979deccef8510cf9188fd01d0c8c79de901b6a4d8a4a70181dcfab1a318cdbecb9b01d8c6f4e08701c6a1b3a8e30191d9d5b5df28ca99cfd701e8c3cfe4c301ce9fe0eb810199d882f7fd30c8c791f501f0c1fda6e101d69e8ead9f01a1d6b0ba9b0187b2c1c0d94f1a9707ca0302008903bf000501f2010501ef010501df01f802e9008211e5d8c50101fd9117c90303008901fba0cfa102c59ee1a50189bbc5a501d3b9d7a901f5d0f1b502bfcf83b90183ebe7b901cde9f9bd01f2e982bf02bce794c3018183f8c301cb828ac701ed99a4d302b797b6d77bb49ad701c5b2acdb01e1f9e8fb02abf7faff7094deff01ba92f18301dcaa8b8f02a6a89d936ac5819301b4c3939701d9c29c9902a3c0ae9d67dd929d01b1dba4a101d3f2bead029df0d0b1628db4b101ac8bc6b501d18acfb7029b88e1bb5fa5c5bb01a9a3d7bf01cea2e0c10298a0f2c502bd9ffbc72705f7b528ea0302008900000303030001e000052901072d0101f1e7ff0119d007c3030300890303031000051801030302d202b40082030303030300030306000000030316000f0101000100
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block19 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨61,1,false⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block18 (.nil))
      15 113 0xa018c0107ad98e90123b1089409000e610104a502ea0400083001085501082801063b01040100091e01050a01d302d9008203030303030a00062901050401052701b8baa7011e9407ef030300890303030f000a0c0107180103030303060003030609000b0d01030302000d0101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block20 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨61,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block19 (.nil))
      14 844 0x8330104000303060500052b0107d38ced0120b508b0030300890d000806ab01064a01058102fe00820303080006068f010601000b06910101d2b2cf0efacde10cf0fddb0323b7099c0303008934c3dbcd3c94b2c34fc3c7c1036aa70ffb030300892a000603bb01019bbff1e0e101bbe5d3ddad328beda5d552b1cfa2a129c98ee0ad49eef0dcf9018abab4d69101aae096d2dd1080f390b530a6d58d8170f2998699019197fb82e568afbac0f10188d59cbdbd01c9a0e0b6d51fa19882b10194c6de998f01b4ecc095db2b92d9de834bb8bbdacf22cffb98db42f5dd95a70183c1a18ebf01a3e7838b8b0987dfc8e329adc1c5af69f985bec7018a9ee7bb9361b6a6f99f0181dc88f5eb01c2a7ccef8318a884badf0186d4b789eb01a6fa9986b71da0b2cedf3dc694cbab14ddd489b73583b6868375cef9ff9b0195f4dbfbe701c5bae2eaaf1bbb9ab68b5c86deafa37cacc0abef53c3ffe9fb73e9e1e6c701b4b5a5dfdf0ab5ddabbb7fdba3c29901a08185bee516a79f878d36cd8183d90de4c0c1e52e8aa2beb16ed5e6b7c9018efbc8b49501bec1cfa2dd14c286eeb9558dcae7d175b3ace49d4ccaeca2a96cf0ce9ef501adbc92988d03bcc9e3e978e28ffac7019987f1f7930fae8bbfbb2fd3edbc8706ebacfa9327918ef6df67dcd2eff7018882b4ecc33382d0d2b153a8b2cefd0193f3f6c89501b499d8c4e15f99f4aacf7fbfd6a79b2abff28d894f20ec08ab0302008903af000702ae010702a00116b8ce81a2d108d391e9a2950db584f5f4bd1ffcb49ac7a11bdade9bebb50df5a283eaf912d79590bda104f1d8f8bce50e95b0cae6972ff4b2e5db0591e7bfb88317d996e48ae713b7c0e5aefb05d284cdaebf0ab3f7da80e71cfba6fed3cb1dfbe19ac0c31096a582c08714f8988f92af0792dbf791f302f185f8b68715b8b59d88eb1a9aa8a9db930cb4ec91dad715d8c3e4848907f387cc83cd0cd4fad8d5f51f9ca9fda8d91afad3fecced0d9597e6ccb111f78af39ed90491cedb9e9d0db5a6adc7cf1ffcd5d29ab304b1dda299bb16f98cc6ec9f209ce49995d112b7a88195951bdaffd3bec7270993048a030200894296a0a50102f1a319f60303008970c1bdaf0108d3ea2cf403030089000003030300030303030300029a00060401030302000b0101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block21 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨61,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block20 (.nil))
      15 1381 0xbdeecc9f502d7d1ecf90ffafbf1b906f3e194bd18b39ac0c10fabffe3c51ccfa9e88513c88f8b8912aa96efa109a2fc92a516c6a696e50dbf8bb9e91efec4e5ed15f7aa88f103e8f4cef91a93b9b0b505f6fca2db1ca1c184970a938bca9f018bf0eda312cbaa99a709c48fbcab16e7b9c0eb0de09ee3ef0cc2a6c88703bb8beb8b10deb5efcb07d79b92cf1996d4bed3108fb9e1d71db2e3e69714abc9899b19d8fb92df10d1e0b5e31df58abaa314edefdda706fbc9caf31da68eacaf0b97d8f2b70290be95bb72c5f9d3179d8adb8f058ed5a1971bb99a82d30dc6f3f09f04bfd993a311e38397e308dbe8bae713f18aebc50ae9f08ec9188d9a93890f85ffb68d0193d9a3d917be9e859505afe8cb9d1bdaadacd91abcb590f111b59ab3f51ed8c4b8b515d1a9dbb907df83c9851e89c8aac10bfb92f0c902f3f893cd0e899ac4ab0581ffe7af12a5a9ebef099e8f8ef31addc8baf711d6adddfb1ef9d7e2bb15f2bd85bf01d5fff7e51880c4d9a105f28f9fa91c9cd480e5088096f38b1eaadbd4c70a8e9ec6ed4f1e8f0785030200891ba08885da95059addc1899906bbf3ade8f11de2b3df99c50a9fb4f487f921c5f5a5b8cd22e78b9298a50ce1e0cdc7a918b580e69fd302afd6a1ced703d0ec8eaeaf1af7acbfdf8307b4add4cdb71edaee85fe8b1ffc83f2dde309f6d9ae8ce712def2a7aacf2a85b2d8dba32ba6c8c5bafb15a19e80e9ff01de9f95d8b31984dfc789871aa5f5b3e8df04a0caef97e30ff3eb87f08d279aabb9a0e128bbc1a680b912b696e1afbd2c9f82ec9fc11699d8a7cec517baee94ae9d01b5c3cfdda10d88e3e8b5cb24afa499e69f25d0ba86c5f70fcb8fc1f4fb1b9eafdacda505998595fca910eca5aed4d327079b03b903020089058600110383010504010303060004ebdfdd12c695f30d86aa9103228e09f10303008905b8df970d98b7991ea0dab30366aa11902a000a02b701119a9f850bf6aa8b159ad9d90302d4b21dd512001002fb010880f3bd9ec31bd1cfa199af0ad1cbf4c1870291ca9e94f30ff2fce3868f07b2fb8cd9fb12c3d59aa8d30a83d3c3fcbf05e3d2d8e6b519b4aebce1a108b4ab9088f91c8586f483e50dd5dbfece810595daa8a1ed10a6b4b5f0c507e6b2dfc4b101a9918ff69914f9ecf3f18503f9e9c798dd17cac5ab93c9099b9ab5dde55b98dfb1d10bebf2ed80a903abf196d4951b9ccde5e58b12dccc8fb8f701dcc8e2e0cf15ada4c6dbbb06fdf9d1a5d71aced5b5a0c309ced288c89b018ed0b29c8718ffad81acfd10bfabab80e91bd085b8cfc1139083e2a3ad0ef082f78da306b081a0e18f029080b5cb85270bd104b0030200890ed3c09f01038abc1b01fb00056f0101d99aaafd01099fb530960b001302fe010b02fc0101cc8ce903dd8da708c2daed0323d509cd0303008929b7eafb169ba1f522e89fa7036b8110d126000a02ba0118bdaab11add8bdf1b96d2b50302da901ce8120008029e010802ac0105adb0eae6f70b92c0cea6b316dce095a5ab1cc1eff8e4e71bd2dbe29cd303cf88bdd6cf0f99a884d5c714feb7e8958317f0ffd9f4e11dd68fbdb49d0bb7cbfcadd5119cdbdfed9110adc7c9a4fd1692d7ace4b903f493ebddf109d9a3cf9dad01a6d7a885b5078be78bc4f112d686d2c3e918bb96b683a517cc829fbb911db19282facd0b92cec1f48510f7dea5b3c113eaa697939f19cfb5fad2db07b0f2b9cc930d96829d8bcf0ca6ee86c3bb128bfdea82f71dd69db181ef05d2ca8cbbeb08c591fe9bc90eaaa1e1db8519f4c1a8d9fd01f0ee8493f904e3b5f5f3d70ac8c5d9b3930dbb8dcb92f1270ab004a0030200893db1edc30102f4841b8101fd000611010287dd93810109d28f2ee403030089001000050c0103000303030303000800060401030302000b0101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block22 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨61,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block21 (.nil))
      18 537 0x30302000714010b01c001040003030605000501b80101e7bbaf04beb5cb03a0c68305f7c09f0692dbab029df1c7018081ff03d6fc9b01dcc7a904b3c1c50395d1fd05eccc990687e7a50292fdc1758df903cc889501c6df9d049dd9b902ffe9f105d6e48d05f1ff9901fd95b55fa5ed03b6a08901bbeb970492e5b302f4f5eb05cbf08705e78b9301f2a1af54b1e703abac8301b0f7910487f1ad02ea81e505c0fc8103c6c78f069dc1ab04a38cb92724b609900302008901a200060e01082a010602d5010601000b02d70106120108ef059e04000912010502b3011db505c3008206000802b7010802ad0110a5d6dfd7f507dfe9d2b1a911f8ea8b9bf109b2fcfdf5a5159f90e2a3e90cd9a3d4fd9d16f2a48de7e50eacb780c1990a89c0b9edf301c3d3acc7a70bdcd3e5b1ef0396e6d88ba30f82fabcb9e706bd8daf939b10d68de7fde30890a0dad79718f5eec1d1cf10b081b4ab831ac981ed95cb128394dfeeff02cacdf0e5e315a9bbb6f6f7049de19ca9df16fccee2baf312d9d89be7cd0a93eb8ec18114acebc7abc90be6feba84fd17d3929eb3c10f8da5918cf519a6a5c9f7bd10e0b8bcd0f10cbdc1f5fdcb03f7d4e8d6ff0e90d5a1c1c705cae8949afb01a7f1cdc7d51486df93d8e90fe3e8cd85c3270bac04b9030200890fd2d5a90102f0c71c9e01fd000610011d8fc0eb0109a7dc30f5030300890e00060e0103000303030500050b01060401030302000d0101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block23 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨61,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block22 (.nil))
      15 1174 0x5f5ac8b0abb83c50edfe6d703588012f60303008903030303178e08a900821f00050a010b02a4010298ce8cb1a701d8e0a79aa35984dcec9b1996f7d59714e2beceedc314a2d0e9d6bf13a2f59fa8b712e387ba91b312c390c7c5f11283a2e2aeed1183c79880e510c3d9b2e9e10e84b4b8f6cd0dc4c6d3dfc90cc4eb89b1c10c84fda49abd0586fc9bd88504c78eb6c18103c7b2ec92f90387c586fbf548a08d88e108b2a7f1dd1691a3aecf9515d1b5c9b89115b1bed6eccf14f1d0f1d5cb13f1f5a7a7c313b287c290bf10f2e2c89dab10b2f4e386a70fb39998d89f0ef3abb3c19b0ed3b4c0f5d90e93c6dbded50d93eb91b0cd0cd3fdac99c90cb486b9ce870bf498d4b7830bd4a1e1ebc1270b9204eb030200892fc1d9d30102ed991edd03030089029feaf5a10108c7cc359d03030089028c00060e01030002001403aa0109bba8a5c50ea9a0b5d901bb9ef0f906a997818d0884fdece90cf2f5fcfd04f4b89d04f2ecc8b10598a8fbb10a86a18bc513e291abed028697d6f903e1fec2d508cff6d2e912abe6f3914fed9e9d0eabe298eb1399daa8ff06abd8e49f0b99d0f4b30cf5b7e08f11e3aff0a304f5aeabc309e3a6bbd70a88e2eed70ef6dafeeb0288d9ba8b06f6d1ca9f08d2b8b5fb0dc0b0c68f52af81af05c0a791c301c2e49aaf06b0dcaac3108ccccaeb14fac4daff0cb9e1d304fab1f1e70ed6a2928f13c49aa2a313e9d6d5a3028ddd80af0be9cda0d710d7c5b0eb12b3ac9cc757b2c7d30ab3a2e7fb0fa19af88f06b39e8dd50ba1969de914fd86be9103a18ce99d04fcf3d4f909eaebe58d13c6dc85b501eae2b0c102909ee3c106fe96f3d510da8793fd15c7ffa49159f4aae505c7ecbaf90fa3dcdba11491d4ebb50ba3d880fb1091d0918f03a3ceccaf0891c6dcc309edadc89f0edba5d8b301eda493d306db9ca3e714b7919eb502db97c9c10cb787e9e911a4fff9fd08b7838fc30da4fb9fd704b6feb59d4f21d008a7038a000703b501b3048703001e03b5013d8293e50a9daed08105c1b792c10fa1e3cedd0fcaa18ff9018dfd969d14ced68ed50692b294f915c88ed2a9078bead8cd02aff39b8d0c909fd7a90cb8dd98c5169989d4e111bd9297a10380ee9dc507f184bbd311d1b0f7ef0cf5b9baaf16d5e5f6cb16fea3b7e708c1ffbe8b03e68880cb0dc6b4bce704dfc0c49f0ebfed80bb09e3f5c2fb13c4a1ff9713ecdfc0b305b0bbc6d754c489970ab4f0c5b316d9898baf089ce591d303c0edd4930da19a90af0dc9d7d1cb17aa848de712ce8cd0a70491e8d6cb13c7c593fb058ba19a9f2fa9dcdf0a8fd698fb0ab893da971498c096b30fbcc8d8f30180a4df9705f0bafda50fd0e7b9c10af4effc8114d59cb89d14fdd9f9b906c1b5ffdd01e5bec29d0bc5eafeb902def785f10cbfa3c28d07e3ac84cd11c3d8c0e911ec96828503aff288a916f0cb80e108b4a787850da4bda5931784e9e1af12a8f2a3ef03ecceaa9304958bebaf0df5b8a7cb0999c0ea8b12f9eda6a717ea83c4b509addfcad904d1e88d990eb294c9b513a2aae7c304e686ede709d69d8bf54f20ea088303020089030306b703f50082030303030300039f000806010000030300050005040103030603000c0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_41Block24 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨61,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block23 (.nil))
      16 656 0x30311e50aaa00820303030b00061601057a010672010601000f74010590c3c7079aa2a907cfb5a30347d013d5030300890ed50aca8ffb10cff0a90301d6f122870303008929000c3d010893058200822cc4c2cf0102c8d71ff6030300890180b192850107da8637a60303008923001c04a2010681d4c511b09b05bc93d903518c13a4100006029701159609c0008203030009000b03f40106befe88e4f90daaebbbcafd04e5fcb6fae50bd1e9e9e0e901b3f993a6bd089fe6c68cc115f7c1abd8c906c6e4f4a2ad09fcdbcdd5af10e8c980bbb308a3d9fbeb9b0f8fc7aed19f04f1d6d896f30bddc48afcf70398d586acdf0a84c2b992e310f896d7b69b01c7ba9fffff0f9f9585cc87168b82b8b28b0bed91e1f7df12d8ff94dde30a9490908dcb10fffdc2f3cf14b5f49ca6d1058597e4f0b512dcf2cabcbd03ac969386a10faaefa6e8951696dcd9ce990dd1edd4fe8114bddb87e48501d787f6fae708c2f5a9e0eb169ad08facf306e9f3d7f6d70a9feab1a9d9118bd7e48fdd14c1cebdc2df270aff04f70302008908db82ad0102ddca1fa703030089030341fbbba7810185fdb6a2f56bb18b96ed0ce2e58ef11bcc89f2d55fce84eec94581d9e2c1018983d4deb559dcc1dab7019ddebcd6ab01839291caa324c3ebc2a733ad90a68b77af8ba1ff5ce2e095f701a0e4db91eb01899ecec1a32ad0a8b9a71083fdad9f5485f8a99362ef9d8cf704a0f784fb018ca4ecfce32dd6c6f4e701a0ffd4f4d942b1aeecdd27e583e0d56be6fedcc97ad0a3c0ad1c81fdb8b101b5d2aca945b7cda89d1690baa49f5a92b5a0933fc68a948b0183c8858fff54a0f28c810198a2ed87f568fbda83f7270898df369e030200890003db00070e01030003030303030008000a0601030302000b0101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block25 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨61,1,false⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block24 (.nil))
      15 336 0x30325b2259000820800050289010702be010ce9bab0e70101c8da22e80303008901efdb9ac893029ca1daeebf25cf9bb3975295dbd9c302b0f69d999f0ddd9db7cb66ea9e84a30193b0deaacf01a9d3febde501d69abee49102afa7bfb0e90c8ebfcf9501eaef818ef10297b5c1b59d20e381f9f54da9c2a0a11dc5c6a9894a8c86cfb501a399879c8d01cfdfc7c2b95ee0c8fa95018ba789a0c101e4b489ed990290faca93c502a79deaa6db0484eac5875d91eb91df0189d8abb88b18d9acefe7459fed9693019eacede2eb01caf3ae899701e196ce9cad028ddd8ec2d9178acf87b143d18faddd59f4afc0f30186baefe79f019cde8ffab52704da8f3ca60302008901f200071a01000100162001080b010752011034010d4601052e010916010522010526010c0601000000000303049702db0082030303030300030304150005040103030603000c0101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block26 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block25 (.cons rankEightThird11component_41Block14 (.nil)))
      27 331 0x3034ea90104c5d918b303030c00060296010182f8ffd6c5bd010cac03d10303008910000c060106028c01030306000597e3810103989c16b00e000610010495cdd30102fa9515f8030300890000059a88cef901cbb4d0fd01c2d5d7c50588cadc8901a8b8eb9d04eeadefe104e5cef6a90196faf8ad06c499fbef02f5c5fdf302ece784bb06b2dc88ff02d2ca98930698bf9cd7068fe0a39f02c18ca5a30283f3d39b05c9e8d7df05c189dea701f2b5e0ab05a6ecf1ff01d898f48301cfb9facb0595aeff8f03ae85809106f3fa84d506eb9b8b9d039cc78da106d0fe9ef50382aaa0f902f9cba7c106bfc0ac8504d896ad870189c2af8b0180e3b5d304c6d8ba9702dfaebb9906a5a3bfdd04bdf9c0df2776c00cb7030200890303000000000490c0afd9e6f501068202ed0303008901f2000c0401030306030028010109040103030400000000000800
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block27 : (⟨[⟨3,9,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨29,2,true⟩,⟨61,1,true⟩,⟨103,1,true⟩],231,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 174 0x52c01066501f70201bf6e028501bc04e704ba2402a04801d743070c0503f3020300001d00090e010b7101096b010a5d01930207082b0d0f09100f100c05010a0c040202011205039102031a0006018a01038502000c2e01060c230d01171709030c0107041e1f2a0512050214000017000524010000000002fb0201000900080e0107180103030080030307000107008102cf02010000030303030717001f01010e1001030302000d0101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block28 : (⟨[⟨3,9,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨29,2,true⟩,⟨61,1,true⟩,⟨103,1,true⟩],191,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block27 (.nil))
      14 272 0x30302000601810106cd7204100f01bb01e001cb010194200e02010e1400065501c828257601da01e00601963001942e030c1100110101053501d904010000570b04b7028e2802a601c15f01d8440401d83001f0300c06028e0c06040316240009360107930200060801920402030005019b01057401058b0301be0702bc1403802c046957010c11000744010c018e0106d7020005770106d60402000002f401c10395029102c004903101de48010a0000002c0f090e090104200b2a06010c2800090e010801000b4901030305af0401000003030303070004b502170f0116191701011824120f1a0c04020601120504b302030000030307000106008104a5020000030304a404023e00190101000100
      (by decide) ⟨95, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block29 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨29,2,true⟩,⟨61,1,false⟩,⟨103,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block28 (.nil))
      21 448 0x70101030100080196012badbd9d97010295a913ae030300890f0007018e01c5c3c50106ddef21c409000a15010aa6afcf8d0101aea80e0a000501a40107039e018000000195d3060006110195d2040204000568018bcb0200000303018bca04020c00087e01749304010000000700050e01056d01149b0401000006000a0601030303030705000d010108410114d4d696f3fb01018ca2dc01979a0e000627010501f701c9e2f3e701048af919e70303008906faeb80fbf10103a4e8940285f31c000e01f6014ba0aa8904e6c28acd01b6a5fdd505d1c7de99038cb1a4ed01b4a39eb103f7b6f8b9029fa8f1fd01b3a1eedf05cec3cfa3029ea7c2ab4699bbef03f4b2e9c3029ca4e38704dfb8bd8f0387aab6d30383a4f88b01ab96f1cf03eeaacbd702969cc59b05c4b5f2ef03eca7ecb33c8bdfbb04d7adbfff03eba6bce1029398b6a504d6ac90ad02fe9e89f13987d0c504d4a9b18901a48da49105bfaf84d504d3a881b702fb99fafb05beadd58303e69fcec702fa98cba901a28ac4ed3683c1cf2715bea53a8a030201c60006240101f4e8b6d5010d9dc42cd9030300891fd38689d3010ad2e2a003c5d0030300892000070101000303000000000700
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block30 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩],103,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block26 (.cons rankEightThird11component_41Block29 (.nil)))
      16 385 0x1000802da010702de010c01e80101da9098b4e90142bf09830303008917b7c3ccdd0ce1ccddf12792acd6a91cbcb5e7bd16ebb193b10c95baa4c526c69a9cfd1bf0a3ae9116c5a7f6db0befb187ef26a09180a71bca9a91bb15f995bdaf0ba39ecec325d3fec6fb1afe87d88f14e0f0cad70a8af9dbeb24bbd9d4a319e5e2e5b71494de91ab09bee7a2bf23efc79af71999d0ac8b13eed4f4d50998de85e923c9bdfea118f3c78fb513a2c2bba908cccbccbd22fdabc4f518a7b4d68912fcb99ed308a6c2afe722d7a2a89f1881abb9b312d6b081fd0880b9939102d5bddbdb2701c7be0fd20302008901dc0009700109080106018e01040100070196011489fb9b8762d5a9cd9972b199a4830331c706bf14000e220145d8a2b0cf2ebaaec7c90fbe8fc2c3032cb206a11400063601064801060100050e0103030303000538010a060103030000000001f180d8b89dc50111f3049b12000610013186caff01279af046c80303008903030011000908010303060003030407000e0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block31 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block30 (.nil))
      17 411 0x2191e8ff3699abe53ab4b9930374ac09b11100061c01060100092e0101a5d0f1d4d3d50123ca05ac0c0006120104003183f995010fbbe533dd0c00065f010c02db010401000802e7010b220103030603000602d50182030303030306000702bd010301000704010601000702a5010b029501f6aecd011bd004db08000510010318a4898f01049fef1aa80303008903c78fb19aeb03e0d49aeff70493ddee9a8f04ada2d7ef9b64a9ffd9877deee9ae9301b0f8bcd8ab01cabda6adb701d79fdb97fd01f0e4c4ed8902a3ee9897a102bdb381ecad03bd8b9295e903d6cffbeaf50489d9cf958d04a39eb8ea9902c09197d1f102d9d681a6fd038cdfd4d19503a6a4bea6a104a5fccecfdd04bfc1b8a4e929faa38fb143bf8ce4bd50a1c1cf8369e6aba48f019ceffecea701b6b4e8a3b302b68cf8ccef02cfd1e2a1fb0382dbb5cc93039ca09fa19f03a982d48be503c2c7bde0f103f5d1918b89048f95fae095049bf8afcadb04b5bd999fe704c29fce8aad270cdfcd2dca0302008901fd00080601000003030005000908010303060003030407000e0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_41Block32 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨29,2,true⟩,⟨61,1,true⟩,⟨79,2,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 154 0x1b50227262364442b521a01010a0501b302031300096f010c7f01064301ab0219520b0903080416270b3d0902010e0501a70203001700060a010738010832011a26040309023f23122c574802020e0f000745010197026b35390205290e32170623020c0502001300050401030307007a361901231d2e245d3c190815360e000000001700050401030308000000018302010a00130101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block33 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨29,2,true⟩,⟨61,2,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 144 0x629010e1b0701bf2a225a0236253e400c000010000504010303080300063001b301000670010c5a01053701870201030014790101b702452e4b071d1625540f0306010c0501b5020315000b2f01af010005080101ae0402000500060a01071401090e01990201000400050401030307000185021a132e1a05180a1e03230d1602010e05018302031b00150101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block34 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,4,false⟩,⟨29,3,false⟩,⟨61,1,true⟩,⟨79,1,true⟩],157,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 124 0x3010005560106b104010400064e010e7301000003cd0400060801cc040200060701af0100064501ae040200053d010400000002ff026601f8040c30271a40300709010c0502fb02031a000c1f0102cf0201bc53030a313305335d0230110c0502000015000c0c01050a018003030400030303030900470101000100
      (by decide) ⟨78, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block35 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨29,2,false⟩,⟨61,1,true⟩,⟨79,1,false⟩],135,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block34 (.nil))
      16 141 0x303030304000601a00104000200084101498f0401000006000c12010303070300091d01040002000619010ba902000508010ba804020400050c010300800303030600055501030002154c462a20270b723030010c0f000f34010a8502000003030a84040200000195c9badd01bad287b33e9bad910322d59449e20303008925000f0101000303000000000700
      (by decide) ⟨67, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block36 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block35 (.nil))
      16 155 0x30312ab040005080112aa04020000030304000303030d000523010f97040100000387a9d695af0148de09b911000735010f0c01085d010657010aee01ea008205fbfdb7ff010bfbe1248e03030089150006400105f089a3d30114afe232ee0b00082501019cddba89010fddcb2cd903030089039c959c96c70109dae1ef038da303030089002200050e0103030300030303030300000000000e00
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block37 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block36 (.cons rankEightThird11component_41Block33 (.cons rankEightThird11component_41Block32 (.nil))))
      18 106 0x55701053401030002000a4d0165e6b7e10155a4855ce7030300890303041100052b010f450105040103030800000001a7080005080101a604020005000f0e01061001030307000400060a0103030080030307000303070b001201010504010303040300080101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block38 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 172 0x513018001000601a4010001000501b601050701000000030008018a010801000519016c34018e2d19271b172b58200213020e10000a51010d4f0102b1020300054a01b004020000356c0d1713061e1c1723110d09010e1400072001053c4804030b12070d1001232448220101011213000b10010801000c01010003030299040100080005040103030400000001d5021d0c230214040b1206010a0501d30203001a00050401030307000400
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block39 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 399 0x30304000701a401c88ec30101b78e11ee030300890d0012038701030328bebcf1ef0101bcfd168d0d0008130108fccd87cd0104b6f826a5030300890f0008580108e7bdd6d70103d1f521d20b000829011cc5ca9b010ae58039c6030300890e000602a80109b2deaa87f301618d8601acd40d00092f01bbe5e6efd90102a3a79302ab860d000e01f30103a9d8f0e7010f81b542a80b000801da01028c87e9e34584aacf79a693c702f4cbbbd302968bceaf4f888f9b0183a9f89302fecfa09f029b8dc0d5548a81c10188abeab90383d192c502a591a5a15e8de68d0192afcf85038dd4f79102b998eeb97295afa501a6b7989d03a1dcc0a902c39cd3857c9993f101b0bafce903abe0a4f502c89ec5ab01819b869701b5bcef8f03b0e2979b02d2a2a9f7018b9eeae301bfc0d3db03bae5fbe702d7a49c9d0190a0dd8901c4c2c68103bfe7ee8d02dca68ec30195a2cfaf31e0efe5270cc4883aa3030200897dd9b2e38b0107de81a40485fc030300890000000001da000c0601000000030005040103030400000000000800
      (by decide) ⟨41, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_41Block40 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block8 (.cons rankEightThird11component_41Block7 (.cons rankEightThird11component_41Block31 (.nil))))
      17 238 0x4deba7d32e93e3ed4cbbe5e70301a7d20ae512000761010926016295dd0125a505de030300891c8fb3ed010fcf8637bb1600063b010a69010701b1010f01b50102d5bdbaa51ae6b7fa8b08f7bda8d90302dd8510a11500065801060100053001067a01030100070401070003031de4d5c10cda888f10eee9c50304d9e418b703030089000000001e00052b010002e095c7810110be03cd0303008901b0d69ba3f9010fcaf727d61b00062a010300030303030300000001fb88df016cef09a2030300890697be8f970105cba8c4028ce403030089030304000303042f0008010105040103030603000a0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block41 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨29,2,true⟩,⟨61,1,true⟩,⟨73,2,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 156 0x1df02000c5701292738060a3e1c0846110f070c000b6801d101000633011201810101b103392f1209557c3d021305011c0e00000003030800000001b31b000c50012602340c2a5116434226040b000511010d0101831c20173203031b06010c0e00093b010197020418030511190604081a045e140301011005019502030000019302010020000504010606010303070003030707001a0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block42 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨29,2,true⟩,⟨61,2,false⟩,⟨73,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 164 0x1e3021d6e2a030a1f0184180a030a0501df12000d4201d5010005080101d404020000030308000a7901092101b70220034617064e0d0a0d43230103030e0501b5020316000a4e01019902322a04192f1a1802142027020c05019702181e1b2616300731101404010c050195020500000190150743093201bc42023f09010c000000030308000000019502010045000504010606010303070003030707001a0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block43 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨29,2,true⟩,⟨61,2,false⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block42 (.nil))
      16 97 0x81801080100075001030301dd0405000852010d4c013b3637350e2201442d12246c36010e000000133d127415140704710b041d00051001170f343154673060210309040c0d000b1c01019d0201000500070601030303030705001c0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block44 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,4,false⟩,⟨29,3,false⟩,⟨61,1,true⟩,⟨73,1,true⟩],201,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 141 0x30303030005140104f702000e1401050801ff040100000500090c010c540105480102fd023c018e3040341f333a40300b060c0502fb0203000002f10240327b32080a01a4111c550c0301010e0502ef0203000032000816010303000002e7020100000a000501010300800303040002c1020d0547373d161a082901cf50010c0502bd02031d00430101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block45 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block44 (.nil))
      28 226 0x3030290edf9014be909e9030300890f0008018f0105c7a4ad013fad08fd030300890d00067a0127d7020005080127d604020400071e0106190180030304000500091001e904010004000601b301054b010681040104001a010108230157f7b59b01a180f1d535d5d0c70325c1ed4cdf030300891700060a01085c010656010af3028a00820acca6c9a9010b8edb25c9030300891500063f0167f6bdb5011492bc34f5030300890e00052701aceeac9901118a8830af0303008902aa9393f1a10109dedeed039da403030089002100050e0103030300030303030300000000000e00
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block46 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block45 (.cons rankEightThird11component_41Block43 (.cons rankEightThird11component_41Block41 (.nil))))
      22 111 0x65701057f010001000a4d010488abc30101c1d40cae0303008921aff8d0f7015ca5a060c6030300891d00057a01051a01113401c904010004000f0e01061001070e010e18010530010193040100000303030300800303070003030713001a01010504010303040300080101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block47 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block46 (.nil))
      18 186 0x671010850010b71019301000a750101070081000003bb0800061b01ba040200000500051101ab04010300070191018d0100065e018c040203000c018c0102910200063f019004020300051a010a16018001000b6b01066f01060e01af020200094b01000002c5020500053601c40402000003030303080a000724010800092425090c443315244824010c0f000c0101072601030302ab040100070005040103030400000001df0201000b000504010303070300060101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_41Block48 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block47 (.nil))
      23 381 0x3033bb4d39363a1c89f01b2fbb2b701dae8a7c304bfacdf2caca1eb7c868c8301a3f3818f0386ce9de510f1ced160cbb8e90188b8adf502cfd8f7b102f7c5ecbd29d692b551c387c101e1eeaac90289db9fd502d9b589ed0381a1fef901aaf9849501d2e5f9a102a2bfe3b902caacd8c5018fbeb0fb01b7aba687028785909f02aef285ab58c98ac70180b5ffd301d08fe9eb01f7fcdef73d8eb7ad64fbacb901b4d596d101dcc28bdd21d3e49349c0d99f02ac9bf5f527019da112ca0302008901c3001201ca01030309fd85ecab0103a7fc27ea030300891100086401059288ccc70102f3aa24b40b00093601e6978f0102d4cf22c803030089030307fdee0780008216000a710104b5d5d79c950148e9a701b3ce0d0008150110acb0acbf0101e5f19c02b78c0d0008190107490182e7c381010bae8644fe0a0008240102bdf9e0d5010ad4ef3f88030300896efc87ffbd01068ab3c4049aeb030300890000000024000c060100000003000504010303040300080101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block49 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block40 (.cons rankEightThird11component_41Block39 (.cons rankEightThird11component_41Block38 (.cons rankEightThird11component_41Block37 (.nil)))))
      21 203 0x303008003030409000501010701c7010501010301000b010108018301080100064f01f30225018118020a03650428450a0501f1025e0c37480a2a48071b0101010c0501ef0205000000000733050a114e010b244227040c35000710010303030308000303080900095f0101e5026a2b022c07020c301830100602010e0501e3021b12101531210e190b250a0501df020500270005040103030400000001b502070506060406030b0a0e0d07100602020102120501b3020300220005040103030703000e0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block50 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨71,2,true⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 215 0x5660107018b010508018101000c3201071e01c301000e3201055d01800303030006140102e9040104000901b401073f0101ff0401000500081001052f0103030303000704010700030305bbfca306ebf88d02a3fdaf033f8d099e1500062c01067601062b0101bfa9f5c10113fc04c20303008902fff6b1a5f90112f0e731dd1a00061e010300030303030307000543010ac7c699d79f0101ab890bcf0c0005130103040008c7b2eaa30112b6c42b910303008903caa8e1d0d70108e3febb02d0f70303008900250005040103030403000e0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block51 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨71,2,true⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block50 (.nil))
      16 439 0x200061f01063f010615010000279f0400050801279e040204000503a6018000001c8905000511011c880200082a0110ef020005080110ee040204000e620104ed020300051201ec04020300062c0105b3020300063f010502db0106b1020000030306b004020000540e0c081a110b7023720a0019000b0e01ef0401000400091601059f040104000c02ac010602920102fb04010000000009aad6cd9b950126d306da030300890303040014e7b9f70102f6c225b70303008901d9d4eea58301d0e7e1d58f01bf8dc8b5a701b6a0bbe5b30189fefcd5ef018191f085fb6fb7d6e69366caca969f629483eea559a6f79eb147ccddfec93edfd1aed512be929f9109d185cf9d029a87cfc4e502919ac2f4f10195a3929699018cb685c6a57adbeca6bd71eedfd6c945cda0c7853ce093f7912b85fad7a92298ee87b51de2a7dfbb14f59b8fc7039b81efdf029cbed8b59b01f09d99a5d701e7b08cd5e301d5d5f3b5fb01cce8e6e68701c8b2a0be8d01bfc593ee9901adeafaceb101a4fdedfebd01a0c7a7d6c30197da9b86cf0193a3d4ded52708e3c640eb03020089028c000c0601000000030005040103030403000e0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block52 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,4,false⟩,⟨29,3,false⟩,⟨61,1,true⟩,⟨67,1,true⟩],233,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 120 0x90c010c3c0105300105c1020300050a01c00402000400054801059b040104000a320104fb0200061d01fa040203000641010c1901048b0200050801048a04020000030300800303040d000a0e01df0100070e01000100050801d3040100000303030304cacacb01509e0ef0030300891600430101000100
      (by decide) ⟨116, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block53 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block52 (.nil))
      24 211 0x30305c2e5eb013fe80aa0030300890f00085c010601b801050701d9010005210155d80402040006350114e70401000006000501970180030304000abd02000003030abc040210001001010a1001080a01085501064f010889fa92fb010aa99f279b030300890f00063e0170eee69f0112a2ac379d030300890e000526018fbdf1e10111859734d9030300893ca8a9fee30108f5dbaf03afb203030089002000070e01030100051f010301000523010303018c86e2e50164c79364e30303008911000606010303040003030400000000000c00
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block54 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block53 (.nil))
      14 334 0x3037eb18fa7d931e4ffb7dd50d7a8aae5048b98bae901adaea383fd60e29394817fd4bc87893388ac978d0ce2a49f8f78a0dd829301979385f59b4ac6f6859f3bdfb7fbb301a79df0deb70e85d0febf79c489e1c30199d9dfb3fb4d8dcfc3ff6bfff8b7871fb3e8c78b10ccaabd9f7c8ae3a0a3019afd8c93ab4eb0fca3af288af4abb10193c9ad8eb501b2bbd681bd65efc691c157888887d50abbf897d929aea18ae10194ecd9ede56ec6d1f5e721fac285eb40eceaf8f301acaba3dbf70186859be3f939b98bf3fd139383fbff276fdb13b20302008901da00080601126a0108560109200101000200092b0100800200103e010397020300051201960100083e01084401091f0101000200073e01052d01040100052101040003030400000002b10a0005080102b0040200000303070900071001060e01030303030005040103030703000e0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block55 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block49 (.cons rankEightThird11component_41Block48 (.cons rankEightThird11component_41Block51 (.nil))))
      19 181 0x30302000804010303060300085401b90201030005018801030100074201ef020103000801800134116c210133062e6c212e030c0d00050101053701eb0100060d01ea0100053701e10100061b01e00100083701050d01ab0401000004c50700060f01c40100061c0104950200060d019404020000048d0700061b018c0402000400081b01e5010005080103e404020005000504010303040300071701030302b704019d0201000303019b040310000b0101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_41Block56 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨59,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 158 0x303030301ea01ac008203a0d5f101028a9c10f003030089180008410101ba019e00820600083b01050100051d01060100063101dccea90132d207b5080015540105480100000200060101030100072001050000000499ffd0d10128c406ef0e00061c010500030304000600061e0106004dc9ad012aee078e030300890e0006080100000303030306000303030b00070b01010500810400170101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block57 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨103,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      21 277 0x303020005060105290107000303008006000801a5010aef0401040006019d0104e9020005080104e80402000006000501b501800303050005000874010dccaae90df8e8e70e81dbcd0343ae08c60303008915000a1c0108bdb5b2ed0106aafd1cae0b00073e01100101000fd5c5bbbae5012ad505fc030300891000061f01069101cd00825ca1cf8dbd0128aaeb41d811000a5001030100052a010000030300003281eac30114fc04970303008973f59debab0113e9d52e871e00062201050002000606010303030300053d01000016c998dd01018abe0ae1030300891000062d0104e4e8beb30108eae31edf0303008905e791e3f98501078df68f02b88303030089002200090801030305000303040000000a00
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block58 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩],103,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block57 (.cons rankEightThird11component_41Block56 (.nil)))
      16 277 0x3fac8fb1f33f93aeeffd2fabb78bdf030199db0bb8150012270137a8f293f347c6f3db9d17ecfbf3df030189d80b831500073a010501e801060002000730019601c100820491f8c101439908950303008912000a01960102abcbeb01238b05f30900061c010601000b7f016ec7eba6ed01119f0491030300890e00080196010601000901920110cdf6c106bf8a8f199bee850339fb07d9030300890e96afa50104fdd119c51f00082a01000055c4a5dd011ca105b00b0006170101fe01ac00827e96e997f5011adc883b941100062f0104000303030500052b0100000303000001badfb38b010df203e203030089439fbaecb3010d918629bd03030089030305002700060601030303000303050700140101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block59 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block58 (.nil))
      14 149 0x30303030605000601a60182010005660109019201075a0107560109c501d7008222d0f59d01599e08d10f0007370109190108bedf8301349006cc030300890d000624010300000300052201000057f8afd4d5011acf04d00c00062601030303030009280100000303018072008207a195e8bb0109c5d61fad030300891800080c0103030600030305000303040b000a0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block60 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨83,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 183 0x11d2d9cbb306a39488dd159781b7df030487fc13810303008919000601b501055c018001000a01950101b9020242011112020e141355020101010e0501b50203001800081001052d010303030300070401070003030aaa029a00820795cad3013ca408841300071c01072201051c01d5e4ee8501259f05d00900062501030303000303050700072f0101b8018200820d9b95b78b010eb4eb269303030089030304000303050003030420000c0101050401030306000400
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block61 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨29,2,true⟩,⟨59,2,true⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 835 0x16e291990101b5fe0dfa030300890e00051e019f9b910101a4800dac090014069b010ddcd1e501059cba1cd103030089229cb2a7c92594f4f4dd2b85fa8f852dfebcdc993cd989ddfd3fd1ccab9145c2d1c5b948bb9492cd01aeb2f6ad8f01b1abb8faa301b79cbe94cb01ba9580e1df01c8efcde3c302f18ec8e708e293e38f0bdad6b0a334f1fae8bb37eabdb5cf3ddbc2cff740d4859d8b4faed29eef52a794ec8358989a86ab5b90dcd3bf01c188beee8101c48181bb957b84edcd03f3c7bae112ce94bcc515c6d789d91bb7dca4811eb09ef1950184a8818bd70187a0c3d8eb018d91c8f39301908a8bc0a72d8aebf2f93083aec08d0195fb90dacf270fd5af31cc01e2000802930106028f0104c58bc6d70144e709ae0303008901ed94c79c850101ceb5109b1a00061201029bf1acc7ef0104eb9f1c8a0c0006048f0148cba288eb7c86b0eac71a85ccc68f4dc0dba7eb0185f1a3a8c701b9acb28aa357abcde5eb018ae6dcc7c74088e384bd73c3f1e69911c38dc1e144fe9ca3bd7daee4a49901b0e9f385f54ee98ee1bd0182a49dc3992f83e4fbe162bef3ddbd3e8fb98533f99e9ae16ca9e69bbd019fe4f4fd993de490d8e1719f9fbabd26c1a5f7b359fcb4d98f01c0f2d29cc72bb6df96b363e7a7978f0197a2b5f8eb35a1d1d4b368dce0b68f1dfee6f38551b9f5d4e101b8b093989922f4a0928501a18da8b6eb0bd1b5b0d70189eabdd5bd270ec1de30d101d3000c01e8010d92e0810104c6951bc70303008934d4a1b8f5319c91aca92aabf1939126f3e186c515db90c7c912a380bafd0bb2e0a1e507fad09599069ec88ef302e6b882a701c4ed99d0ff01c1b589c4b301b09cb985b701ace4a8f8eb01a5f488dfd301a2bbf8d38772aa97a2df6ef28796936881e6fcfb64c9d6f0af53b186b1b34ff8f6a4e74988d68bcf45d0c5ff8343f4bdf8dd40bcadec9139cc8dd2f93693fdc6ad24fbad87b121c39cfae51ad2fce1cd179aecd58115bee4cedb1286d4c28f0b96b4a8f707dea49cab06829c968502ca8c89b96e848393270dd2bf2fde0302008900000303000000001ee9ddcddad10158d70af901f30008130110c2a4faf7b9014fef0ac8030300890f001006010303030306001395a2e90109e2b22bef0303008914002f0101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block62 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨59,1,false⟩],381,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 547 0x3030200090286010903fa01079d96b4bdf303e9cfa8d8ff0a82acf3a6b706cee5e7c1c302ccee8ee09f0c9992e592cb05b284cdc8e301febdc1e3ef06e4cfecfd8503b188e1989109c9e6abe5c906969fa080d50294a7c79fb10be0cc9dd1dd04f9be8687f501c5f6faa38105f3c2ddfba902bffbd296b508d8d99ce3ed05a59290fef901a39ab89dd50aefbf8ed0810488b0f7869954e9eba1a505bafc96babb0287b58ad5c708a092d5a2ff04eccbc9be8b6ad3f0dce70ab6f8c78f9303cfeaafc5ab1ca3a3e0b70582b5cef9cd01ceeec394d907e7cc8de29104b48581fd9d099a97ad96b305e6d0a1b1bf0acce2cccad5270d9e06b801ec00070281010908010801f60104eefcf1c4cf72ed819eab06accea481c302b0beb3db9f09a7f188fbab05abe198d5870ae5c2bbb89f06e9b2cb91fb04ebaad2fee96f9ae2d8c506a8fc85bbdd02acec9595b909a49eeab5c505a88efa8fa10ae1f09cf2b906e5e0accc9504e48695f39d67f6a5ccf906a1d7c8b09102a5c7d889ed099cfaada9f905a0eabd83d50adacbdfe6ed06debbefc0c904e0b3f7adb764a4878793069e85a9eaab02a1f5b9c4870999a88ee493059d989ebdef0ad6f9c1a18706dae9d0fae304dce1d8e7d160d1e8c1ad069ab38ba4c5029ea39afea1209ba2eb8f09d68cb5f4cb07d884bde1b9270ca606ac0302008903030301f000060101050801051001030100081c0103030200080c010303060003030600010400810c00230101000100
      (by decide) ⟨190, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block63 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨59,1,false⟩],333,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block62 (.nil))
      20 818 0x6b7b2d901428a0db103030b0005028d01ae03810082030304ee03bd0082030303000012000702810115fd958fd9f11395dbe2d0e50dc6e988becd0adfafdbb5c11392b1ffb79510aaf8d2ae890adc85f89bf107f4cccb92e511dd80b7a5e70ef5c78a9cdb09a6d4b08ac306bf9b8381b70ef29da7838b0c8ae3f9f9ff06bbf19fe7e703d4b7f2dedb099cd786bdd306b59dd9b4c766aaffa2af14b792d7c8b306b1f3f69af703cabac991eb14b3e8f4aee311ccafc7a5d704fcc2ae89c90295898180bd12feb7ac9db51096fdff94a90291df9de6ed15e2c6f68cf11093d49bfad90dac9aeef1cd5cadd5d5bf14ad95adfbc30edea2d3e9ab0bf6e9a6e09f15df9d92f3a112f7e3e5ea9506a7f6ccce872708ed04f301ed000602a5011002ab01090a01090e010401000702830106010008028d01e3ff95a4991f9387ca9d0197f1bbb0a507d5bbfcf0a904828cd6e2bd0abfd798a2c10bb8b5cc88c905f3c9beaecd039193b7c1cf09ceddf981d30ac7bcace7db0582d09f8ddf01afa0f8fff307ecebbabff708e5c9eea5ff03a0dde0cc8309edf2cb96bb04a986bdbcbf05a1e4f1a2c70bdfafb2e2cb088c808cd4df02c793fefae303bff2b2e0eb09fdbcf4a0ef079b86edb3f101d69adfd9f502cef993bffd098cc3d5808105b994aef2950bf6def0b2996d86d4fea107aad196bea504c89b8fd1a70b85e5d191ab0bfec484f7b306b9d7f79db703d7a1f0b0b90a94ecb1f0bd07b2b6ab83bf270fb206d901ec000c0284010601fc0105000003000501f60103030303060005f6b7d4f39505ec93aa8c8905d7cad4bdf105cda6a9d6e50599f0d3d3a9058fcca8ec9d04fb83d39e8504f0dfa8b6f904ebcd9383b304e1a8e89ca704cce092ce8f04c2bbe7e783048f8691e3c70484e1e6fcbb03f09991aea303e5f4e6c79702d5f88fa3ef02cbd3e4bce302b78b8eeecb02ace6e487bf01f9b18e848301ef8ce39cf701dac48dcedf01d09fe2e7d301cb8dcdb48d01c0e9a2cd8101aca0ccfee901a1fca297dd6ec6cc94a164a2a1ad954fd9cbdefd45b5a0f7f140a38bc4ab35fee0dd9f21b68b8f871791e0a7fb11ffcaf4b507dba08da902c98ad9e3270ec206cb0302008903030300030301f400230101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_41Block64 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨59,1,false⟩],295,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block63 (.nil))
      15 625 0x30303030405000704010601001002c4010d02aa01078a03f9008206000602940103fa038f00820303078603d500820303030012000902c701fabb8dbfe903c6af9bd5bd02de97b880e502aa8bc696b925d08d82dd14ddebffce8113f5d49bf9a913c1c8aa8efd08f1aebefeff08bda2cd94d307d58ae9bffb07a0fef7d5cf059cc3bec1f304e8b7ccd7c704809fe982ef03cc93f798c312df95a1fdab12ab89b092ff11c2f1ccbea7118ee5dad3fb0f8aaaa1c09f0ed69eafd5f30dee86cc819b0db9fada96ef02e9e0ef86f102b5d4fd9cc501cdbd99c7ed0199b1a7ddc114819dd2ffb513cd91e1958912e4f9fdc0b112b0ee8bd68507e0d4a0c68707acc8aedbdb06c4b0cb87830690a4d99cd710acb2d2c2a90ff8a6e0d7fd05a88cf5c7ff270ab8058a01ed001402c6010502b601063b010303030604000b02ac010ae1e89b0145a20dc003030b0005028f01c20384008205b3ee910101cfe817b2030300890014000702810103c7f5aed88314f687e9dd8f0bc7e7a5c5e706f0d783ba9305c2a8b690cf6b989484fb0dc29aacfeb308eb8a8af2df06bfc1f9ecf501e8b1d7e1a10ebfb3f0dad909e8a3cecf8508b9f581a5c103e2e4df99ed10b9e6f893a50be2d6d687d10caedb9096d907d7caee8b8514aecd8784bd0fd7bce4f8e90ea98e97cfa509d1fdf5c3d123ddb1aca911d1efecb1b50fa6a7dbabcb0acf97b99ff701a0f6f588cf12cf89b08ddb11a0dae2e4970cc9cac0d8c3039ba9fcc19b14c9bcb7c6a7129df4a6c0bd0dc6e484b4e90498c3c09dc115c6d5fba2cd139b8dea9ce30ec3fdc8918f0c98b5b78ba52709a404f803020089030303030300030305000000030301ff00130101000100
      (by decide) ⟨147, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block65 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨59,1,false⟩],271,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block64 (.nil))
      14 910 0x1a0aaf8adb50109ad04c00b000b02b2018f03ad008209bce0d50102b4e719ec0f000d058001bcd4e7b48f0fe9ede1e3ab0cbcec8be0e301e2d1bbaeff02b5e789d98b09e3808488a706b5feae85df0de397a8b4fb11b9e3e5ccc906dfc9959ae503b2c7bf989d0adfe0b9c7b90bb2f687f1c558dbb7bfe10fb38dac9e9904d8f2dbecb511acce979cbd06d2b3c6ead903a5b1f0e8910ad2caeb97ad0ba5e0b9c1b94bc5e98fd50fa5f7ddee8d04cbdd8dbca908a2a9cad3f70fcfc2c583930ca2c0ef80cb01c8a69ecee7029bbbecf8f309c8d4e7a88f069bd391a5c70dc8ec8bd4e3119fb8c8ecb106c59df8bacd03989ca2b8850ac5b59ce7a10e9c81d9feef03c1e789cd8b0798b3c6e4d9270de605bb01ec001402b401079c92b8b4ef01098304b9030300890f00070297018603a900820988ae8f0102a9e819c80f000c02ce01059ba1ce98dd0debabd393e10cd18dea8ab902e6e5fc868d0982b4aeeec111d2beb3e9c510b8a0cae09d06cdf8dcdbf101d8e4e5d9db0aa8eeead4df098ed181cbb711dedb86c6bb05bff7c6afbf0e9081cbaac30cf5e3e2a19b038bbbf49cef0d8e9d87db8703a3f599d6db0289d7b0cdb30ad9e1b5c8b710f5afe8b0eb078b87faacbf05f0ea91a3970ec0f4969e9b09cbe09f9c85129beaa497891181ccbb8de10797a4cd89b50db2f2fff1e903c8cb91edbd02aeada8e4950afeb7addf990689a3b6dd830ed9adbbd8870dbf8fd2cedf03d4e7e4cab3119a85e0c7cd07afddf2c3a102bac9fbc18b270da705b301ef001902ce010902c4010601000b02b4010180f2e782c10108bc04b3030300890f000602970104de03a4008205c0dde1010297c819a60303008900150007028301089789f695f309e5e1f8e5ff0d8391fe86970ed1ea80d6a303edf1f2c8ff05bcc9f5998b08d9f9fab9a30aa8d1fd89af01d9a5f0e2c503a7fdf3b2d106c5adf8d2e9089485fba2f5109dbe88b3b111ec968b83bd029c95f585f503eaedf7d68107cb8e8199c90999e683e9d50cb7968989ed0e85ee8bd9f903a1f5fdccd504f0ce809ce1088dfe85bcf909dcd6888d85018da9fbe69b02dc81feb6a705f9b283d6bf07c88a86a6cb0fd1c293b78711a09a96879301d09a8089cb039ef282d9d70dbcf691d0cd0f8bce94a0d912a8fe99c0f1018aa680f39d0ba8aa8fea930cf78292ba9f04a7d68693b5270cbe05ac0302008901f3000510010001000a0e01050101030500000003030008000504010303060300100101000100
      (by decide) ⟨135, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block66 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨59,1,false⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block65 (.nil))
      20 69 0x3030200124801104601062001061401030304000400163a010d24010b10010c180108160105010103050200061a010504010303060004000e1001030302000d0101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block67 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨59,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block66 (.nil))
      16 397 0x30307f9058b060009018101d203e7008203031ae305df0b00066d010c0183010ced908d011681069803030b000d02e601093201061e0105000303040500070401060002000802be01063c0103030603000902b2010802ae0108c504f1008206000602980104f503d3008208fbddff0102bfaa1c8f030300890000000018000802860101de89d8ce9d7ea7c3dcd10ee1a2cb85e90e81c0b6949d0aa2d5cddca109c2f3b8ead50883af8f87bd07a3ccfa95f106f3dbefdd8b0693f9daebbf04d4b5b188a703f4d39c96db15e8b3dedf0ed8c5cff9c30d9981a696ab0cb99f91a4df01fcc0eceeb7019cded7fceb0effd9dfa6830e9ff7cab4b70ac18ce1fcbb09e1aacd8aef08a1e6a3a7d707c2848eb68b07929383fda506b2b0ef8bd904f2ecc5a8c104938ab0b6f5349fc7fef90ef6fce499dd0db7b8bab6c50cd7d6a5c4f90ca7e59b8c930bc883869ac70a88bedcb7af09a8dcc7c5e308f8ebbd8cfd089989a89bb107e9989de2cb2713b405f8030200890303030303000303050001fa00060401030302000f0101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block68 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨59,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block67 (.nil))
      15 495 0x5e6b689015cf211d70900062d01049703fd0082030318ef06ed0c001202b4010cc7ded70116a206bc03030b001203c9010801d70107a9b4cfc706a68a91b3049fb5958b039c8ad6f7089bbca3e3079891e5cf0591bce9a7048e92ab9308d4c08df107d195cfdd05cac0d3b504c79695a109c6c7e28d08c39da3f906bcc8a7d105b99de9bd019ad186f517a6c8e108a0d7d089079dad91f5028cd8db910189ae9cfd0992dfa4a5088fb4e69102c5dcc59f01c2b2878b09cbe38eb308c8b8d09f03b7e499bb02b4b9dba72de4deff09bac0a4bb03f0e883c902edbdc5b566e8c98d09f3c48ec904a9ebedd703a6c1afc307ecef92a1271bbe079501c5000601e8010f01ec010704010600030307af059f00820a000601c80104a903f50082030319a306b50082030f000701c3010801ba0108decdd7028f969302b1a7cb09a2f0c70397dbf30a89a4ef0aabb6a703dbfee334a38107a5ebfd07c7fdb578c5f108aeb1dd01defa9902818bd108f2d4cd0ae1ced50492979104b4a8c90ba5f1c5059adcf10c8ca5ed0caeb7a505deffe102b7a3ff09a8ecfb09cafeb302fbc6ef0ab1b2db03e1fb9704848ccf0af5d5cb07cdf9e97ec2a501a0d3dd08929cd904eac0f70bdc89f308b4ae912716ab06b00302008903030303030003030500000001ae0006040103030200090101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block69 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨59,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block68 (.nil))
      18 461 0xbff858f03d999dbcb03cfb2cf93079ccda5cf03b1fda9eb06ff9880a706f5b0f3ef039eaf90fb0584fcbc9901adfad9a501a493cced04f1aea3a90186dea7c504d3f8fe8104ca91f1c973908ed52ebeb7cd03fbd98e8903f1f281d11af09edd03d4bcdca907a1d7b2e50797f0a6ad03c0eec3b905a7bbeed701d0ba8be301c6d2ffab0593edd5e701a99dda8304f6b8b0bf04ecd1a4870195cfc19302fc9cecb106c9b7c2ed06bfd0b6b502e8ced3c104cf9bfedf789a9beb02dee7c789271de408b901c3002001e40101f8b8b5c7078a9cc5d301ddb0f4cb06ef9584d701a7a1f2d306b98682df018c9ab1d7069dfec1e304f2e3cdc1029cade4fd04d7dc8cc50281a6a48104a1cd8acd01cb97a2890486c5c9d101b08fe18d02ffa084e528ea9ca102e498c3e90de2dba502ae89c1f107bfedd1fd02938280f507a4e6918105f9cb9cdf03a395b49b05dec3dbe303888df39f05a8b4d9eb02d1fef1a7058dad98ef02b6f7b0ab018bdcbc89069dc0cc9570d4fb8d0682b98b9904d79e96f70280e8aeb355cdba91271e8d089403020089030301ca001148010b1c010c120105000303040500070401060100050c01030100091401030306000303050008000a060103030200130101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block70 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨59,1,false⟩],149,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block69 (.nil))
      16 579 0x303020008140103030603000e34010a1201e00ab70300051201091c010bd707a80082060010029c010c0296010edd0a9d04000f029a01a89381f8c57091d2d39906fdb690c8a10a8488afc2e504a7fcade7d907aececce29d02fd9fbcb7b50683f1dbb1f902a7f183dfa305aec3a2d9e77d9492aeff0483e6b1a9c308e6adfdeea701aeaccec8fb07bbd18cbe8303cfdd98d76680d5cccf03ecd2f4c79309f9f7b2bc9b02c1f68396ef07a4bdcfdbd30aab8feed69705f9e0deabaf0980b2fda5f305a4b2a5d39d08ab84c4cde103f9d5b4a2f90780a7d39dbd01a49bd1c2b104aaedf0bcf50ab892aeb1fd038090ff8cd109e2e3f5d9eb02aae2c6b4bf08b88784a9c7018085d5849b07e2d8cbd1b52ad79cac89078daa92f9a32713c9079601e9001c029d010303118a0a8500820303030b000902850108cde9a5f4ab088fd1fffbf70793a3b48b8f06d58c8e92db049e97d0b8d703e080aac0a302e3d1decfbb02a5bab8d7870286aee5daed01c897bfe2b94be8f3f1d10dd1cdf99d08c8af86ddb9088a97e0e585078de994f49d06cfd1eefbe90adaddd2a4b10a9cc6acabfd09a097e0bb9508e280bac2e106ab8bfce8dd05ecf4d6f0a904f0c68affc104b2aee5878d0493a3928af303d58bec92bf02d8dda0a1d7029ac5faa9a30ad5a3b38dbf0a978c8d958b099addc1a4a308dcc69babef08bdbac8afd507ffa3a2b7a10782f4d6c6b906c4ddb0ce8506a5d1ddd1eb05e7bab7d9b705c8aee4dd9d2714b70785030200890303030303000303050001fb000a0601030302000d0101000100
      (by decide) ⟨74, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block71 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨59,1,false⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block70 (.nil))
      14 85 0x50e0108018701820100051a01154401060101162a01060100073f01081401063101050002000c060100000000030301dfa8c7c5ff010dc103fb03030089030305000303041c0005040103030603000e0101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_41Block72 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block71 (.cons rankEightThird11component_41Block61 (.nil)))
      17 363 0x7f3fbf28f01339e06cd0a000e180117ecfbf3df012df206ae0a00063001063601060100050a010303050004000806010802ad010c938cf1010287ec1097030300890e000a029f010601000b029b01218abaf8e9011eca05cc03920303008903030dc4eebd0107b8c21f9c030300890195edc0eac114ba96f1b501a3c1c6cefd228e9cd5f101bee9d297f53db6a89ee903c6d694c14b8aae83a56eec99fad701b6aff1e9bb7cc09fdf9301c483f7cdf70197e8aba88b16b581aeff01a5bcb18cc724898793bb20e9cc9b8368ada489e72ebdd1ffbf7681a9eea349e5ddc8b70191a9b5b79b57b9e3acf3019efdbb9bd701c2dfa7938941abfd99fd07bcab8fd54f8082feb922e4b6d8cd6aa88ec7b130b8bcbd8977fc94abed019bde80a39f1aaad6aa9301a9b28687db27fedc8ecf4be0c886810193a49ff4e501b7868bec972716a9c8368a03020089000001fd00060401030300000005000908010303050003030407000e0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block73 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block72 (.nil))
      17 341 0x30303030605000602f6018201000a3001030100072c010601000f320113c1c4990103979c128d030300890e000a02b0010601000902a40110028c016ca3d8eb8e9f012e94069b030300890f000602810110d8d1c50106f9ab22d50303008964f1f5dab909ced2e0fd1bff8ed5f50189d2edc4a95390c2b4dd01c0e4a1a3910a9ddbb09977f1ba9ecd4a9fe8e1ef01b7f3c7d0a301ad81ddab6f80e0cbdf38beb5bc9301a69294aac701b8c2d09fbf5d9fada68314fbcef0db0182cfaddf8f0194ffe9d48739dcc6dacb039a9bcaff70edfab9b301839eb6aeab27fb93b4ef01c3a0c3e08167fda0e6c57aaddcdbbd1f8ab9e28101b1bf90baa5569bedc0e968cca9b5e10da986bca501a8ceb6e7b74dab93edfb5fdbcfe2f304b8ace9b7019fdddd94c944baba9b8d16e8e8deaf2714ec823c860302008901e7000c060100000003000908010303050003030407000c0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block74 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 257 0x303030307050005018a010301000704010701000501a90102d701e7008203030e92f4dc9119f1fdfebf39d3c0ce95034af209e21c000601c901000002000658019bb50106f9a520b1030300890c000a01c10106fce9a6bced0127f906e8030300890f00075801df02a5008229fcccda850125e1f14b8110000758010833010539010303000000004baaacfb01178404e303030089018a9cc1fde30115e3c834cb1f0006250105000200060601030303000303050700054c01018ecfbca50101bfa50c0a00052701062d0102c5e7b1e3010ff4b1288a0303008903e7eed2b58d0109e8eab802e4a403030089002200090801030305000303040700080101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block75 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block74 (.nil))
      17 142 0x174d0103030200064701055601ef04010300115601071d0101f104010400051501091101063a01000100055d010508010080000000000303080900075301029b0200050801029a04020005000908010303050003030400000001c9022a08210e111b130e080202010c0501c7020d0c11060a10240e10050a0501c50205002f000504010303070300060101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block76 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block60 (.cons rankEightThird11component_41Block59 (.cons rankEightThird11component_41Block73 (.nil))))
      18 230 0x13f4e2f135f7938b4f87caf10301ada90afd1200104701178ff2a90103e98616830a001c470130cfd2bd5f81ba971fd5e8dd0378a509c61100075001097b012df5d5c10103efc914c50a000f019d011301a10118eaf7e30bd7acab8d1d8df9afef0302e8ef10c41400062901060100052d010303030300070401070003030ac501fc0082019b9fbb0138c707be1300071c01074a01000000002ce886d49d0122fa05a00e00062201030303000303050700052a01019f7b008208fd9bebb3010cc4bd23ca0303008903030400030305000303041f0008010105040103030603000a0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block77 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 242 0x3030303070500057001030100070401070003031189c48705bd98e90f93d7a30349e60a94030300890bd2ce8c830106abec21d80303008928000a01c4011ceec58b01259e078c0900074901ad02d7008274b7d1bdb3012399bc4e8410000756010832010538010303000000004ed1b1cd01189504fc030300894fdec4f1e50116ecc836da1e000624010500020006060103030300030305070005560166a497930101cf810ce30a0005200103040002b099a301328106a40303008901d2e2dc930112d0f12bb003030089038fd0f4a0eb010ad0918002f2d103030089003200090801030305000303040700080101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block78 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block77 (.nil))
      16 372 0x1aefcf1012ee307b0030300890303118dc2eb010391a1299703030089018ead81a0f71e8aa4a19306bbec89bb5f9090f1c70188c7c5aaa318a4e8aabf56b092e759aad4faf32199a6bb8179edcba38d629f938bb501baf3b7f3c11bb3eac4ad74888facb95cb9d794e101b58dfbfced0fe8f2d78568bd97bf9150eedfa7b901a9c3848fc50a83b6e0b162d7dbc8bd4b89a3b0e501a3ddc898f16bcc99d8ff01c4a0bec18b01acd286a9b33cafa9a9cf65e6dde2ab01bebb82cab701a6eccab2df36c9edb2fb01c7afc0daf9578ce3db953fbeabc3bd019892d0abc96081a1ebd701b8d5c6d3e30180c49893f12709b3e547aa0302008901f900070601063001000100123c01085a010930010101000e4c01063c0104cd020016500102c1020005080102c004020400051501091101073101053801050e0100800303030300800800061c01038d0401000500090801030305000303040700051401030301fd040100070005040103030703000a0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block79 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨71,2,true⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 172 0x11b9b8d101049cd019e00c001301c3011327010389020300053b018801000e27010550018001000a01880102a9020300055f01a80402000400081001052d0103030303000704010700030309fc038e0082079c9ffb013b8c09b11300071c010722010000000067aecddf9d01259e06ca0e00062401030303000303050700052601030302aa0197008234aca9f30113d9922ccd0303008903030400030305000303042100120101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_41Block80 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block76 (.cons rankEightThird11component_41Block75 (.cons rankEightThird11component_41Block78 (.nil))))
      18 358 0x52f01c5020103000c36010303000007b7020700050a01b604020300062f01079f0401040006220106a9020005080106a8040204001102bb0109180102f70401bf020100030301bb040d00050a010a0281017091b70132da078b03030089030314efaedd0104c28b27cb0303008901e9dcacb10186cfa0ecc501c7a3a884fd018391eadda101c0a8bbe6b57c96febed901bceb85d79178d9c8afb556d0e9dbc712bfacb3eb5393b3cca30f81f6a4c74c98c7addb08878a85ff48db919eb704c9d3f6db37a882d28301bc8dc7929733eaccc2df01b8d09182f32cefe0a49701b1d5a4e4ab29b2aa94f301ae97eed587018c8f90819947fdd2d9bd0188d1d9f1f544c09cca990181d6edd3ad3dc5b0abd17e99b7c4893a87fa9cad17ff9bc8bf019ce4e088d314c1e5b99b0199a7a9f9af779ecba5c1338d8dfde51184afa9f7270dc6a144c80302008901f7000c060100000003000908010303050003030407000e0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block81 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 186 0x2000962010524010679018001000d01c00107470102ed0401000500081401053701070100062f0108040100030307b9d4d507afccbb0eda94e9033eed0acd1400064a01097b01066701c302e600820500055d01083201053801030300000000749efae70115fc05980303008956f0c79eaf0114e2e2398d030300892200062f010301000521010300030305050005250101bfc2dcb90101e1c60dab030300890f0006060103030400030305000303040b000c0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block82 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block81 (.nil))
      16 125 0x1000a01a7010d2c01128904098b0500052c010984040304000801860116350105ad0402db020100030302d60403000000000194f8d3012ab607d9030300891f000f2801072601061c01048b02030006200105120103030400030305000303040b000514010303048904010007000504010303070300100101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block83 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 243 0x303040009028d010626010901f0010746010685040100050008140105018b01070100052e01030100070401070003035ba0b2c1ab26cbf896c532edd397d7032dc70b8e1800062701000100072f0117a504fb0082030303ac02f700827dd187a6e70117b7a555ae19000b5201052a010606010000000003030f8c03f2008201dfcba9cc910111fff93bec030300891c0006510103010005200103000303050500054f017ab3d8c70101f7de0dfd030300890e000631010303050001b3b6cdab011ad7c033f40303008902b28de8cfbf010cdbd9cb0395ba030300890026000908010303050003030407000c0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block84 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block83 (.nil))
      14 133 0x5010109560104b48b02001d030304b4870401000303029a850414000529013fdaa9dfe3ed0123e5088903030089030303cf90f987010284ee018793030300890000030300000028000908010303050300061c01071201030010cb0201000700091f0103030400000010c3080005080110c2040200050005040103030703000a0101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block85 (hcut03 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩],63,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩],61,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons hcut03 (.cons rankEightThird11component_41Block55 (.cons rankEightThird11component_41Block54 (.nil))))
      19 120 0x303020012230113b3020005080113b2040200050005040103030703000601010d4d0107fd0404890500054d0103fe0200084d01070101073f0109c90201d3074c1617310c1a2e0701010c050200001500060601030304000303040700071701030303f30401fb020100030301f904031000110101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block86 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨29,2,true⟩,⟨61,1,false⟩],333,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 487 0x303579eb0ad01e585c2d102abf98be31d8a908f63fdd9a101f1e4ebc502b8d8b4d7070284f11acc030200891b9eb89bbb06c0eddaf7299c94ddf5188dc1bfc90ddedc9fa7268b9e82831bdcb8e1e1070ea29d46ae55000801ec0101d0c2f3e107f1c1ba951cc88ae3af0c9ef2aacb20f5bbd3e5048aa68e9918e0efb7b30701d1c817ea0302008906a2effba70163efd001ba940303008900003f000601a9010a3d01099999d4808d04f6af8aae910ad2c2bdfc830dc59491f3ef03c69694d4810efebcfbefe504ffbefecff70721b509d72f000702910109700102d4c7809303e6d2a0ef01b4d2bb9d04eaf49db102b8f4b7df03caffd8bb0198fff2e90701deee19bd0302008912cff181852aca83fe8909bd8199ab24a1aded970394ab88b91b8ebe85bd278bc7c3ff070c988743b656000a6e0101070081040006640106019b0103f297a7a705caa7869327c7f2c905aff78f8d0d97fbc301e5a7daaf02d1afc9e50701d29619890302008904dba0ed912c8aee818512d8c8a7df01c98af9db15a0f1c3d50fc6b2b4a9239e98fea3070bbf9c42ac030200890000005b000741010b91f2aff4cd06dffeb6dff104c784ba95c309f0a4f0cecf07d7aaf484a103a5b6faefc5018cbcfea597071a9908f60302008933000604010600030304002f0101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block87 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨29,2,true⟩,⟨61,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block86 (.nil))
      21 883 0x30302f8fa97890197b6b9dd26d4cb8703fbb8b283038ad6c3ad01a992e68138b0f7ab070387f91daa03020089089ec48a9f0aaddc8bab0bb5a88bf111e2f08f9512eabc8fdb14f9d490e71681a091ad0715b7d34dcd030200895a000502a601aa81ddad1af88de2d10fe7e4f3a306e3ab9f8f18c1e093e102a18eb58513ffc3a9d70702baec1aa52800055401bfa3c2bb01019685ca01cdaa03030089100006048d01000005b78d80f101bbd19ecf0e8dd0ce9b0cb0f986ab04ba81c1e73ec5dfc511ebccfa990df09197f705f999d3b301fdddf1910a03d4a4209639000502a7010601e10190d6988702d4cf98f35288f3e9029df3f6ad1badd1a35fa6d28f03a5e5f8850702eff61d820302008921dae7bcb128b3c3cfc5159aebc7bf29a58080fb168ca7f8f51ce5848c8909ccac848307148fbf4ce452000802aa0101bb95a3a3178bac9abf04b4faee8d0aa8c683e11590d1bfaf0da2abcecb188ab78a990702a7c61a28000501f901069982bdf501018cecbf01cb920d000a02a90114e8dce79915f2f3b7f701d988c9e312fbf2d5c315909ff6ff169ab6c7dd06a9a69cc107b3bced9f09c7ea8edb0ad280dfb90a038d851eed03020089023d000546010203060004a1dbba910cd490d18f04a0f8bbdb0ccfbedacb049ca6c5970ccedbdc950ccd95dfa914ffcaf6a70cccb2e0f314fee7f7f10a02d9d41d890302008940000601a90104f7f38ba504b29ef6e901cbfeeaab0581eeb1b7029bcea4f901d5fa90bd03f6c688bf0702b3bd1bcc030200890f9b94a4c32b81b5f49f0beabab8ed058986e1c112fc97c9af01d8acf5eb0fcbbdddd90710e8ac498156000801a9010cdcf0bbb903cc988dcd1fd183f2d7049efae99320a3e6ce9d17938ea0b112cae289bb0701f6fe18dd0302008904fe849d8f0175dab501c19503033b000801d001030303030600030303b999be9704c2bdc0c305878fc1d902f785a1dd03bbd7a2f304c4fba59f0589cda6b5070291c01aea0302008910c89883e114e4f58d9516f3a3d1ef23c9baee8b25d7e9b2e529f4c6bc992c82f580f3070efac146ff5e000868011c9ac6bff319a789efcf06cf9183bd20b1909ad10dd997aebf0ae5dade9b1aca96fa890701dbd918860302008903030a9afecfd9e70be593a590d3049dcce2f48908fc8ae398cd01b4c4a0fc8302fed8f6b2ef0c90b48e86a50768d9c901bbeb030200896400270101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_41Block88 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨29,2,true⟩,⟨61,1,false⟩],227,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block87 (.nil))
      21 641 0x6bcafacd905d3c1c1d70481e5ebd304abdfaca302da83d69f01f195eb9d0ab3d9da8109caebeeff07f99098fb0790a2adf90a06f6e62737000f029d0128c3c9b90286d3ac8d0188e7ebd702c9b0b09301cbc4efdd03a9d4d2b102abe991fb0703b1fa20a10302008901f2bfb18f06cfd8c5bb1fc3aba1a150eabb8519c4bd96eb1ea1d6ab970a8b9ce3dd0717ddd655ad54000a6a010895c79cdd16f0c2ddc106ad9af9f302dcc2b49f0a8a8094d1749691b508a1d3f1e707038af21cf528000601890107b88281e4a908bd95bed3fd039bb6d1cfe706aaf1889ee30189929b9acd028ea5d88aa108b59881fe8b0701bc98b901e1ea32000802d4010803920103010009019b0106e5ba84a107a2d587ef089d8b8f8b7ecba2bb01f981a9d702b69cada505a5bec2f905e2d9c6c706dd8fcde3079aaad1b10a05f89325ea3700084e01054a0109580107d78986e9039394d4a70ac0feb79303d982aeb30b86ec919f06c2f7dedd0c96e2bfb107d2ee8cef0f80d7efdb0abce3bd990a0586a52482030200893c000a0a01054d0105060102030600020306000f93ce91d90eb2e6ead70cf1989cd364a3acb3128ff3a2ff11af8bfbfd0ceaa091f10c89b8eaef0ac7ea9ceb09e782f5e90a0495d021ce3f0005018f010306000303028aeba5f3039e8ab1cf01cfc59dbd58f98cd103baddacbf1dd3849b02ffb7a489070396b41dd40302008929add5d2851cc6cbf089169386ff8b1ce7f5fcb716b4b18bb909cda7a9bd0399e2b8bf07169cf24ebb03025b00064201159fadc7bf05c5e9de8b19f886c9b1078ab9ed951bbcd6d8bb0be392ef8703f6b0faad0702c6bb1aca03020089038caf8fb901019bcaa301cfcc030300890000000003034400210101000100
      (by decide) ⟨113, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block89 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨29,2,true⟩,⟨61,1,false⟩],181,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block88 (.nil))
      16 577 0x90a010704ce010604ca012db8d2c701038e952392030300890c87b2d7eb28a9bcebe709b0b5d2c50482bbc7f91293c0d1f701abbec2d30fbcc3ccd10715e3995cfd37000b03b901c4f8c8f10b80bfa9e502958d849f09c7e1a6fb5caf81b50397f5e2a90ebeeee8e30702edf61fbf03020089030339c7d5e9ed01bbe686d59106edaddedee31397f1f8cf05c4dfca82a106c6fdfaedc50297d4d3cf970701aeb1d601f5ff5d000601a8010b01ea0195c1fba9089b83fda7089681fdd307edf280b307e8f080df02deabff8d02cfa6809107d4e8828f07cfe682bb02c5a280e90a0acafa2df203020089020306000240000502d50101b796e7db5f80b5d732f59cd501c6b2b0c9019aa797c74290e5c31685ccc107039b8122cd030200892699aa9cdd20c4fe85c11ddae7f9f30cdde3b49f09f3cda8d1049fa191b501b58b85e70716bd8b5bc852000a01a90110a2dff0c712bcf0b6b313c9f8d9a905b69ffaed06c3a89de308ddb8e3cf09eac186c50702f4861f8203020089059c91faf10101b1a78f01f2a03a001001a90102e4a2a0af01deceb5bb02f692e0c10399f3e0e57cdbcaeb03abe4a0f7018ecc8afd0703ad8621ce0302008929caa2d4e912dcdbacfd07a5f7d9871cf1baa88311bad6d48d27d79bcfc11ca0b7fbcb0717bbaa58f6030257000844010896d8eaeb09b4d8bba71584bcbfc502dcf2f8f90eacd6fd970fcad6cdd30598f299f10702faa91e8f0302008904fa8682ed0101b4a5db01eba2030300893e00061301030300000303030306000303060d00180101000100
      (by decide) ⟨90, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block90 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨29,2,true⟩,⟨61,1,true⟩,⟨151,1,true⟩],953,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 161 0xd0e010e6901095b0111e70200063c01e60408ff0400063c01f3040400000500052801c704032b1f3c05202f20082810110d020804040112051600051701e304030000118d0700054901118c0408c9020100030308c604040e00062a010f0601112b01108b0200062b010080030307000fdf020900051601de0402000400070601030303030700000003030f9f0401000003030ee50ae500821800410101000100
      (by decide) ⟨476, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block91 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨29,2,true⟩,⟨61,1,true⟩,⟨151,1,true⟩],825,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block90 (.nil))
      35 162 0xc630120a30410950500052d01109102001a01a8011bc102000003031bc0040df10c00051a010de00404000003030800081c0119af040cdb020600052901d7010010290118df0407190903324034010c37082040010e05010003030caf1900101c0116cd040ba70500051c010ba60200081c01063001030315d9040af702010003030aec04030011000b0e0106080100800303070003030303070b00440101000100
      (by decide) ⟨412, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block92 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨29,2,true⟩,⟨61,1,true⟩,⟨151,1,true⟩],693,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block91 (.nil))
      36 210 0x8210101cce50300053a0101cce40466b5060005220166b202000839010e01b1015cdb042eb305000517012ead04030000510700066c0151fa04298d0500051c01280100096c01087e0142e90421bb050005500121b4040300003da708000539013da60403018d550108061a0a361e0a090c1100056c011ed30200112d01091f012bfb02000003032bfa041683020100030315fd04040000030300801b001006010303030307000000030321bf04054b10050c0109454e020808110f0d03280912050100030310df04032900450101000100
      (by decide) ⟨346, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block93 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨29,2,true⟩,⟨61,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block89 (.nil))
      14 477 0x30301e8bc93e101f69ff89501fd91eaaf02a6bd97cb02adaf89e502bb92ee9902c284e0b3070282df26fb0302008912c789c28725c1b3f8d318b9c382a9249eb682ed1796c58cc32a90efc38f1d88fecce5070e939e678b5800093f010503820102b69bfbb2d10580fceeaac506a6ada7e6bf068dbf98f69b07b2efd2b2950284bfddd28903a9f0978e83077db8e70290de31000e01b3010664015288c9a9028e8ea4fd1aa5ade701fccadbe308e1e4cd01c4e7c0a102a2eaae8b0728c90eb9030200892900060182012ae1cbcff9218ba388cd1ca08ee4f72ca7a1b29327bc8d8ebd1de5e4c79118fad0a3bb070ffbf96595030200892d0008490101fa9409ae0082030305b780c6c0ef038cc3ef9efb068795f9b68107a7c0dfa0a50282b1fde7ab07f7d69295b702d2c7b0dcbd070189c388028bd6030200893f0008019f01030300000000028dff9fd106eeb1ccbf01e6ddb3bb0582e6c3bb079faee3e704dbc4d7a5048d80fef901c996f2b703e5df92e301a1f586a10a10f8ee3692030200894200084e010180f58af906c0e4aae701f08ef9a303f3e5c893078baa8f9f04e2ffb6bd06c1b39391049988baaf07b0cd81bb0588a2a8d90a0fa1a434a10302008902030600024100050601030306000303060700140101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block94 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨29,4,true⟩,⟨61,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 668 0xa88e9a90102c7a116b803030089020321ba9ee49f11d2efb4e11dd8fcdee526e08f9d850791b0be8922feed97cb1bbca98cd70bd4f9dd9917db87879d07f3d7d7df0a02a8aa168d0302008907e4f1b6e301ed8ad89d24a1d3cdd121ed94c9f115fdc78ce51085e0ae9f1adb8ea9bb14e3a7caf508f3da8de902fbf3afa30a0288b815bb0184000840011795f39bc513af8fe6bb0be1c8fca70190a89be72bddf7a2b327f793eda9118ebfaeed0da7dbf9e305da958fcf01f3b1dac50a01e99914cd030200893c000806010301000501bc011091c3a8d7358cabc0a908a0a7ebcd05e586d1ed14a9ecff9139a4d596e329c29e9ccf138c9cb2a121d182dfc50b9b80f5970a01a5e012f8030200891dd68f95953bc9a0fecb3ad785bad733c5a99bb732d38dd7c313ede0aa9911978ddebd2f8a9fc7f32e988483ff0fb2d6d6d50a019fed12dd74000601890127b093e39b2983addaa52ca9e1c8b908dcec8e990c839ffcad0dd6b9f3b717c9d5bdf3199cefb4fd1cc3a3a3911e96bd9a9b0a01968712c403020089020302030303029fc38cb8a11ee4ab9bbcdf15b9d79ef2db0d98dbd4f5bb03ee87d8abb720b2efe7aff504b2f3f1d1e920f7dc80d6a717cd88848ca312f7de85e7a10a7db311cf0302008903031a86c0e29aab03d2c0abc8d51d8687999fa915cfe6f5e6c90bf5c9f6809d18cfadacebc71eceba9af5c3089ab9e4a3ed21ce80d1fac10b9a809ba8eb0a6fc61191030200890aabd9bbb08908f699d8d1f7068b9a9395d313929cf4f6f310a79dafbacf0ef1ddccdcbd06b0defca7d104fb9f99c9bf02909fd48d9b5adff1af890a6ab310fd030200890fbd90b1dcc5029bf9ab87c910deba948b8b13a18dd8e89721e3cec1ebd914c2b7bb96dd2384f8a49a9f070ed606a904e20302008902c700590101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block95 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨29,2,true⟩,⟨61,1,false⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block93 (.cons rankEightThird11component_41Block92 (.nil)))
      18 192 0xac5aec7a90112edc702af9f030300891200060199010501930185c389f90122e2f445820303008902030600021300190a01060401060003036be8facb01fe9ab2870ea3bfe5018ca8989901d5c0f3f72ee2ddb377fbb9910701dbec27dd030200892c898bc78d11c0f1b6b1049ce4ae830ed8aec2af01b4a1ba8113f693ccc506d286c497070c82f8698e030200895a00082901030329e091020000030329e0900414f095020100030314f08804041b000c0e0103030200150101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_41Block96 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨61,1,false⟩],757,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 104 0xb20010632010818011238010c06010b1a0104000003001112010600000004000a4501063c0101eba1b3e08301f4bf92969f01f98e81b1ad0294e79cd4810299b68bef8f02a2d3eaa5ab02a7a2d9c0b9072cc711a20cc90302008903030303033a00300101000100
      (by decide) ⟨378, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block97 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨61,1,false⟩],663,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block96 (.nil))
      28 49 0x51401050c011312011218010606010508010601000a0c010c1401070801040100050a0103030303030500360101000100
      (by decide) ⟨331, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block98 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨61,1,false⟩],313,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block97 (.nil))
      31 167 0x1b0c010601dc010b0e010801cc010c0601053f0182030301e2ea01df8209000514019e8c01dcf10082030304afa601abdb00821100050601090a0100010005060106010006780116010113660168e994c7d3058af0ffe1c503ffeca2a1b104f6daea948903ebd68cd3f5088dddf7ede704eccfdfadab098ed7cac79d0883d2ed878902d6c6a4ad830a40f50da607ea030200894600060601030303000303040700120101000100
      (by decide) ⟨156, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block99 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨61,1,false⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block98 (.nil))
      26 101 0x2030af1d107b1d60082020346c03abd0082120010250102030188dd2dbe0082020a000508010001000504010303060300240c010d330101aac1feef0101eb8a328d03030089001000080e0106100105040102030603000508010303040300300101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block100 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block99 (.cons rankEightThird11component_41Block95 (.cons rankEightThird11component_41Block94 (.nil))))
      33 353 0x20305ac049f008203030a00052c01050e0105a0048b00820303020306000203060f000502d9014ba5f4c10112b9da50810303008903030611000702c5010601000902c5010cc5998ee712cd9e889902e4b9eafd0ffabed19d11dab4810699dfadb30ed18ef5df14d993ef9104f0afd1f50af8b4cba70a0282c01bd503020089000011b2b9e30105b5a61b9e030300890dc9a8b101058db31ad15500056a0186938b0104d8e31ab80303008909d5a7e50104a98419c5030300890a9ccecf0c87bf810fdd9fe51192b7f514e898d916d3898b05dbbda707c6add90b9c8ebd0d86feef0a048ced19af0302008909ad85ed0103e69b18f10303008907e7b0830103c98c18b5030300891b83fbaf0103aed618907300050e01e2cecd010391e717da03030089199c81b30103808517a61700050e01df95f50102e7f51796030300890cc1f9d70102d1c516c7030300891b002b010109040103030403000e0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block101 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨29,2,true⟩,⟨59,2,true⟩],283,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      44 443 0x68d885bf0111a3bd47930303008903030203060034b7a0d7010f80cd44a70303008939b7a4c3010edbe543ef030300894ddec99d010eb89143d30303008963b5878957a78ac73f8b91c368d2e98350b6efff44a8f3bd71a8d8a1659adbdf4cfee2db40f0e6990a0dd3d1439c0302008930d0d1df010cebf541e40303008976ecc7d101adb1f5caa568a485d0df27ceed9b01f1f0c7e9b567d4e7f6a922c6f7fce30701e08218d203020089000001ad000701010302a6b3e8ddef7dc1a8f3fb298888ff8101d2f1b4e5a57eb894f0ab02a7e68ad8b701d3aceae3bd0701bfae17ce2e000634012ae7ede0930acca6f1ef02d7e2e4cb9d01f7909080b101e782acc99f01c6e6e5dafb01b6d982a3e90701b4bb179e2e0006360103036fa083d58502c58db8e0e901f98f928fcb019f83acd6b7538586859902a8f2bb90fd01dcf494bfdf0701a4c616da30000632013ddbeee3a90196a3d096dd0690c9fa87028fe7ee94a37fd4e7f7cd01d89cc9ab814889c38eab070198ee16af2c000634016dc492c98d02a6b7aff5f10382f0fecca301a5e7a3fc8f0282a0f2d2c137a2b6d4850193dc85aab7070190af16860302008903033400550101000100
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block102 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨29,2,true⟩,⟨59,2,true⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block101 (.nil))
      40 528 0x51ccdde5b6c501bbc9e2ce998b01c686e5a0c1a750b1f3b3e6975aeef6868eb301c4ebfaeef0f91ae5fbe6ccdd0184e380cfafa3018fa083a1d7bf2fe0818b9d950a26800795460006018a0106004399d6a9012ea1cb5aff0303008957a5eb97012c9bee59bb1a000a02d8014e8edecb0126eebc56cd0a00051c0181b9850125d6fb560800055a016bfe9d910124c5c655a30303008954b8f4b50104cea7208803031a00062c01000071fe94bb1bb0b7b765dd98e54d9ba1b921f4b2f740faa5e315d3b7a10704acde1f9224000802b20138ada6eb011ca6be5093030300893abc9fe7011bc7c94fb80303008947eabcc1011aecde4f2500054e0160acf8ad0119dcf84eb4030300892fd78ffb31eadae53691f0b958cb9dd95cf2b3ad5f85fe976bfbbf936e8f89fd72b69fd174c9eabb0a18efd04db6030200895f8dc0850117d7b64d8c0303008951bf9cff52cdd1e154eabba566d187c568edf18969fca5eb70d2e2b771e1979973fe80dd758cb5bf0a169ad94bc60302008945c2c5e541c987ab39d68ab77091f387689ef69364a5b7d94cccc0fd48d382c340e085cf3ce6c7950a1598ff4ad403020089428ff5f301149ffb49e70303008901c00006480153a395cb01138ae648da0303008901cef09fab9d22a2ac95e14bdd9aa9d344fadfe3df6eb5cdf7d101c1abaa9fb501eae698b3a70702d0c61b970302008903030000030303030647004c0101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block103 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨59,1,false⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 71 0x5080182030303000e300102033ea632f80600060c01020368842db900820203060b00280c010c2e010622010e0e01051201030303030300030305000303040d00280101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_41Block104 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block103 (.cons rankEightThird11component_41Block102 (.nil)))
      28 268 0x303020006018b01080187010203060002030607000567010bfa0aca008203030609000d02900105bcd8b3ca8d03adb091fde30593e68da5df01b882aca3cf039eb8a7cbcb018f9085ffa13dabb9b6c504b389d6aaeb14b9939297048a97b086bd0a0d8d03d402af030200890203470008019301020315f807ca00820209000f0601030303030600498dfab501048c8f24e803031200082c0137e2d6f54e81b8e91ea781eb6183a7c731a8f0c947c7d2bd17ed9bbf07049fc0248d0302008926000635014dd2858dab63d1c686e76ed1a6c3c519f0d784b924f0b7c1973aeff8bad345efd8f7b10701b19823b7030200890000030331001d01010908010303050003030407000e0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block105 (hcut04 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨29,1,false⟩],63,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨29,1,false⟩],61,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons hcut04 (.cons rankEightThird11component_41Block100 (.nil)))
      17 203 0x506011a01d601820000000400077001075c01050c01000003030305000504010203060000000186a3c088a901a0e0fec9d72ff3d3d3d3018bfaebf7f31b8dc181ef35caffc39d2ed3ced2d149918d93ff7e8c8a96db0198c9c8d8890a04e8ec59c20302008900000303064b000758010601000b540101c0fb9dff08e5f9e28155ddad8503e2c6bca512acc3c4a902f7a8cbab01a0ece9b708c5ebadb935cef8bd07dacdbcbf0a01f6841edc030200890303043d0005060100000003000504010303040300180101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block106 (hcut04 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨29,1,false⟩],63,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨29,1,false⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons (rankEightThird11component_41Block105 hcut04) (.cons rankEightThird11component_41Block104 (.nil)))
      15 76 0x30302000516016fe1a28b07a69249e8030300890d00061201050100072e010b28010d20010203000003030307000504010203060300050c0113140182030305000303040800180101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block107 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],169,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 226 0x30302a401de008213848485010192d40ea9030300891600066b010fdaa8f50107e3b525a70a000727010601c601072501081f011d8fd49298c9011db106cf0b00061e010500030304050009019d0111d5eee0d701299c07f1030300890e00050801050c010303060300076101065c0101ba8ab0e28701c8a8a8b5e942e2e2e7a30327fc07eb030300891492adc30103b7d61a812400072501063101ca01c70082030301cb01c8008258c0b8ff87010ed6cf35e2030300890303041f00050401030303000400080e0101d501cd008206000501010504010303060300140101000100
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block108 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block107 (.nil))
      12 290 0x1ac084b3068ee3bd0284f6bf033bb108d90303008917c2f89f01058d9e1ceb0303008923000601910134bc898b01178805b5090007019101f701e300822b97fc9bb30115e78d3bcf100019019101a501d1008201d1f2cddba9010dba962eea1100180191010d86be8d09c3d5830396c7810337ea08c4030300890195ddbcb4a10104e68f1ca721000a580104000000139eedb50115d705a80d0006170102c801dd00823aeac8938d0114bffc3ac11100062a0104000303030500052601084a01028801cc008201cbbfe4e9d7010cd3862dfa0303008903030500030303001e000e3201030302cb01e3008206a28add0101a2ec0eea03030089000003030000030301f301ca008203030303030003030500002f0005040103030603000c0101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block109 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block108 (.nil))
      11 216 0x30302000a01e2010601a1010601000535010cd791850143c508f609000770010708010610010601000b7e01030302000801a10106000303050500056801029a01d1008207d1b3d103a8baff04bcb9d503408d08ef03030089000000000e938cf50105c1931db42900082b01000059d8ab990118f305c30b0006180103ca01ea0082018188ccced10117c4f53ce51200062f0104000303030500052b0100000303000001fdb781bb010fae04ab030300890ebefe87a3010ec3842fe0030300890303050027000606010303030003030507000a0101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block110 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨127,1,false⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 188 0x3030080030305000800077901057f011c8704010000030302d001e4008203dad6b9068bc59704eee1dd034c9c09d503030089230005010105160118ff9efd0106f3b620880a00073201063a01dd93c286c10121f60683030300890e00061f0104f0029200824cc885a3b90120899f42a4110006220104000303030500053001000000000303000001d0bcb6b30115f204dd120006120101ba8fb9c79b0114d985348803030089030305001400060601030303000303050000000a00
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block111 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],113,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block110 (.cons rankEightThird11component_41Block109 (.nil)))
      14 226 0x30307c802d2008218d9eab90150c40aa01100073a01091a0150d7ace3a70123d006ce030300890e000701bf01052601056c010007c6b2fac5011b960598030300890f000f01af01052d01019f018d00820287f1eecb0109dfaa2396030300891500070c01090184010303040300085e01c4029800822c93e7becf011eb005d90303008913000a4c0101cecd9dd9fd0112df04bd030300890f00083f010501000521010601000535010be493e1014fe709a7030300890303031000060801050c01061601030000000303000008000601010300030306000303050900120101000100
      (by decide) ⟨56, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_41Block112 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],103,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block111 (.nil))
      13 293 0x30309a2dea10be494af0feef2e5034a920ade13000601c90143d3e0850106b7ee230900082e010702970114a08ae9011fd406d80900071701a802c300824ee8cbdda1011df7a849cd1000075901083401053a010303000000006eeeeaab0119e705a00f0006110121eef3e2930118b39f390a000501840106590103010005018001030003030505000501a70101c7a888f50101da9e0dc0030300890f00053801b5c0bd01538a08aa0303008901fe879e9b010df5f426cc030300890292dee0e4dd010b99f0d40387d803030089002e00090801030305000303040000000e89d1e0af2ddbbef6e143e8b99f8b0301c0fb0ce81f001227012aabf08baf37bfb3cee14b8dfa9d8b0301acec0cad0303008919000606010303060003030607000a0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block113 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block112 (.nil))
      15 155 0x30303030605000601aa018201000565010901960107590107550107e2039d008204cac6b50147a70aeb030300891300081a012892b6879f0124d407b2030300890e00062601030100072601000000003edb96aaad011f8a05e70e00062b010303030300082d01053101030302a501990082030301f494f3e3010f859227ad030300891900080c0103030600030305000303040b000a0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block114 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨83,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 160 0x17fda993af0c9287d6e1048682c7cb03058cde15a61500064c010601000650010801870108018f01c904010004000b1001054c010704010700030306b304ac00820692acdcaf011fa909801400071c0107220100000000139193839d011ea807880e00062501030303000303050700072f0103ba01b700820de294aeb30116db922ff203030089030304000303050003030420000c0101050401030306000400
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block115 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨29,2,true⟩,⟨47,2,true⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      27 587 0xbe8f6d9010492dd1eb4030300893896eea2cd7fbdf6c3810df9f8b78955a180d7bd39c99486b1679580b50fac9e9aed56d3a6bba17aa6eacbbb41c4ebc5bf5089f4dff717a7f5d9fb7bd990af9f42f791a9a351bc9ac3db18da9bbddf7ebddbf6e745dbdcf0eb54a0e68ba31bbee785a77ff081dacb478e82d4cf55d38bef871cf18ce98b40c4d0f9a507e2d1f3a916a7db8de15dcee3ae9541f6f6dd890994f7d78d17da80f1c55f818991f902cbc5fbe349f2ce9c9758b7d7b6cf1fd5d8b0d343a99cc0ed0ac79dbaf12e9ae1cb8b270cb89734d501d60012028f012e95c99fa6f10139910a8e0b0008028f011697dba6d501019c8010ed030300890185ac909adf0103d4821d981b000602b5016c9fe28edb0db8b4b4f74ffbe7ce8f719dc19adb17b3f2ccf738d5cc99c37b98ffb2db1cb1d1d8f72d82bebf9d4ea4988be910dec3fed132809dcb9d589fd6a3e979c1aff0b53bfbdbe39d5d9db5afe92ed0fec6d14ff2d8939d12ad84868533ceddd2d159ee96ab9d7b8feff7e93dca9bead15eebf5b79d6fbce29dc310d5b4c3df5398e7dcf774bac1a9c31ad0f2dbdf3bf2cca8ab7eb5ffc1c31fced1e7df309fbece8551c1989ad113fbc48db9359d9dda8545ee8ac0ab678fe48cf777e0d0f39d270afc8832c7030200890000030300000001d4000719011fd8e8efefa90130fd09cd0b000f2c01ddfeefcadb010df005a30a0008130128dbe9efe9f3010cf80593030300890f00060601030306000303060001cbbaf4d50102ccd51aea130008130118acc0d5af0102c0ea1ac4030300890f00330101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block116 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨29,2,true⟩,⟨47,2,true⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block115 (.nil))
      22 819 0x9e7d482bd0101e9c814ad0303008902c49ebfc8f70105bcd923a003031d000601d10107e5e186d338a884acff19a3c3d3a749e5e6f9d33c9f88eccf6ce1ac92fb4ddcebb9a37e9f8edfcf16b7998cb546f9bcb2e127f4fbd98958b79effb54af0c0f2b17bb2e498dd5caea3bf850ce7bfbf8133da8997f9649cacbea54597ebe4cd75da8f8af96893b0fdf518ccccfdf179d193cac92a8aafcac542abc19ddb72ede4c48753e9a3eaaf04a2bfeaab76e4e983d7279e8583d30899c4a9fb38dbe7d0a750fcf9a3bd01b695a3b962badbf09112f3f7f08d2b9589c3a35bd7ace9cf73f8bebce52710dbe73d8701c9001201e9010aaaba890105d68b22cc030300893baedaf88d32a7ed98f1209a91dab91793a3fb9d69fa86c5c160f398e6a54ee5bda7ed45decfc8d10196d585eb7898eeccff668b938ec75d84a5afab2fe280d39f26db92f48314cdb7b5cb0bc6c9d6af0cefd0c7d703e8e2e8bb71e48ed0b368dda0f1973bbafc958b32b48eb5ef20a6b2f7b7179fc5989b52e0d1fbe549d9e49cc937cc88de912ec59afef501a2f6a2e978a58fe9fd6697b4abc55d90c6cca918c8cc89c30fc1deaaa77dbd8a929f74b69cb3832feea1f09d26e7b4918162a8c0f4cb271182a13bf60302008901db00080601065c0118edaca1899901018bdf0ddf0c0008130116fb97969ef1017ded0da2030300890f001006010303030306000883af8b010590e61fe50303008919fbd885e1010fb2b4378803032100060289010602850116edb1dd83f10157a60bd303030089030306000b9d8fe38f0101c69f1289030300896fef84ad0104d2de1fa7030300890000088aa7afd13de6f6a2f529978ce38d5ef3dbd6b16bb0d7ca8521849f96f90cb4b5d791429184cab55cffac848712d2f3d0fb7e8c91b7c333dfd984b7409cd4f88b75f9a3ebaf61a9baabc716fd81f8bb06d7a6e0933cb3f5d3b727e48c93cf5dc0db86f369fdd6fac71fd19ec7bb0b81b587d340de83faf75bccabb4c9119ff381bd7cd990e88532acd8b4f93ee9d4a8cd74c6a39bf15ff6b9dc8915ca81a8fd30b8a8e2cf6694f7d5f351c58e968b0798d5e2ff2286fd9cd157e3cc8ff572d1f3c9c7270df89a369d0302008900000303028300250101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block117 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],829,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 59 0x61801010200810303050000000303060003031000120801150a01050f0107060103050003030306002901010a0e01010400810400090101000100
      (by decide) ⟨414, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block118 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],745,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block117 (.nil))
      24 59 0x1326010e32010d1c01052401000100051a010b040106010007060103030200081001030300000102008103030500000003030611002c0101000100
      (by decide) ⟨372, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block119 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],679,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block118 (.nil))
      22 53 0xe1c01101a01141e01061001060401060100151001050a01000100050e01070601030303030505000d0f01030302001b0101000100
      (by decide) ⟨339, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_41Block120 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],633,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block119 (.nil))
      18 77 0x171e010618010959010e47010600030305f905ca0082030303000e0014210110eb8997013fef12b0030300890d0008100103000200091201070601030303030500000003030a001d0101000100
      (by decide) ⟨316, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block121 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],589,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block120 (.nil))
      19 102 0x51801095a010e480106000a85c5e9014e9a13ad0b001821010a93b2ab014cf813a10900173301070601030302000a21010efcb6a5014ac0139509001821010681c4810147f912fd030300890303000003030303030003030500000003031f001d0101000100
      (by decide) ⟨294, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block122 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],523,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block121 (.nil))
      19 157 0x9cdadc50166ec14ec09000b2901e204f703001229010cdecfa30162aa14bf09000b2901c204ec030012290109e5b59d015fc114b109000a590105ad04e90400085901102a0105bbd0e301019ab41a990a00062901060100070601030302000e2f01060003a0d0b70155f513ec030300890f0006180104e804d80082030303030300030305000000030300000303030304000303061f00200101000100
      (by decide) ⟨261, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block123 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],465,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block122 (.nil))
      19 102 0x1c01840105b9f1f1016eb915cd09000d3d0199058d0300113d011347010b9cd0ed016ff715ac03030089030300001100051e018505860082030600050f010c1c01061601060100060601050c0105000000030300000303030304000303061100200101000100
      (by decide) ⟨232, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block124 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],411,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block123 (.nil))
      20 123 0x3a4e481017dcc14a9030300890d00086301098c90eb016bea179e09000c630105f805bf0400146301090a010e5d010b08011435010bd9c2bf016ff416a603030089030300001100051e018a05a30082030600050f010303050000000303000900050a01000100050a010303030304000303060900220101000100
      (by decide) ⟨205, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block125 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],381,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block124 (.nil))
      15 92 0x131a01134501060100062d01072b01078fe5930168c817f709000d3f01db05d40300103f010c08010a2b0109edb08f0169dc17c903030089030300100005140105eb05c9008203030303030003030500000003031400150101000100
      (by decide) ⟨190, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block126 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],333,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block125 (.nil))
      21 92 0x3030200205601080a010400030306050005080105000200071201132c0103032af718f0008208001e310103030303060007d9dab50163ec18be0303008913000b1a01820303030303000303050a00050701030302001f0101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block127 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],285,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block126 (.nil))
      18 61 0x51601082e010d0e01040100070401060100383a01080801050a010a2201061c010b1a01820303030303000303050a0005070103030200190101000100
      (by decide) ⟨142, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_41Block128 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block127 (.nil))
      17 63 0x30302000716011956011b2201223801051601040100082a01070401060003030305000a1901820303030303000303050a0005070103030200170101000100
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block129 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],225,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block128 (.nil))
      19 72 0x153a01072401030002001420010a3a010c3e01083801062a01030304000303060700070e01071e0105040103030603000613018203030303050600110c0103030200130101000100
      (by decide) ⟨112, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block130 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],179,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block129 (.nil))
      18 70 0x30302000712011270010c0e011342010b1c01083e010506010401000e1801070801050002000c0601000000000303030305000303040d000504010303060300180101000100
      (by decide) ⟨89, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block131 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block130 (.nil))
      23 64 0x70a011364010a540103033ab9228f00820303040b000834011708010612010929018201000d1201050401030300000005000504010303060300240101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block132 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],109,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block131 (.cons rankEightThird11component_41Block116 (.nil)))
      26 463 0x1b09ee6ad67b0b1af22bae5e50339ce07901200061a010303060300051c01000007fcc099010381b614a70303008910000a03c6010601000d03c20150d8d48dc1013098078203d40303008910000603a20107c7f6e3d70101bcf116d00303008925d7c79b850104b6d427981a0008130110a291caaf010edcd343f103030d001202c7010e89b0c101029ee411c20a000812010c9fafa9010282b810e00a0009240180bfe10101ea9a10c1090008120104f284810101c9900fb30303008903030600039f98c9bf0101e4de14e0030300891acda8fabd0105ae9c23f803032e000601d10106b4a3c5912de9ffc7e57cd5b7cd8d24828ca9b16985d190a510b2a5ecc95f9dddf1f106cab2ce955aa9e4a2d701d6b8fefb50c1f184a377f7cd86f73cf28ac7bb64a7e6ca8f338a97a9875abff3abdb0282d7918329b8b393d778a3eb98ff1fd0bff5a364d484dc970c80d9b8bb5aec91bde30298e69a8755f897eec97dadf3f19d4c90a4d09573c680d2e938c0be93ad5ff69a96812ed8caf4f9568ea6f7cd29e4d1a5df519aada8b31ffcde87ab47b2ba89ff1b88e4b89142bec0bae51694eae8f7271189d13ea10302008901cd000606010616011301010908010303050003030407000a0101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block133 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block132 (.nil))
      20 396 0x618ba6891fdbc3eb5ba196b1030197800ad9030300891600062e012cd5f2a9010393b619e4030300890e000f02d5010914010502e2010502a501030002000a02d80106b2e2f10103a4ff16dc030300890e000a029501060100080289010702b4010198bba70133c607e60900060297010585fdfdcd0102cdbf2bc20303008934f4fff3d17eef92f4f512d1aaaadd5ccbbdac814e9386bfa51884929a992befb0f6b175e9c3f7d51addc691f764d7d9939b78c2f7efb342b483caa733fbccddcb7df5dfdeef11d7f794d75bd28a95fb66b7d9f4f330a8e5cfe7449484abff0e859086f37fd5e0c0c749c6ec9bbb5db28af7d327a396d2c74ca0a093991691abee8d29fccacaa573f6ddcbc965bea6deed2fafb2b9e1439ad195f90d8bdcf0ed3288e6b1bf7c82f9b2e30fe590e8cb59dfa3e9ef7edcadaac148cdb985b56dcac2c6872707e8bd4bb00302008901dc000c060100000003000908010303050003030407000523010bd6bd9163e1b3c375b0b1cd0340a907b3030300890303030306000303061e00120101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block134 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 256 0x911010a029501062501000100070284010adb02000508010ada040200050008140105019301070100053f01030100070401070003035889a08f891bc4beaac747d5f0e0ed032a8c0ca103030089098098e48d0103cf8428d4030300892b000501ac01072701139a0686008210b394c4890112d1cc548511000b52010529010606010000000003030f8204e000827eb780d2cb0113c5d74282030300891b000652010301000521010300030305050005500101baa581fd0102adb80fb6030300890f000631010303050002e887e2cb011988fe32a8030300890296bbf8d0a5010fbcc69403bfa0030300890026000908010303050003030407000e0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block135 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨29,2,true⟩,⟨47,2,true⟩,⟨73,1,true⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 148 0x15030f5f1c1867064401c32b140c0e000b0101051701c70401000400052f010801000501890102b1020005080102b002000f4301053701180a0106060108190101ed020300054901ec04020000030300800303070003030700270925124b0c0301064e2b401f0302021022000521010800083c0953014e410742600a018f09010e12000d1301030301e304010600230101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_41Block136 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block135 (.nil))
      25 116 0x4f8dbefb0102c69b10850a00061901040100051f01050001a0a394fb011bdbb736ba0303008911001342010c2201067501990401030008690104ff04010000030300800a001e0a0106040107000303030308070005100102e5020000030302e404020b0021010109080103030500030304000800
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block137 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block114 (.cons rankEightThird11component_41Block113 (.cons rankEightThird11component_41Block133 (.cons rankEightThird11component_41Block134 (.nil)))))
      21 221 0x37f883c3a3ff0125dc08f30d000638010701ad010508011401dc010f9ff1993bf3c5d732c18ee90301d9ca0ca60303008916000628011fabe9d1010399c11bd30a000f019e010f01a20125a1b5e5bf22e4a2bf910bcc8bbfdb0303c58112c3030300891900067f01054c010804010003030799048600823bcdbfbab701238b08b21300071c010722010000000009edf3b3b5011f8a06cb0e00062501030303000303050700072b01038001aa00820f97ff969b0113e0b02cd5030300890303040003030500030304200008010105040103030603000e0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block138 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block137 (.cons rankEightThird11component_41Block136 (.nil)))
      17 160 0x5018201dc09a0008203030700077001090801067f0104000000000500057b010701000527010301000704010700030316f90cdf008221f59397eb01028cbb2aa60303008919000627010cbf07f800826685e0d98f010cb1e957b71100062d01040003030305000529010606010000000003030ba1069e00826e8e8be5bd01108cc044d603030089030305001f00060601030303000303050700120101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block139 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block138 (.nil))
      15 139 0x3030200060198010196e8f790f90102979e20a90c00066801050002000b6401073d010539010504010303070024b5a89f9d0101a19722f2030300890000030317000616010edf08a000820303030303000303050f00072d0103e001e2008206e3c5aadb011f84f137fe03030089030304000303050003030420000a010105040103030600000000000800
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block140 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block139 (.nil))
      14 134 0x3000c4101107e01bdf9f38f0102b6bb11c60a00077e01060601052a01050002001574010a6201070a0103010007070103030200094f018234888dd5f7010bb98247d7030300891000062f010301000521010300030305050005250101889ec8f10102dcc310df030300890f0006060103030400030305000303040b000c0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block141 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨29,2,true⟩,⟨47,2,true⟩],887,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 78 0x50a01de09900300060a010c84098704000a2a010c220109df08d40400050801c408d00082030309ad08c900820d00080101050a01d908b800820303030308bf08b20082030311005b0101000100
      (by decide) ⟨443, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block142 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨29,2,true⟩,⟨47,2,true⟩],721,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block141 (.nil))
      47 467 0x3036fae94d28d0f9d99a1d101b696ba858302c3e784eaef3cdce8d781038acfaa9de50183c58e89f7074c9a14fc0302008902c2e3d3fbd3429be1cfef019adac3c0dd01fc8dd8d8b102d4ccbac99f5484c89dbb01acc3aa8ea9074b9714f1030200896300053701b7e5ddbc954aa9f487f901f1d1d095fb02e5a9b5c9c750c5f087a9039f95a8a3ad018ab1e2e18f0747d414d12c000b01a001c4a1a3c0e303c9eea7b4bf02e5eaa9cecd01dba7b6aae177a3b8c4ef02fcf0bcb8cb0298ecbed2d90741e8149f2d0006340106660122d6dabaaf1dc58fb6bb1afca9f4c10bc7c8e8e508fee3a6eb03ed98a2f701a4b2e0fd073cd313e5280006340102b1b1f6b1cd01ce8efd96d1038fcee8b6e365e5fce5ef02a7a5e8868101c482eeeb850385c2da8b97073bac13dc0302008932000501010301dae898cb9b039aaa8ce197029ed9a1d548f888998901a8d982a48702e89af6ba8303c7fbf0c5810737d713b02e00073301ba9ba6e9bd03bcb392c9c102bca5fbf2f33e898cf8bf03c0ae8faf9101c093e281f54086cbaba70735b61396030200890303019de7a5abc302ffe59f909f01edea92f0ed038defedfbc101fbf4e1dc8f03ddf2dbc0eb02cbf7cfa1b90734da138e0302008965005b0101000100
      (by decide) ⟨360, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block143 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨29,2,true⟩,⟨47,2,true⟩],563,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block142 (.nil))
      47 460 0x6370147f5ffaad901eceda0fdad02bfa8f1e6d70188ecf9f59301dba8cadebd2dcefdfcb101808acee5db0779f017d22d000c01cb01028cada4e2876deea789f301d0dc8eafe959b9e1cbad01bca7c8f1a31de8cb998f0180d6b2bf85076ef817862c00056201a5e584fb85019ac6c4b6e902c8e5c6f1eb02a78a85a5976dccc2a5f962ae81e1dd0290cd849cdf076d9216f72c00066201028d92c0a9cb79d2ca95872ff2cf8ae502cbefe9ee9902828feee3f76ecff8cfb324effdc5910769d816e90302008901eddf8abdef0185fa84ccfb028b98da938102c68bf9bda559889e86ab02e3c5c992b776c1eddbbd07668716cd5c00096b0105660101f1d8ee93f504e49d9ff902929683d29b02d390aecee701dcd68694e902f3cdc48d8d01fd939bd38f075ce5168b030200894ce4c4cab901c584bae8ed3bdcb5abd719cc96ee93029b9492c9dd08c487cfb1028a8c83aafb075acd15f25d0006340103030388a8cde2c302bf978ee89f4ff3b8fdad0289f4e8ea811ad192ff8f02e6f5c0e0ab77d1eaf5b907559c15cd2e0006330101f997c8e7a501e3d6a4ec8908f7e6dfab02e8afd38bf7018dd194ff99788ff183fd02bdad8b95bf0750fd15a903020089030333005b0101000100
      (by decide) ⟨281, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_41Block144 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨29,2,true⟩,⟨47,2,true⟩],391,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block143 (.nil))
      48 228 0x3031ee91cbf0600060a0125a41c890400060a012afe1bd50082030308000a100138c718f8040006100106160140a114c30400060a0142f013a3008206000501010353fcb5b6eb01a2bf8feba701c9e0bd85c50182a9a0b6b901a9cacdd0d701f88da88593029faed59fb1070191f218ea0302008901ca8dbbab8d7d8fb8c8b156d0b7978301ad9bc69e8f0186dcc4ece139dec28a85139fc0d8d707018bbf18b5030200890287f5c499930290b183d3ef0294cee3b19d02ae81a1e1b102b29f81bedf02badac0f9bb02bef8a0d6e9070187be18a4030200890303019a005d0101000100
      (by decide) ⟨195, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block145 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨29,2,true⟩,⟨47,2,true⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block144 (.nil))
      39 151 0x201000538010303030306004495c283011e89b75ba210000c160148b4fee5011cb1dd59d00a00084601060182010203060044bdb2bf0117d2c555e00e00050e01f3d6bb011798c355990303008948b886950116e0ab54f60303008943c0a4c10115c1fb54b10303008929000842013c94a19d0113a78951ec030300890e00080801070a0182030303001c1c0103030200310101000100
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block146 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],53,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block145 (.nil))
      32 349 0x2dba8bae6d50ad5a288fb02c2eb8c9de702e4c398bbf701affaf4e8d302cc85e9f389029b8b8ce1ad03b79681ebe30282cdde98bf039ed8d3a2f50a0fa2049f02e00302008902030203018da36cda0082030301dcbc6a8100825e0006018c01020306006ca6f5f2db7097ab94a502e1f99cb940e8cdb5d948c9b7f8ed4cb9ed9ab763dcace3f367cce285bd6fadccc8d1739e81ea9b0a03b78c6ac13c00063e015bb0f995ef43c6cbc6d113f1f0a8950b9ac2eaf557dff6b3f93ff5c8e4db2d91c5f0e715a798a1c961eccbeacd4a829e9baf0a06a1ac67b73800164f0169ead1f7b9249ec2b9c71fe69de883018383f386837ecbceb4bf38ffbef6cd2bd6d182816ceabbeeaf68b2979ceb22e687def90a09b2f563a4030200890000030341000828010612010303020300060c018705fd0300060c010203069505eb00820303060b002e0101090801030305000303040700060101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block147 (hcut03 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩],63,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨29,1,false⟩],63,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨29,1,false⟩],49,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons (rankEightThird11component_41Block106 hcut04) (.cons (rankEightThird11component_41Block85 hcut03) (.cons rankEightThird11component_41Block84 (.cons rankEightThird11component_41Block82 (.cons rankEightThird11component_41Block80 (.cons rankEightThird11component_41Block79 (.nil)))))))
      25 101 0x30303030400080a01050100073e01096301093a0107ab020005190107aa04020400083c010080030300000be908000508010be80402000500090801030305000303040700061301df020000030303de04020a000701010504010303060300140101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block148 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨43,4,true⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      43 493 0x1b6dcc58953a0898774e1f48d0322a6b039d71300053101ef9dd78101dbc5b3cf01a29982a5031e9cdf37a00303008931fbc6cd019ba9b3a301e5e6f3a1031cbbb136922c00054601dabbdbc51defe7ab62fcbe990302b8d210950303008904d3d3c3f9011aef8a35cf03030089000003030303060001f798e58501f1f5f8ab50d1fdb90318859c348f4100052e018b9889f1019bafc69f33e597b50314d18a339803030089728ce9fd1aaaac9308e3b9b10301cf8d0ec72900051701d0bbba811bc8aeaf629a80c50301bffe0eaa1200053e01f495ae8b75fcb1c527a9bb970301b4f80e820303008941e9e0e901f193abc701a9b2ffcd0301a6af0df50303008944b9b5bdf9010199920db83900053601a4b290caf501d0d8b4e09b0298fcce9489030191ab0dad1700054a01a8e893ebdf44bfb5e7d116eabccd9b030186d20d8c15000501800196edc39ea157b9e380af018f99d5f1e5037eca0cec0303008919000701010346c38d86d3015dbc0bef0b000536019ad480b4837fbfbcb6ed01b1b4d6ef8f035acf0be7150006018201029fe4abe5e502e3a484e3ab76b6d6f6b90352870bd00303008902a59fedc49102f5effdfbbf7ccfffa99503499d0ba5030300890103008138001b01011d300104b8ca93bb014ec708fb04a70303008903030413001c0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block149 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨43,4,true⟩],67,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block148 (.nil))
      28 278 0x4ba9878b01caa18a8543b5d8d70320a19c42bd15000901b501c48bad04b4bbcf05f5ecdd0366ff07d503030089140006620126fc24e1008253e1cdd965bfd2f701d3eea8bd031ff89f3fd819000835010ec496850400051e0153a4c2d90301c5d723ac0a00061a012bccc28f01d7bdb1e101f9edc88b032383ef3d9c14000c6401080c01048203c2008206000c34011095caa10103f2ae1fa10a000a340114c2df930103fcfb1efa0a0007200107060103030200067801198b82a50104b1eb1d0900056401092a018203030303030600071b0101b49aa7b7c9011a97059602fe0d00063d010401000c010113310165bf8bec96b931d38bffe2f710c6aed5a0fd033de806c7030300890303061e00120101000100
      (by decide) ⟨33, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block150 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨43,1,false⟩],45,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block149 (.nil))
      14 187 0x303000000000284e3f38f0289ccd0e1028ac7fd8b0306e4874faf1b000d6801057801040100086801c6e2f506bc82d704b0eda90301e4d90aa21100067d01060000000187a995b301d88db4dd4884bc9f031aa3b346eb18000a1e015bbe88b501e2c3f39b01fdc588c9031c87cc45d6030300891800150101000303050400072f0101b790a7e6c4e8e9016e4c410303008915f5d997820105d8ef11af04e60303008921000a0e0106080104000303030500050401030305000400
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block151 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨41,2,true⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 262 0x19fc69ecd8d5f95c5a783019e92ddfb81032ab808cc0303008910fe88a10103d2ef1cc224000c5d01029e01fa0082018cafbcafd70109ceec2ea712000a019d0106019b010ce999d9ed0104ece42197030300890f0008018e010eff87b3f30126b508a50303008906bb90f10103a6cc1bbf18000d4001fe01f100820303030009000601800102e9c0edeb018f8aec90c52fd8f9b0970325b608a003030089668ff9dcb701039bdb1bb003030089000003030000030301f601ef0082018dcee7bdd10108bdb62cb942000622010300030300051d010303030306000303060005d9ebfd0102fdb21ae60303008903030000001d000908010103008103030607001c0101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_41Block152 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨41,2,true⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block151 (.nil))
      18 303 0xd8cedcbf3199887afbd1bcdbfdcff030bacb82ca715000c21010bbfc9d18b0ec5cae4850f93cb81b7030a9c892ae215000701c2010721010901b8018aeaa088f90126cf07cb0a000701d20105040105019901a5f9c701369609840303008913b7d98d0104d3f71dfc16000c3701055101057001000014f3fcf70adae9f903c8f8d30334c308fe030300891d9aa1f30104c1e31de8030300892500087801039702890082019084c998b5010bf39e30b5120010770117d8b6879b2199d9a2f50b88c8b6a703078bb125c7150006310106000303060001888495d99103ef9ba5bf78c7a8c395032fc708ed0303008902faf2949ab501048b971dae2b000621010400000003030000030302d30284008219e9eeb8a3010ae3a52fd70303008903030300030303030328001c0101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block153 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨41,2,true⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block152 (.nil))
      14 238 0x680b186f50113829d350a000517010801fe010491c8fa9bd5013fc20a9d0b000874010ddc8da70105badf21f80a000a3b01063501055a010701c7010ec7e7e11198deef05ddcaa5033ed70a95030300891fb0dfc50105b1be21db1f000f6501a9a0baeb011498040800053b013ec283b19301138afa36de0b00126501029c01eb008201b49480e377f4f5f9cd578abcd8af0341f409fc1a000812011fb4928f0105dcc9218803030089000000001200052a010001c2a8d4810112da04f0030300895ff8fba4f90111d78d35d7030300890303032100050801030000000303030306000303060d00100101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block154 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨41,2,true⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block153 (.nil))
      14 266 0x4ee9a39fc961babcf68720be94a7ad033aba0b8a030300891f9ffacd0105838324e12200106a0111ee039c008243e8dd818b0113f3cf3bd81100062601030100064f010555012ccdddeb0496f1daa501b2a5f3b70317a4d538bd0303008918000801a70102a287f1013ec80ad50303008917ace1db0105b09823b2030300891b000606010000000004000601010301000676010d74010ce2b69d81c30101bdfd0df805e30e0006360104000280f5c69b0109ea8423f00303008901db90e0eae50109e09aca0394af03030089000002c081a5830108eacc22e4300008120135e6e4ab0107faee21a1030300890e000606010303060003030607000c010105040103030400000000000800
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block155 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨41,2,true⟩],103,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block154 (.nil))
      15 223 0x30323eb08a7008207a9efead5010399ae28e80303008917000c01a2010e85059500820bae88c8830110aaa242a3030300891500060195010877010bff8cc38ac501029ee40fbd0c0008019a010289eafecb0112a5cd2c9f0303008902ba8cdecaad010edca1a603c18203030089000003030426000677010e0c01053701060100085901ce03d400820aa1f09a8901319d0be00f00063b01030100071c01061601119f048d00820303030303000303060f00052701030301f901b1008202c9eab6fb010ce78f28a903030089030304000303060003030422000e0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block156 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨29,2,true⟩,⟨41,2,true⟩],295,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 1306 0x601fb012ffcd5e5cdb30109e004f1030300890303060010f1b3d3830102cade1ccf030300893cf5edbddf52d0e98cfb1ca49fdda331ff9bacbf3ce3c4eabb52bec0b9d71c91f789ff31ecf2d99b3cdab0c0e952b5ac90851c88e2e0ad31e3deafc93cc887edc552a383bce11bf6ba8d8931d1b5dca53ca3b6c6fd51feb296991bd1e8e6c131ace4b5dd3c918df3d951ec89c2f51bbfc0939d319abbe2b93c87f9ca8751e2f599a31bb6abe9cb3191a7b8e73bf5d0f6e351d0ccc5ff1ba48396a730fefee5c33becbccd9151c7b89cad1b9aeeecd530f5eabbf13be3a8a3bf51bea3f2db5cabe1daa92707e09b31c901eb000803a701000003030303060012e1b1d9d507f7e9b8890ffdfed8b10594b6b6e50ab798d5e91da6f697dd07d3e5d4c51ac3c396b906a28c93f31991e9d5e703bed992cf16aeb6d4c31bd198f3c710e7d0d1fb18ede5f2a30e849dd0d70afce6ebef139ecaa30899b3eacb1b8991acbf02d2cde88315c2aba9f71dc8c0ca9f12def8a8d31c96e789cd11ad9ee88119b3b488a90ec9ebe6dd13ecce85e1098385e49511899b84bd069fd2e2f10fd7c1c3eb04edf9a29f0cf48ec2c7028ac6a0fb0bc2b581f558ece0a90a90dbc1a32706f2c9309a030200890303000012c7f2a7f719d89bf8b309daf0888b10eb99d8c7169eead9d31daf94aa8f0db1e8b9e714c2928aa3188aa6f2c17cd1b1dd0f9da4d2d516adcea3911be19fa49d04d3c9e3b912f49d84b11a84c6d4ed04f190f6b50c81bac6f11aa28de7e90394b8a78508c889a8910fd8b2f8cd1df98699c506ebb0d8e10ab3c5c0ff11c3ef91bb01c6c3a19308d6ecf1cf0e8abdf2db159ae7c397059dbbd2ef0cade5a3ab0ff5fa8bc91786a3dc850788f7ebdd0e99a1bc9911e1b6a4b718f1dff4f31cb9f4dd912706c9f02fe2039f000d03b0010903a8010288efb1c91d85e1e18d1194cad4950b9bff8dd90eb6c3a3ad08bdf7dcf11dc29ec5f917c9d2ffbd0492cea19f1f8fc0d0e3139ea9c3eb0da5ddfdaf10c0a293830ac7d6ccc71fcbfdb5cf19d3b1ef9308a68c80cb02adc0ba8f17b1e7a39711b99bdcdb14d3dff2af0edb94abf302e9fd9efb1de6efcebf0aafeaf0a104b79fa9e519bbc692ed13c2faccb116ddbee28510e4f39bc904f3dc8ed11ff0cebe950cb9c9dff706c0fe99bb1bc5a582c315ccd9bc870295d4dde91d92c78dad09dbc2af8f2705cf962de301c9000a01d1011881d398851ca5f694b902efcbbbe10793eeb8951cc99da69920edc0a2cd07b795c9f50bdbb8c6a90dedca84c31291ed80f71adab2f9df1efed5f69312b59492d716d9b78f8b1fa1fd87f301c7afb2e71bc4a8aeff1fe8cbabb306b2a0d2db0ad6c3cf8f208bf2bd9302b1a4e8870af9eae0ef0f9e8ddda311b09f9bbd15d4c297f11e9d8890d942babbcd15f7e9a9d11a9c8ca68565e1cdad058a84c9e1079c9687fb0bc0b984af1488fefd9718ada1f9cb1abfb3b7e51ee3d6b49920f5e7f2b32705a69c2d8601c7000501d70106040103060003e7a4f1e304bdaede8f05e9c2b6e706bfcca39309edfdc0ef0ac487ad9b0bf09b85f30cc6a4f29f0cf1a9e8b50dc7b3d4e10ef3c7adb90fc9d199e512f882b7c113ce8ca3ed14fa9ffcc515d0a9e8f11f85b3d5d91fdbbdc2852187d19add21dddb878901bf8fca85029599b6b103c1ad8f890497b6fbb504c2bbf1cb0598c5ddf706c4d9b6cf079ae3a2fb0ac994c0d70b9f9ead830ccbb285db0da1bbf2870dccc0e89d0ea2cad4c90fcedeada110a4e899cd10cfed8fe311a5f6fc8f11d0fbf2a52704eab32c810302008901d0003d0101000100
      (by decide) ⟨147, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block157 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨29,2,true⟩,⟨41,2,true⟩],223,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block156 (.nil))
      28 1050 0x60281010c8295bf86b1014b8b0bcb0b000802810107a7d88f8f0103e98a21ba030300892bfec5bbdb59baee9ff752d0ff9a9f1eaae7b0ab3e93b2899709ed9a9fa30383ab99cb30bfd3fde716acc888ed43e8f0ed8941000505f40108d8e9fdbd28c1b4d6a955fdddbac54f93eeb4ed1aedd6caf94ceb8df1a118c4f687ad11db8781d53f97afe5f15efffabedd2ad9e2d4e923eff3cf9151ac9cb3ad379990beb302f2f8d4bf5debca9cf729c5b2b38349adfd8bef1587e5a1fb0e9df69ca33bda9f80bf21c7938bc54f83bbefe14899ccea8913f3b580955bc2e9d9ab279cd1efb70d89c5fabd270bbba039fa030200890196000606ce010502c0010719011ff9feee9b990140ae0b810b000e2c0119e4eab1aadb01129e06860b000813011284c492cdf301118005f40b000819010303030306000ab2c9c7db9b010f8705d211000803d6010bd7c8e9a50103b5941ee0030300895bd2f89ab935f9b9cd9d4ca8fd80f526cfbeb3d92dd586cded07fbc880d11eab8bb4a95ab48db59d47c7ae8ecf21edefc1b3389db2f58b12c3f4a7ef19c9bcc28355d2bec2f70a9fc1a8bf46a8c3a9b31fb099f6fb5bb99bf7ef10869eddb74c8fa0deab5394e8f8bf2dbbaaaba343eaeddefb1e91af91df0ba4cfeb9147add1ec855ddd959fdd3883d6d2c13f899eecd519afe09fb92fdfa3d3910a85e585f558fbc6adb733a287e09b49d1cb93f323f88cc6d7118bada0894d94afa0fd3aa7cffaaf270a9fbc35a301d8000a01e10103c7c2b89f0103a5cc1eb6030300894dd4e1d49b49faccade742c6a1e0ff3eec8cbacb2ca9a1fac728cf8cd493219ae287ab1dc0cce0f71bd3c28ddd17f9ace7a910c5829ac10ceaecf48d5c8ac3829958b0addbe550fc838efd4da1ede8c919b3c3cef115d9aea8bd0ea583dbd50acaeeb5a159eac4c3ad5690af9cf94edc84d0914b81efa9dd4994e4d6c345bacfb08f3e86a4e3a73aac8fbcf327e9a4fcef248f8fd6bb1cdae589d31980cfe39f1793c5908513b9afe9d10c85859ce908aaeff6b506bde5a39b02e3cffce776c5a9cd2709f0e634d801d7000a01f40111b6e7f0b5a3010d9b05b30b000801f40105ebccd6b101038be11e8c0303008929e891e785309ab791e93cff81e7b143b1a7929501caa199f907fcc6c4dd14e1919aa51b93b6c5894f9de9c1c355d08eeca75298f3df0784be9ec326fff8f4b72db29e9f9b3a96e8f4e340c98e9fc738a6d8a8af3ed8fdd3934bbdc8a8db51efedd3bf1088e7dba316bb8d8687239fd7dbcf29d1fd86b35ddcb082ed02ac94dfc10f90dfb58915c384dfed35bebfb5e13bf0e4e0c548d5afb68d4f87d4e0f121afc78f9b27e1ecb9ff34c6b78fc73af8dcbaab0da0cee8d513d2f493b947dda78ff32709a3a434900302008901db0006350112ecdcd1d98b010b9a059703030089030306120009010116180103030200150101000100
      (by decide) ⟨111, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block158 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨29,2,true⟩,⟨41,2,true⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block157 (.nil))
      25 970 0x5ded996a70102bd9628b40303008931ebaf82a35ba0bbf09f4ca894fe8713fae19df31fbfa0a7bf48f4ad95bb39fc86a3a301ced2c38f479ab9a1950eed85c18161d79f9cf929a9ebbce534eeaac6b15ea3b7b4ad4fab90c29516fddce28110968d90e939cb99fee52ad2f38ccd5487fffac95fccbf8495279f8ba48118a6e4b1e941dbf19fe525c597afdb4efaa49dd74081fdabbf07d4c9cbab139988d4f73cce95c2f32dd5eed0db578afbbed73af4a1cecd02c6edeeb955b187cab11d83d3ea9d6cf9fa932aa286e88f0e8bacf8852707b7c345fe01d70013069301072e010db8868abbd90101b7d20fe00c0008140112f2a9aed4b10101a5b10f9a0303008910001006010303030306000af3f6f7ab0103c7ec24b90303008954ced7f7a712c18defe351eafafcfb0fddb0f5b74ca3c188a30a95f780df49bfe48df707b29a86b3488df5d0e10680abc99d45aa98d6b5039ccecef13fe2dee1dd5fb7d5a8a93cff81e7b15cd3f8adfd2f8cb183d54ee1a7caa12ca8d489a94bfdcacff526e19a94d146b690db9d23fdbd9aa543d2b3e0f122cbcedd8f42a0c5a3db1fe7f1e2e33fbce8a9af1aa0b7ee8b39f5aeb4d717bcdaf3df3791d1baab168aecb6c935dfe2fd9513a78fbc9d32fc8682e911f5a0ff8731ca97c5d310c3b2c1f1270ad7c53f9001de001201fd010f8fd0c0d9b10172dd0dad030300890303060008e69d97fd0103d39323f2030300892e99b1adf116afd4c7b548bedbc8cd30d4fee2911ba6efaff503bd92c9b935cc99cad11de2bce49511edceb0f75be6b298cb2c92f8cbd314a99be59760ddcd818b48f3f09acf19a0b6cdd701b6d9e79b3af8c98593238eec9ed7559df39fef3db496b9b32886878797109caaa0db42abb1a1f32ac1d4bbb71ecce6889906e389a1dd38f290a2f52188b3bcb90bdaa48a9d55d387f1f125ffcea4f90e95f1bebd02a1838b9f4c99e6f2f31cc6ada5fb04dcd0bfbf5acaa2dab142e0c5f3f536ebd7c0d7270af9ba3e9501eb001201ea010ab8e0a9890103d5ef22ed03030089309a97c3cd43b7ebf8e10890d494f91baea8ca8d19e08e85e12cfde2baf553b98ba59d04f49f8ca10ec389a6eb21e0dddbff489c86c6a75bb9dafbbb59ebc0b78f0ba6d49e9331e1fd88bb44ffd1bdcf2cf7adbbb7409581f0cb04edea8ce3188bbec1f716bda3fdcb29daf8b2df5096a19d8701d1b5848b0ba09f9ed51ebdf3d3e944f99cbe915896f0f3a556c8d6aef90883ea95fd2ebf9380a541dce7b5b94babd1d0835ec9a6859723a28ea1af36bfe2d6c3408eccf18d53aca1a6a15cfb8bc0eb270b81cd3cb00302008901dc000a060103030200290101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block159 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨41,2,true⟩],693,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      44 89 0x30302000828010601a0010303020018060105430182030335b033ce0700080c0141f532e004000a20014fd831d80082030350c131d00c00060a0152c531b9008206000801010301002d010114160103030200130101000100
      (by decide) ⟨346, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_41Block160 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨41,2,true⟩],599,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block159 (.nil))
      32 39 0x1e3801182201030302000818010a080108140103030400040007080182030303003d0101000100
      (by decide) ⟨299, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block161 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨41,2,true⟩],487,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block160 (.nil))
      31 52 0x3030303030500080e01142c01081e011108010c1c01060100060601050e010401000504010608010303030304003b0101000100
      (by decide) ⟨243, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block162 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨41,2,true⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block161 (.nil))
      35 109 0x3031e901393008208000816010a019c01074a0109018e0112bdc7df0101a09d11dc030300890303060012000606010542018203037a8b76e507000509018cd976c20082030301c2db75da008203030012000a16010f06010303060300193001181a0103030200170101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block163 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨41,2,true⟩],111,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block158 (.cons rankEightThird11component_41Block162 (.nil)))
      21 160 0xadba5c9010287eb17a40303008910000601c3010601000801bf01073a01085401030002001601870144ac89ecd1013fa908860480030300891000090181018201000c55010ba0e2910102f8ee148a030300890e000a0a01060601030306000303060009e291d1010288a611d403030089030306000bd6a4d5a70106b28447af03030089000003032d000618011501010504010303040300080101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block164 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨41,2,true⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block163 (.nil))
      15 108 0x61601121a01073f018201000834010a5d01054d010001000a590139abbda10101f6871a86030300890e000635010401000741012cdfdca6b097011ef308f8030300890000030300000016000504010303040000000007000d0c010501010306000303060600160101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block165 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨41,2,true⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block164 (.cons rankEightThird11component_41Block155 (.nil)))
      19 308 0x3000658010702ab0151984bd504000702950105440101f99eccaccd0102bb8311d60c000802a001029f92c4fb0117f88c39d70303008957e2e0fef5010ee38fed0480da1c000a4c010401000b01fc0118a2b5d0efb6df0112a003c70303008906a38abaab03d3aeffc505fef0a1d70346aa8959920303008919ebe395b7010685cee602a7d5360010460110eaca908ca1af010cd5038c0c00054701a9c293b305ea9fc6bd04d7e3ab9f03438dab53910303008916ffa6deff0105e292e10293dd030300890000002c000b1d0102a1cdbccd0139ce934ca3030300890f00072a0107490121ac099f04000514010506010616010fbc05d900820303030303000303060f000527010303038101c6008202cd84e8930113e1ea2d8f0303008903030400030306000303042200180101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block166 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨41,2,true⟩],55,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block165 (.nil))
      16 214 0x9240182019afd89d30118e0bd4d9e0c000a71010601000f4b0107f5b795b5ff0101e8ac148f0c00084b0102f3aa8a830113ee964ada0b0005019701a69d8bd0b70109bbc0e804c7bb0d001a019701019f91beb6810102a1b41399030300891000060601086f01081d010000000012d1de86bf0106a1e49e02d9d1030300891500050101050401030306030005440114e4d0d3e1ab0102bc8412b2030300890303040023dfbaab0117f48f3eb60303008901e3f4dabcc3010dd19ce40495ad0303008900000037000504010303040300160101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block167 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨41,4,true⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      45 438 0x3988abb301c893a09d018cb093bf031edbe639ee1400051701c7facfd56191e79b20b0cd89031d8b8439aa1200061901c8e6a101b7d480af0186f0b3c50318fbae38a71300054601ce9ae1ed0dcbc3e30197ecd2e10301fac91081030300890eadf0f101bea5e1bf01898bd3f50301e8a40fe2030300895ffef5db389381d55cb089a70301daf50fb5410005300184e1f3f901a6cff9d7018199dbfd0301c9a40fa7030300890ccfedc746f483e901aafa92e30301b9a40ee42b00051c01b597dff0c5018eded598cb018786b9ba990301afec0ed71700053201a2b493a3cf64b6bc8aa121bce9ae8b0301a2f30eb30303008919000901010328d79db08301718b0d870b00053601a9b58981f340edf5f4bd01f4f39394bf036dd20cfe150006370102c7c0f3d5b516badcffdb01edd5ffd6c90363a40ce51600052b01c4aeb98ba101f2b1e1e8af02c4e5c0a0e50358cc0cb61600062a0123b5a399df0150980bfd0a00052a01b0efd4a8f70184b9b0abf92c93908ed3034e900bf61500066e0167f7e8f7930148b00bd6030300890103008112003b01010f220103eed2f8eb015f8509ee04cb0303008903030413000e0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_41Block168 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨41,4,true⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block167 (.nil))
      22 255 0x62201018aea8e9f018683c0d12cd6c09b0323daca43ab1400072e010a0a010621018201000c34010bc4ab810103a5c822b10a000a01e6011684deb30103b8ae22860a000701d201060601050801060100050a01082401030303030300000060819bf399011fd705d8039703030089030304000303041f000701011801900101a1b6aeab7a9f94e572b48fd70330bfdf41d91300053001d290eed974be8df701ba92ebbd0329bfe43fb903030089388ec8910183f8819f01bfa691f50324c8d73ce22b00051801ac84f1dd38d9c3d301a69bfdb10322b8823bc70303008901dc9883a701dce5edc901dcf5b6830320c0eb3afc030300893000170101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block169 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨41,1,false⟩],43,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_41Block166 (.cons rankEightThird11component_41Block168 (.nil)))
      19 198 0x6b7c2c8ab02f0d0edd00ebefb80e20d86d2c9fa040dbf029c0197030300891f00050601000002000a01c701063501828ec5ed011999834df60a000c1e01769afec53da3ab8b5e8aecb9031aab884cd112000c480102bfd2a9f50120e6f8498f0b000a310101c0e3a50582e9f703c1fe99037cce08b703030089150008600163d1c2a70123e99a4686030300890e001501010d380100000200060401030300000005000504010303040300060101090601030306000303060700080101050401030305000400
      (by decide) ⟨21, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_41Block170 (hcut01 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩],33,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨37,1,false⟩],39,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩],63,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨29,1,false⟩],63,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨29,1,false⟩],31,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons hcut01 (.cons hcut02 (.cons rankEightThird11component_41Block169 (.cons rankEightThird11component_41Block150 (.cons (rankEightThird11component_41Block147 hcut03 hcut04) (.cons rankEightThird11component_41Block146 (.cons rankEightThird11component_41Block140 (.nil))))))))
      22 76 0x30302000806010303060300053301000100070801050100053101030303ff02a8008203030385fad2a30122d3e143b0030300891900080c0103030600030305000303040b00200101000100
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
end

theorem rankEightThird11component_41_closed (hcut01 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩],33,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨37,1,false⟩],39,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩],63,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨29,1,false⟩],63,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨29,1,false⟩],31,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankEightThird11component_41Block170 hcut01 hcut02 hcut03 hcut04)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  change (rawFangClosedBelow [(3, 3, false), (7, 1, false), (11, 1, false), (29, 1, false), (31, 1, false)] 33 3 (10 ^ 21) ∧
    rawFangClosedBelow [(3, 3, false), (7, 1, false), (11, 1, false), (29, 1, false), (37, 1, false)] 39 3 (10 ^ 21) ∧
    rawFangClosedBelow [(3, 3, false), (7, 1, true), (11, 1, false), (29, 1, false)] 63 4 (10 ^ 21) ∧
    rawFangClosedBelow [(3, 3, false), (7, 2, false), (11, 1, false), (29, 1, false)] 63 4 (10 ^ 21)) → rawFangClosedBelow [(3, 3, false), (7, 1, false), (11, 1, false), (29, 1, false)] 31 4 (10 ^ 21)
  intro hcuts
  rcases hcuts with ⟨hraw01, hraw02, hraw03, hraw04⟩
  have hcut01 := box_closedBelow_iff_raw.mpr hraw01
  have hcut02 := box_closedBelow_iff_raw.mpr hraw02
  have hcut03 := box_closedBelow_iff_raw.mpr hraw03
  have hcut04 := box_closedBelow_iff_raw.mpr hraw04
  exact box_closedBelow_iff_raw.mp (rankEightThird11component_41_closed hcut01 hcut02 hcut03 hcut04)
