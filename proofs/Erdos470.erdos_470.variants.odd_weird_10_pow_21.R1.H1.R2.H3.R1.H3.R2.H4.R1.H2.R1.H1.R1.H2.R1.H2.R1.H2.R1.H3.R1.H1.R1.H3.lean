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
  private theorem rankEightThird11component_36Block0 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩],91,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 207 0x3030303050009c4f5c6890122a605a002e50303008916000c01a901040002000801a10106018f0105060105018b01070001d82b100c492c122c2401581447012401100000003d0201b50e0a054c281201dd48010c2600053d010301000508017f020103000e0182011cb2bb0118f604c80303008924e5daa30117c7f5329a16000623010301000523010000030300000303757000820f9a9298ab0106e1fa1af303030089030305001f00060601030303000303050700191401010300810303030306000303060d000e0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block1 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨83,2,true⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 224 0x30301db018c00820ea6d1cf010483a314ae030300891600060187017fbedaf4c5010db903a50a00060196010601940106010007670105060105018401070003030800010600810000000001b102141e01a11104536029131b01010c0501ad020300002fe4c69928e8efb732bef6bd0325a0068a030300890188d1fb91dd010399e4149447000f6901072f01000001b9af99d3010acc02fc030300893584f1c9bb010a82a320de030300890303032200050a01030000000005000d0a01060401060003030186018200820eaca6db0102f5c213a0030300891800170101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block2 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨151,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 1479 0x30301d001b7008213c7b5830127a9078911000718018eecf1a74f98ff897ec885830375fd0ca011000605b80101b4a7b0f4a301f4a1c3cbf71fbdc3cfdf5fb7d6a7b34ac28eb297018abca189eb028ab0c6b99302caaad990e701cbcfeed9bf028bca81b19336e681b4fb76e0948ccf61eacc97b301a1e4deef8702a1d9849eaf0cfaf1cac301d7a48dcc8d02979ea0a3e142baa0a7c90182b4b2ff9d6dbeeb8a8101adb8fde1d502adada390fd18cf90bd9101eecccbb1a902aec6de88fd59e2de8ce50199dcf0e4b90184e7a8ef9d01c4e1bbc6f102c4d5e0f6992ff7cea2ad029d9dc6fbe108bfb4a7f50188b3d9d79d01c8adecaef101b3b8a4b9d501f3b2b791a91eceb795915ec8c9ece502b4c684e0fd1fe7f28d91019fdc97bcb901dfd6aa948d01cae0e29ef1028adaf4f6c535f6f4faad75f187d28102c09aa3d3cb2bbc90ffdf01abb0b6af8701ebaac986db01d6b58191bf0296af93e99341cb93ecfb0181c5a6c4cf02eabc8da742e4cee4fb01c2d8f494a30282d386ebf701edddbef6db02add7d1ceaf58f3d1d2970198ede4a9eb0ebedafff54eb8edd7c901cead9386f1028ea7a5dec501f9b1dde9a902b9abf0c0fd64c7f0c4e501a4c2839cb91a92f9f2c35a8d8cca9701da81b1f9bf0299fbc4d193018fccbba79d01cfc6cdfef14597c4d4fb4f209606b30302008901999fbebd05adebab9106e0f4e6d903ffb2b5cd048482fbd101a2c0cac502d5ca868d06ea95f2e101feadcbab0692f9b7ff4ff4d5e704e4c0c2bb04e99188bf0287ced7b303bad892fb5995e1ef03c8c9e5876787b3fb029a90efc306aedcdc9706b3ada29b03d1eaf18f0584f4acd702a3b1fbcb04add7f1f501cc95c0e902ff9efcb11ddccba522ad91a904b6f8fdfd05ea82b9c50388c088b90592e5fee302b1a3cdd703e4ad899f0182ead893038d90cebd2bce9db102b5f493db2702e1f7159d0589001005f70121a5f2efe50167d60bbe0303008906cfc0f6af0102b78413f3190006400100010005040103030303000905c8011797c0b328b292bd1ba2aabf0324fc06f80303008901809cc7994dc9d0b70181e9e5bd036ef50c830303008900000db5d2f8dd029aa18fa4c970d7babaa11bf2d0858d02b79b89bda901e2b69f889538ecca9ded02c5d886c9d901c7c5a984c172e0becfad02aae790c68501d682a690f1018fdab8e88d3af5ceb2f901f2fca0a9d1019e97b5f4bd02a4cd948ab301cfe8a9d59f269ed4eaf702b38a9196e301ece2a3edff0197fdb9b8eb02d0848bafc301fb9fa0faaf7d8cc3b59728a7d9808301e0aeaaf6db018bc9c0c1c745a1d398e302d28d8fc4cf01a8c3badaa753ded0a593018fdbc8ebdf3af6deb6cb01f2fdb0ada3019e98c5f88f57f0d8cfab038bee9a9701bb92c090ef66add5dbdb02c9eb9ef7c301f586b4c2af4bbcdfd88702d8a89c83f3029280aedb8f01bd9bc4a5fb13d1efbbd302a0bdabe7bf45a2e39cb502d28e9fc8a101a8c4caddf953dfe0a8e50db7f38081029aa3afabed70d9dac1c51bf4f08cb101ffb2b9a89901aacdcef3850183fa88dd028defb6b4c901c7c7c98be572e2ded6d102aae9b0cda901d684c6989502dcbaa4ae8b0287d5b9f8f75e8be58ecf09a6fad9bb02a4cfb491d701cfeac9dcc326a0f4f29b02b38cb19e8757f1e8d2fd038cfe9de901bb93d094c166aee5dfad01ece4c3f5a30197ffd9c08f029eb5b7d6854f1e9f06a40302008905a2f68ea306c7fed7cf029c81ccc703c18a95f30384a6e6ef04a9afb09b06f3c0c2f301a2baeebf01f4ff9395039a87dcc105e498ef9913939ae506ccbe89c17bb8b58d03c5c9c7e504ead29191028f9fbad903b4a8848505feb996dd2db3c2a906e6deb1850195d8dcd103dfe9efa90584f2b8d505d7b6ddab06b188f702d0c29bcf03f5cae4fb03b8e7b5f704ddefffa331f2f49b01d6fbbdc702a9bfe29d03cec8abc90698d9bea147d3e9ed019a988ec302bfa0d7ef0391e4fcc52702ccdf14ea0302008903030405bd0007140108190101020081040005010105040103030603000c0101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block3 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨149,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 728 0xc88fb90d4b3010bdd03e50b000802810107c1abeb8f09fbe298eb0ef0cef4a311ab85a1ff1dcf9586cb2089cbb4a724feb88fdf27b8eebdbb5eca8fc8c96184c5f6a565f9b2d1dd68b3e8ffb908efecfbc50baaa3a9a1109f9084d912d9c6b2b5358bbfb2bd37c5f5e0993cbae2bbd13ef598e9ad4b99a8cdf94dd3defbd552c8cbd78d55838284e920ac97a7b722e6cdd59327dbbab0cb2a95f0dea736ba80c2f338f4b6f0cf3de9a3cc8740a3d9f9e30bccef9cb10e87a5ca8d12fc92a5c515b6c8d3a14cc7e9deaf4f82a08c8b1aabb5aed927239906c901c800140281011201ff010c93d7b1b499010aef03dc0b000801ff01148889f19d559182f4f1679a8aafc9389a98e6cd2dacb693816eb5af96d510b5cc84dd51bec588b101fa96fdcb438390819f558c97bbf7268ca5f2fb1b9ec39faf5ca7bca3836eb0c3dddb3fb0d294df4de79be2f71ee7aa99fb30f0b1d4d301f0c08bd7678bc884db388bd6bbdf4a94ddf6b71b94ecadbb3bd9a8efa50cd9b7a6a91ee2bee1815febb7e4d554fdd5918925fde3c88d3886eb82e50986f9b9e929cbb5fbd36ad4aeffa70cd4cbedaf4dddc4f1836ea281b2ed3fa28fe9f15fe6ccabdb2720cd06b801c8001201ff0103030303030003030509000901ef010d93ecc8c187010a9b03d303030d000501d001000583a1d9f34fbdfb9bbf7089e4edf7469af4fee35dc3d8b4bf33d4e8c5ab54a0d297e32ab1e2a8cf15baaab1855ff583f2d10c97a494a956d1fdd5f56dfae18bd1448bf19cbd64d7daeef53ae8eaffe136a8bbdfa90cb9cbf0952d85b5c2cd0396c5d3b91abfa9899564fa82cae1119ca2ecb95bd6fcae8546dfc4b6bb1cf0d4c7a73dbcbe99df13cdceaacb2af6b1e0a70187c1f19321d3abc3cb6c8e8585975796cd8dcd2da7dd9eb94df3c6f0f12484d781dd0f8d9f8a9359c7f8cbdf44d0c0d495271ed306a903020089030303030501d20007140108190101020081040005010105040103030603000e0101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block4 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨137,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 710 0x9c4b686b9c5010be903f00b00080281010db0b8eaf92dd9db958d079f80a88527c8a2d2996289aee3cd1ba5b1ccb15bf7f6a0d91593f989bd58ef99ff9f128b9ce88352dde1bcab0bf9e4a58f46baf0b6c366e492e0d740a9b7f3cf60d2da9de321d29da58b41fbbfcf9f1bc0e4e2973bea878cab0f9df3dcaf2fc79686c3098cbb99bb29b5ddc3cf0683def88126ad81a29566ffc5f6bd209bc8dfa15adcd4f0d513f8d7d9b954cb9cade10de79f96c551c2c08ca70adec2f58b4bb187c9b304cd8ab29748a8aba7f901c4ae90dd459fcf86bf2723bb06dc01c800140280011201fe0109f2abda80db010b8e03e703030d000501cf01004e979ca697219cee9cf332aac69dcb05b09894a765d3ce9fd338d9a096af49e6f897871cecca8de33bf0cd92e10ef69f89bd2083f78a955e8bfd949153acff8c9d26b2d182f937c0a983d10ac5fafaad17a3aeebf555abb4f5f166b98cf6c939bedeeda52edfe0e5b101e5b2dc8d12f38adce550fb90e6e104fcdfd8bf4384e5e2bb5492bde39327988fd9ef1cb991d1fb5ac197dbf74cbbc9af3ed4c1d3ab5dd8c4d8a930de96cf8541ebeecfdd14f1c0c6b933f5c3cbb706fb95c29325ff98c7912721ab06cc03020089030301ce0005120107100103030303030003030509000501d40100000000019bc5e1e50ce492acb902b58f86d10dfddbd1a504e8a1d0a910b0ee9afd0681eaf5956aa9a2a106cecfc7cb01b78df4d707e898ecb702d0d799c30a9babb68f0583e9e39b0bb4f4dafb069db3888754d4f5cf0c9da1c0a301ee9e9abb0db6eae58f04a1b0e4930fe9fdaee705bafa88ff23b8b68b0687dedbb5709d88c107a1a880a10289e6adad09d4bac9f904bcf8f7850aee83eee505d6c29bf10bbae8c19b06a3a6eea70cd4b1e68707bcf093930da196b8bd0889d4e5c90dedfb8af32716e105c50302008901cc000e12010102008104000501010504010303060300100101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block5 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨137,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block4 (.nil))
      12 246 0x303050003030407000704010601000512011201d8010601000d01da0104ef9e8c9fb7010ce103fa03030d000501a9010005a2ede305a6adcf05adada705b0ed9305c2acaf05c5ec9b05ccebf305d0abdf05d28bd505d5cbc105dccb9905e08b8505f1caa105f58a8d05fc89e505ffc9d106b0c7b906b487a506bb86fd06bec6e906d0868506d3c5f106dac5c906de85b506dfe5ab06e3a59706eaa4ef06ede4db06ffa3f70782e3e30789e3bb078da3a7078f839d0792c3890799c2e1079d82cd079ee2c307a2a2af07a482a52726a406ed03020089030301a800051401071201060101030003030500000003030a000b0101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block6 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨131,2,true⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 1648 0x4ec9fb012e840789030300890c000a2801062401018b9d97ef014fbd09cf03030089030306001200060293010303030306050006028d0105028701028d01c60082030300001bcba8c2a3b702e9bea5d6f302c9efcb83ab1b8c8b8cfca701eb83bb88d31aad9efd81cf1a8dd0a2ae8701abe685e1c3269ef6d680e10dbd8cb9b49d0d9dbddee0d525dfd9a0d9d10cbed1cee5fd2580ed90def924e19eb68bb10bffb499beed0aa28d9ef5f522e4a8e0eef122c4da869ba909e2efe9cee521e5edf6a0d1098483d9d48d08e4b4ff80c521a6d0c0f9c114f5dbb2d39f2db7f6f4cc9b2d98a899f8d314b6bdfdac8f2cb9bc89fdfb13d7d1edb1b713b88392ddef2bfa9ed4d6eb1fc9a9c6b0c906e7bfa9e48506c7f0cf90bd1f8a8c9189b912d99782e3972b9bb2c4dc931eeabdb6b5f12708ee03a601f9001205930122d0b9e79518ded4fd8104fb8ba8d91ec4bb99ed10c6d7e2b106d4f2f89d16acbdff9d0cbad995890feea8b49105fcc3c9fd15d48ed0fd0be2a9e6e9219fdb8ad517adf6a0c103caaccc991d93dcbdad189aea88a30ea9859e8f1e80d0a58f148eebbafb06918883bf1fdab7f4d30bf6eea0ab028589b69705b8d8d59f1f8288c6b30b9ebef28b01acda87f716ea8babe30cf8a6c1cf1ccff1c8cf12de8cdebb03afcacabf1cf8fabbd30995b0e7ab22dee0d8bf14e0fda1830aef98b6ef1ac6e3bdef10d4fed3db1488cdf2e30a96e988cf19eeb48fcf0ffccfa5bb01feebedff1bc89bdf9307e4d28aeb21ae81fbff1cb58fc6f512c3aadce1229af5e3e118a990f9cd0aabadc29139c8d7fd109193defd069faef4e909d2fe93f1239cae85850fb8e4b0dd05c6ffc6c91b84b0eab51192cc80a120ea9787a116f8b29d8d11ffbfe883088ddafdef17e5a684ef0df3c19adb23b0f2bec719bf8dd4b305dbc4808b1fa4f3f19f1aac81bc9510ba9cd2812091e7d98116a082eeed11a790b9e307b5abcfcf02bcb99ac54f22a006cd0302008923a698bff78507ddbcbfd7f903e98abaded11bbdb4b684b52ba8faa7b7c90fe09ea798bd0bebeca29f9523c0969dc4f915dbe89db5b32db09298db9729bbe093e1ef0df38493c2e31ddeca84f5f70295ee84d6eb31bec1fba2b315f5e5fb83a72de48dd3f6ff129bb1d3d7f30ea6ffcedecb25fba9ca84af02c9e9bff2d31a9e93bb98b716a9e1b69f8f2dfe8bb1c4f32099ddb1b5ad04d181b196a15ccfac9cf918b0f9a7c2dd289cbf98f5f10cd3e398d6e508dfb193ddbd20b3db8f83a112cfad8ef3db2aa3d78a99bf26afa585a0970ae6c985818b309fa180b6b514d6c58097a906f2978087e327089a039d058100060593010c05910105acada1db119fcfbe8f049ecfb8c71091f1d4fb028393e69f0df6b682d375b5fd8b0ce8d899bf2098a5add707a4838bdb1f8ac7c4c30696a5a2c71cef8bf29b03fae9d09f1be1ae898702ed8be78b08e6dcf5a514d9ff91d907d8ff8c9113cca1a8c505bdc3b9e911b0e5d69d04afe5d0d510a387ed8923d2d581a10adeb2dfa522c4f7988d09d0d4f69120a9bbc5e507b599a3e91f9bdddcd106a7bbbad50fdbbc9cb91bcedeb8ed0ecddeb3a51ac180cfd90cb2a2e0fd18a5c4fdb10ba4c4f7e91797e7949d05dfefea8511d39286b904d29280f110c5b49da502b6d6aec90ea9f8cafd01a8f8c5b50d9c9ae1e91395ebf0831f898e8cb712888e86ef1dfbb0a3a30fecd2b4c71bdff4d0fb0edef4cbb31ad296e7e7099a9fbdcf158dc1da83088cc1d4bb13ffe3f0ef05f186829311e4a89ec704e3a898ff10d6cab5b316d09bc3cd22c3bde08115c2bddab921b5dff6ed13a78288911f9aa4a4c51299a49efd1e8cc6bbb1248697c9cb0b91f5a7cf22f8b9e0b70a8497bebb0ffde8ccd51bf18ae98921eadbf7a34f209a06bd0302008907d7fec5f29b15a488ebafe730bc9db6aaff08f2a1c3a4ab17d8cee6948725a4d98bd1d30ba6e7be88cb18f2f1e3c6971fd8f6f6a4fd2da5819be2c913a78fce99c120f399f3d78d2fd9c796c6e9088fcba3c09523a7dfeebbad30f3ea93f8f91ac4e1bec6a12890ebe483ed0e92fa96bae51bdf84bbf8b12ac5b1dee88d02fbb5ebe1b91e93cab6dcd12bdfd4dc9a9d32c5d9eef9830afbddfbf2af2693f2c6edc733dffcecab930db0a3f6d6cf1afcae9c949b7ebccecb930ecac6f488df15b0cc86e7c522fcd6aca59108fee4dedc8916caef8499d51db0f496f8bb2afcfebcb68731e383cf94ed2707dc039603020089030586000505010303000000050009080101030081030306000303060b00200101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block7 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨127,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 2103 0x30301fe01c9008213938a85012bfa07c911000618012bcf82c179989e8f54968a85030183ef0d8e12000607a7010195f3c3c9a5378ceefcf101a3a4ed948944be98c7d501be87c0a9d15fa0ebdd9d01cbb8e9f4b56cd295a881028eafb9eaa901afc8e59df5029be0e3b58d01bcfa8ee8d90cde8f9ad501d7dce1fea11a8fb8e5b901e58e8bc98520e88dcaeb01ebe6e0aeb72e99b795cf01f99889f99b48fc8aab970293fadd8ee356adb3f5fb02a1ac86d9c70199a483ebef3abdaf9fbb01a6d5adb6d347eed8ea9f01c1b880cc9b62d1abffe701cee9aa96ff7082d5cacb60b6c8fdf701cff4b1c36de7f2c8db0f819dfca70188cac5dea329e3f191ef0195fbefa98737959adcd301d8f2bf9efb7a8bead2c701e6a3e8e9df0187bd949dab028186bbffa701a29fe7b2f3028eb7e5ca8b01afd190fdd7029590baafbd01b6a9e5e38902a2c1e3faa101c3db8faded13bf8fdfe901debde2c3b520f0b9aacd01ebef8c8e9963e789a0c10580b4d48d7198b2eba512b1de9ef1018bfb8680ed2d94b1b4b90199acafcbd13ac5daff9d01a08584b183419eafe4cf01adb6adfbe74ecfd9afb301c8998191af69b2acc4fb01d5caaadc9376e3d68fdf01dca2ffc1c57dbcaaf59101e9d4a98ca9018aedd4bff501f0acfdf1db0191c6a9a5a701f785d2d78d4f23fb06ec0302008906a9b8f1fb02cff1e3870292f1e2ff05afb8f1eb5bf1e2e703f8b8f1d303bbb8f1cb06d88080b704eb9cb8fd0191d5aa8954d5aa8103f19cb8ed0693e3c7c902ba9cb8d501fd9cb8cd0599e3c7b901eee3c781058baad5ed04ceaad5e574e3c6f10397aad5cd06b3f1e4b905f6f1e4b1029daad5bd30c78e8303cd8e9cef03908e9ce706acd5abd301d98e9ccf04f5d5abbb04b8d5abb35f8e9cbf05e8b8f2e5028ef1e3f101d1f1e3e904eeb8f2d50381d5ab9b069e9cba8704b1b8f2cd27038bcf16dc0585000607c20104000003000702b2011abceed3eff51285dfc4f3e90197c1a6fbd128b08a9a9fc52dec96d1d38925b587c2d6fd14c6e9a4dee50c8fda95e2d907f492cea4d32f8cdbc1c8c71e9ebda3d0af15e7ae94d4a31ba3bacc87e712ecabbd8bdb01fe8d9f93c32996d692b7b712b2b2c5ae8f09fba3b6b28328dcdd9ad9eb20a5ce8bdddf25e1dac391a31daacbb495970cbcad969cff04859e87a0f32fb9aec282ed27829fb386e1169481958ec90ddcf28692bd1398febdc6810ae1efaec9f529c3a992f1dd218c9a83f5d11cf0d2bcb7cb14b9c3adbbbf03cba58fc3a72ae3ee82e79b26c8a6bba9951e9197acad8919f5cfe4ef832708cf03ad030200891db7a194d30173f10ca50303008904ede5e4f90102dbd515a6028c000610017fd6d2c30108938124f103030089000003030300030316000c058e0117acdacb870de7a0938b29aac7df931fe58da7971ed885cbab1592cb93af0287d6a3b72790b8a7bb2daedbcbf323e9a193f710deaca3ff0798f1ec83068bea90972b94cc949b1889d7a4a30ec49ceca709e1bfd0a91c8598ad1bdface4b51299f2acb9118cead0cd07c7b098d1238ad7e4d919c59dacdd1fe3c0d195169e869999039391a9a1289bf3ada5278eebd1b91dc9b199bd0abebca9c57981f1c91d99a696ed13d3ebdef148f6eef925d1d8f2fd24c4d197911aff96df9507f4a1ef9d2cfd83f3a104cd8adbd929d5ecdfdd16caf7efe50d85bdb7e90bf8b5dbfd02b2fba4811df6a2f08914b0e8b88d0fce8b9c8f0688d0e49321cbf8b09b1886bdf89f16f9b69cb30db3fbe4b728f7a3b0bf1fb1e8f8c325d08c9cfb1c8ad1e4ff08ffdcf5872e88bef98b2cfbb79d9f23b5fce5a310ab87f5ab06e5cdbdaf0282f0a1b1278bd2a5b51480ddb5bd0abba2fdc109ae9ba1d52eb6fda5d91bac88b5e111e6cdfde50d83f0e1e703beb6a9eb1f81ddf5f315bca3bdf710d9c6a1f907948be9fd02b1aecdff4f18c605e1030200893faddcbb89f705b7f8b09cb318a1b28391ab21d68eeccbe70db39e87c89316e7faf182cf29d1b4c3f7c7338691adb283168b9fa7fba11fbffc91b5dd32a9b5e4aad53bde92cde59127bba1e8e1bd30effed29bf92ef7b0e8f109e3d49aa3ad06f0e5f685f510a5c2dfc0b1238efcb2b5a92cc3d99befe518a0e8b6ec9121d5c5a0a6cd34befef39bc53df3dbdcd68120f8e9d79f9f2aadc6c0d9db3d978093ced303a19c88e18f32a8ec9885bb3bddc981bff70b9cc1e08cef14d19ec9c7ab3b80edb8b8c9018b89adcb8513f4c380bffd1da99fe9fab92eade4c3d709e38acdfe933092d9bcefb12705f102e8030200890303030585000506010c03a2010db4a1d9ff1ab38988a302afb1e0eb0fae998f8f1ea6f7f2c32ba5dfa0e713a287f9af20a0efa7d30e8afe9fcb1b89e5cdef03868ea6b71084f5d4db1efdd4b88f2bfcbbe6b313f8e4befb20f7cbed9f27b6ffc4b102b4c0eed51cb28fcb9d29b0f6f9c106a8afd8f513a79787992da4e5e3e108a2a78e85288ddc89fd038b9db4a11d88ec90e92a87d3bf8d06ff8c9ec113fdf3cce52dfbc2a9ad08f983d3d129bb95959504b8d6bfb91eb6a59c812bb58ccaa508acc5a9d915abacd7fd2fa8fbb4c50aa6bcdee92a91f1dae1058fb385851f8d81e1cd2c8be98ff10983a1efa51682899dc92fffd7fa910afd99a4b511bcccfbc71ebbb4a9eb06b7dd82b313b6c4b0d722afa3948b2fae8ac2af17aab39af724a99ac99b1293a9c1931f9290efb7078eb9c7ff148da0f6a32385ffd9d73084e787fb18818fe0c324fff78ee72bbfaae5f906bcec909d20babaece52db9a29b890ab0dafabd17afc2a8e131ad9185a90caad2afcd12ea8686df1fe8edb58307e5968dcb14e3fdbbef1ba3b1938128a298c1a52ee1cc98b74f168e05c7030200890394000501010504010606010303060003030600010300810303060f00120101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_36Block8 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨127,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block7 (.nil))
      11 1186 0xccdeac8c2f505ada0b8fe9b16fbceefea890304cb02af170005049101adeca90132bc07ef08000618014fb280951bd7c4fb5aafeca9030197b60dd012000603fb0107e7da9d1ae1cff316b8bad10329a6078e11000504ef01b1d394f7048ef2b7d305c9b0fd8b06a6d09fe70382deafd303dffdd2af059abc97e705f7dbbac302eba3fd8103c8c39fdd058381e59505e0a187f102bcaf97dd0399cebab904d48cfff105b1aca2cd01dec5cd9502bbe4eff103f6a3b5a904d3c2d88501afd0e7f1028cf08acd03c7aed08504a4cdf2e1019896b59f01f5b5d7fb03aff49db3048d93c08f69a1cffb01c6c0f2d70380ffb88f03de9edaeb51e79da901af86c08502e9c585bd03c6e4a8993aacead70197cc8db30581a2edd12703c6a217cd030201c7000e03a50122fdafa38fd90bbbac8997dd08c8faaee7e51d98cbeeafe92c83b9f997fd14c1b6dfa08111cf8584f089269ed6c4b88d1abdd4f7bc8f02fbd1ddc49309a083949b14d8f1c2dc9f23c3dfcdc4b30c81dcb3ccb7098faad99cbf1ddefc98e4c309bea0a094fb1e8df1dfdcff1b9bc085ad8703d9bcebb58b12c4aaf69d9f2793fcb5e5a324a1cadbb5ab0cdfc7c1bdaf7ec5f4c1b115ce97b489b512dbe5d9d9bd27abb799a1c10a84d0cac9d51ed4a28a91d91be1f0afe1e1049fed95e9e524d0c0a2ade70d8ebd88b5eb0a9c8bae85f31eebdcedcdf7138adba0d1f927daace099fd1bf9ab939dff2709f203bd030200894dbccc8f010185880ce3030300890689fc87ad01038f9a1690028a0006110102a182cd9f0109adce26a903030d001604d4010881f580ba9f04b1f6edc99117bdc3d99ddb0304a002a90303008901f28cbb012ee107db24000618012ebfe1ff27f6e5b10da7ccbb03018ca30dae12000602c10128ffe49702fce2991d8cdbb30326a006fd0303008905f09caeb30103a4e91793200005028c010304000004000703e00120a8e08ebecb0f9ec98494d71afaf19db0ef09f0da9386fb109f93bb95b72d85d2dedbc30af1a4ca87db27d7e3edcde7089aad91c0ed2580ecb586f902ecbea0b3911fd2fdc3f99d2681b6ec87d914f79fe1dde520d3c7faf9fd0fc9b0f0d08905ee9dc5b5b122d4dce8fbbd40aed4a7d51da6edf7ede123d5a79ffc9d12cb9095d2a91ea7b8aeeec10d9da1a4c4cd1bd0c0f6a7d30ac6a9ebfddf16a2d28599f70598bafaf0830bc6f4a2febf28adb3c6c4cb069985b1f0e322ffc4d5b6ef03c28df9a9f520a8cd9cf0812c84f5b68c991afadeabe2a529adfdfdc5ab18a3e6f39bb726d786c4febd27099503b50302008902ffc6f0ed017ba20cc3030300890384edf3c70102f1e815d90303008900004a93e5d30190ecf4c7029e9f92af1598e19b26f6ebd76dcffacb01fb8298b302c1dba7a701bd988edd0283f19dd141c3fbb101889d8aa50199fb94e101e0d4a3d51ea781b5658090a953c1a0e9019a9aafdd02a7cccdc51ec69cb130a4a6ed76fdb5e10284afd3c902cb88e2bd01c6c5c9f3028d9ed8e74af1b6c70191cac5bb01a3a8cff701ea81deeb27d4bccb6eadcbbf02b9c9f2fd30c3c1e901bdf5dfd10284ceeec501808bd5fb01c6e4e4ef42a1cca52708d5b825cb0302008900000303030003030303d70005050103030200090101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block9 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨127,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block8 (.nil))
      15 492 0x1d2d8eb02d3ce8503d9bcd70332b107ab0303008904f6ee8f1fcff7ab49f9e31ba382ff228c998b12c99aa71ddfa4df0e9ca5fb06bae6c92193efe5028df29d1ce6fbb923d091c5148d92e11fa39d990fe09eb509c2d7bd249be0d90595e3911feeecad26d882b9179583d522ab8e8d12e88fa90b86cff725dfd99306d9dbcb21b2e4e7289bfaf318d8fc8f23ef86c714ac87e30ccac8b127a3d1cd089dd48522f6dda11b959def0bd29f8b03f0dfd9270c8903cc0302008901b9000566010a6c0109780107cdcf8ab0c50105db02be0b0008760123cfdbb9cf01119104a80303008902d0b1e50101bcc10ea703030089000000000b88d4ed0133b407bc03032b002001ee011001d801040003030605000501d00104d5a5eb010ec0049103030b000501a901000badbce70cea96e302b7e2db03f4bcd70ba3fec30ce0d8bf02aea4b703eafeb304c9abb1068685ad08ffb9a50abc93a104bfed8d05fcc78908f5fb810ab2d4fd04acf0c505e9cac108e2feb90a9fd8b504a3b2a105e08c9d08d9c0950a969a910af4c78f0cb1a18b01feed8303bbc6ff0aeb88eb0ca7e2e701f5aedf03b288db0490b5d905cd8fd508c6c3cd0a839dc90ae1cac70c9ea4c30cfcd1c1272bc1079503020089030301a800051401071201060101030003030600000003030a00110101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block10 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨113,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 486 0x89d93f29d04a2c4c7810a98c2aab1069df2ff952482e0f10a94cfefbd029fb199850c8ffea7d10a92d6d283069887a6e70c8e858a970893b5defb0299c5c0d70c8a92cfa30494f3f8eb1aa4cdcf12bfd7e70a838ce6b3028dee8ffb0bfebb9ec70684cb80a30289fbd58707fff9b8b70485aa8d9b028882b7cd0bf8cfc6990483b0efe108e1c4c507fa8de08903ffbeb4ed09f5bc989d05faeced8103fdc597b302f5ec9705f8f3cfc701fea4a4ab7ccedd09f1c9dda907f4a287db271bcc068d01c1000601e1011401df0101c8c3c5ad09aca8bab90a87c0ffb902fef4cfad0c998aceb90590be9ead05ebd6e3ad0dcfbbd8b90a8b95c0b30382c990a703dde1d5a70bc1c6cab305efaba4a70dd39099b30eaea8deb307a5dcaea70ca48891a7059bbbe19b05f6d4a69b0ddab99ba708889df59b7fd1c58f01daea8a8f09beceff9b05faa8e7950dde8ddca10eb9a6a1a107b0d9f19501debecb8909c2a3c0950a9dbc85950394efd5890ebcfae29b07b4aeb28f088fc6f78f0186fac7830caf85d49505a6b9a48901e2938c832718ed05f20302008903030500000001d100052f010b1a010a100105000303040500070401060002000801010301000d320103aeaae296e90109d203ed0303008903030300010715000c0e01020300810400130101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block11 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨113,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block10 (.nil))
      13 932 0x4ce9aa4aeb501059402c10b000b02d401c001ac00821de29bd50101aa970eb90f000a02d401039301e200820b82d4dd012eb407c50f001002d40101b3f0b1b6cf09acfbeca9eb199f92e290a321989e9d83bf249aa5d6f98b07b7ffa5a1e717aa969b889f1fa3a1d5fbbb239fe7b3b58906bdc181dde516afd7f7c49d1ea8e3b2b7b921aaeaecad8504c8c4bad5e114badbb0bc991cb3e6ebafb51dc0f1de9cfd5ecbacc5d910d0e2a2ac9118c9eddd9fad1bcbf59794f923c580d288950edbe5dba48d16d4f19697a91ad1b6f3d0f722cac2aec4930de1a7b7e08b15dab2f2d3a718dcbaacc8f320d5c5e7bc8f0becaaf0d88713e5b6abcba317e1fc8984f11fdb87c3f88d0af1eccd948512eaf88887a116e7bde5c0ef1ee0c9a0b48b22dd8efdedd9270bf403e901ee001202d501064e0102f88de8ae8f0104e302bb0b000a02d30101b201a900821986e6bf01019dd30e95030300891400061d0102d101db008207b189c7012aff07b30f001002b90112f4a693948d0791ddf195f115e1bfbe88c909fef79c8aad1bbbf293f1c10fd9a9f1f3a51ea98bbee5fd12c6c39ce7e11fdfd894a09b13fd8ff2a1ff22ccf1bf94d716eaa99d96bb0292b2848ebf1cc4dbf2ffb304ffcbaf82fb1fb1f59df3ef13a1ca85c9a707bf81e3cb8b168ee3b0bde30aac9b8ebfc71be99686a6db1086cde4a8bf1ed6afb19b9712f3e78f9cfb208cfc86d5b514aab3e4d79922fa95b1c9f11797cd8fcbd502bfd5f6c3d91cf1ffe5b4cd05acefa1b8951fdf9990a98906e3bbf6f2b32195e5e5e3a709d0d5a1e6ef2482ff90d7e30b87a1f7a18d25b9cbe692810cbdeeccdbab270b8403df01ef001602b70104f9d9d2c2a3010dbc0498030300890f000602980102aa01d6008203f08ca90128b507a1030311000501fd0100000200070281011ffc93a3fcd32383c5f1f7bf01c3f8d8d9b704cbaba6d4a313f0a8acbabf16f7dafab5ab1d86c096ab83208df2e4a5ef21d1cc8ba3a524d8fed99e910399b1c0808906a0e48dfaf515c5e193e19118cd93e1dbfd1edbf8fdd1d521e3abcbccc124fcbdd9f0c935bdf2d7d506c4a38ecdad09cbd5dcc89918f0d2e2aeb51bf885b0a9a12286eacc9ef9258e9d9a99e526d1f6c1979b028af6d9fea70899dbf5f3ff0ba18ec3eeeb1ac68bc9d5871dcdbe97cff323dca3b3c5cb26e3d681c0b758fcf3aa8d03e0afc1a4f909ef94dd9ad10cf6c7ab95bd0ebaa0d292f311c1d3a08ddf1385acc78b95270aaf03d603020089030303030300030305000000030301ff000d0101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block12 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨113,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block11 (.nil))
      15 277 0x601ec01188da7f6c1208db3d0f50ef4a4ccc516f4b0a6f91ddbc4b1e504c2a9d38114c2c187e91cc2cce29d20c2d2cfb707a9b7f0d317a9cfa5bb1fa9daffef04f7c8d1c30cf7d4abf71cf7ebe0df03ded181fb109481c88b18948da2bf06fafe9e8f0efb89f8c315e29e83af1de2a9dde30cc99ad9b314c9a6b3e718c9aca18120c9b7fbb50fb0a8f78517b0b4d1b91e97c8dca504feadfdc114fec5b2a91cfed18cdd20fed6f9f707e5bc9b9317e5d3cffb1fe5dfaaaf02ccbedeb10acccab8e50eccd0a5ff270ec403f80302008901cc000d3a010b44010b0c011f3c010a28010500030304050007040106000200060801060101030000030009100103030600030305000800060401030302000f0101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block13 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩],115,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block9 (.cons rankEightThird11component_36Block5 (.cons rankEightThird11component_36Block3 (.cons rankEightThird11component_36Block2 (.cons rankEightThird11component_36Block6 (.nil))))))
      23 96 0x303050300070e010303030003030407000504010303050011b891d91b9a8ad725e28bdd0323c706e7030300890195caa98b6dab9de524b989f7036ad60be60303008900000107008103030438000d1401010300810303060700220101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block14 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨103,1,false⟩],183,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 1379 0x52acedbde1010af50487030300890e000603840159a7a9afd559b099cac959c1fa80b159caea9ba559f79ba1e95a808bbcdd5a91ebf2c55a9adc8db95a9f949af35aa884b5e75ab9e4ebcf5ac2d586c35aef868d875af7f6a7fb5b89d6dde35b92c6f8d75c8ee9f1af5c97da8ca35ca9bac28b5cb2aadcff5cdedbe3c35ce7cbfeb75cf9acb49f5d829ccf935d86d4dccd5d8fc4f7c15da1a5ada95daa95c89d5dd6c6cee15ddfb6e9d55df1979fbd5dfa87bab15dfebfc7eb5e87afe2df5e999098c75ea280b3bb5ea6b8c0f55eafa8dbe95eb3e0e9a32720df0783030200894ec186a728ee92a347afa49b21dcb097398be08313b8ebff31f9fdf70ca789f363a4c9f13dd1d5ed5c92e7e536bff3e14defa3cd289cafc946ddc1c1218acdbd2384d7856798dd811bf2f4f96086faf50dcfb0e151e3b6dd06bdced54ad1d4d137e89acf1295a6cb30d6b8c30b83c4bf22b2f4ab66c6faa71ba1929f5fb5989b4ccbde9926f8ea9545b9fc8d1fe788890cfdce875191d4833ea89a812702e89b17a7030202f0000c049301030303030305000507b4010000020006048c011988b2c91ab4cf8713fcfeed0326e707dd030300893192b79b3296f1d564f080c70374b50db126000603cd01030301e4a4b08ae703c081a7ab7eaec0e7b301bbe5e0c7b701d0deb0e48b028e95d0c48f6ae8c1c0d701a89fe1a0db01a9d2b296d301e789d1f6d743dcc2f39f018193e2d3a301968cb2eff701d3c3d2cffb3096c3ccc36dcde3acc7018ca9b39cc901c9e0d2fccd26b3c3f99563eae3d99978e3b3f5ed01b69ad3d5f112edc4d2b950a4e4b2bd51d7b5a8b5018f8ed588b90289fd94c8c12998e5e5853e91b681d97bc8d5e1dd01f6b795a1e515d2e6bea901facf8883cd19ead9a0910194d998e09901d290b8c09d01e78988dcf106a4d9f9b501819399b9bd01becab999c101bffd8a8fb901fdb4a9efbd5a879aec850197bebacc8901acb78ae8dd01e9eeaac8e146c19bc5a90183f8bba5ad01a2d48b95af01e08baaf5b33cde9bf1fb7a95bbd1ff018f8e8beed301ccc5abced729989ccb9f66cfbcaba368828da19b01a5b9ad819f028c9dfde73fc3bdddeb54bc8dfabf0191f3addac3028ce1ed9acb2bfdbeb78f4ad98ea791018890ae87950282feedc79d229abee3e137938f80b574caaee0b901efb8eea0c10ed4bfbd852db08fad876ae7af8d8b01e5d5eecd9304f1bfe9d723cd8fd9d96184afb9dd7fdfffa9df4f1fdf06fe0302008923f3c2ff0102dd9f1797030303c9000a03ab0100000200008103030309000703be011db6c0e1870c9ea0998b1ec19882b30da8f7bab720d6c6c58b0fbea5fd8f21e19de6b710c8fd9ebb2796d28d9315feb1c59728a1a9aebf178988e6c32ab6d7f197199eb7a99b2bc1af92c31aa98ecac711dcfea6c944dddecd12e7d5c7f501cfb4fff914fd848acd03e4e3c2d11687dbabf904efbae3fd1bbd8fd2d50aa4ef8ad91cc7e6f4810bafc6ac851edd95b6d90dc4f4eedd1fe7ecd8850ecfcc90892efdb2aaed1de591e2f1308889cc991eefe9849d329db88ef1218597c6f533a88fb09d228feee8a1048a8addd927c5a38efd0594e1ff8528cffab0a907aa90c1dd2ae5a8f38108b4e7e3892bf08094ad23a3eff0af128bcfa8b324aec791db1396a6c9df26c3f5d4b315abd58cb727ceccf5df16b6acade32d84819cbb1bebe0d4bf2e8ed8bde71cf6b7f5eb30a48780bf1f8be6b8c331aedea1eb2096bdd9ef17caadb5f106b28cedf518d584d79d07bce48fa11aeab399f509d292d1f91bf58abba10adce9f3a50290d9cfa725cbf280cb039bb0f0d326d6c9a1f71e8ab8fdf90cf298b5fd04a68891ff4f12f405b603020391000724010704010600030301e001d9008229dc8fc2c101239107ce030300891800190101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block15 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨103,1,false⟩],163,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block14 (.nil))
      13 2059 0x16d49e90b6c918c1bab9be870895e8e8bfad0304f602c4030300890fa9b3cd01369908b4240008059b0139aef6e946d8f2e75ed9dbcd0301a2cd0ec80303008916000602da01098a96ed19bd8d9916dbd0f103c79e9d0eb79bf91eea92a51c88d5fd08f4a3a91991a69105fcf3bd039bb79513ceadc11ebeab9d0ba9f8c908c8bca118fbb2cd0fb199a31fe48fcf1d82d3a709eea0d314de9eaf01c9ebdb22afd8b30f9ba5df1fb8a8c70ca3f5f309c2b9cb19f5aff7019e84d311d0faff0eefbed71fa2b5831bff9e8f08eaebbb0689af9316bca5bf21aca39b0e97f0c70bb6b49f1be9aacb08bf84b318f1fadf1690beb702fc8be30dec89bf1e9effeb1bbdc3c308a990ef22a6a0c50f91edf10cb0b1c91ce3a7f5048bfcd114bef2fd11ddb6d52290ad810ee686e91f98fd951cb7c0ed09a38e9914938bf57ed9a121e4c5f90ed093a50585f9fb15b8f0a712d7b3ff238aaaab0ab2ff871ae5f5b31884b98b04f086b71eed968d0bd8e3b908f7a79119aa9dbd0fe084932092fabf16c8e1954f2cac07cd030200892de0e0b50103e7e7199d02ce00060299010001000702b10116e8f2eeb4bd25cc8381e6d11cb9c3e6e0f904c3f4b8a98d01828695cff10fe596a9828506d2d78dfcad15b5e7a1aec109baffca92cb189e8fddc4df0f8bd0c2bf871deee0d5f19b1aacf2b397ff02b7a384e0931ffdc3abc4bb0887f3fd8ccf15b7f8c3b8e7249b88d6eafb1b88c9bbe5a30392fa8dadb726a9ebacbe9b0eb49bfe86af05a1dce380d71484ecf6b2eb088a859f96f516ed95b2c9890ddad697c3b11cbde6aaf5c518fbf8889ca90186a8d9e4bd1eccc980c8e506d6f9d290f921b4f1bcdf8309bfa28ea7972ce2f3a1bf0f8ff386d3d303958bafb7dd11f89bc2e9f105fdb3ebcdfb270ad003dc030200890aecb4ab01018ef20d01fb00050f01038197a1e10103acd717d30b0006100114c2d38b010a868528fb0303008900000303030014000e05930112b0ebe99f18cda2f9c32586919a8b05b38199cf24c194eb8304ee84eac711a6f38b8f17c3aa9bb322f29fddeb039f8fddaf0fd7fdfdf715f4b58e9b0f9381ceef15afb8df9321e8a6ffdb029596ff9f05a3b2c7b10bbfe9d7d517f8d7f89d1e958f88c117b3dbc9951dd092d9b90499b9e9a10ab5f0f9c515e4e6bbfd1c819dcca102cac4dc8908e6fbecad0285c8ad8108a1ffbda514daeddded1af7a4ee9110f88794b51794bea4d923cdacc5a103fa9cc4e52388b0969903b5a095dd0fee8eb6a5168ac5c6c921b9bb898101e6ab88c50e9f99a98d14bbd0b9b10dda9cfa8513f6d48aa920afc2aaf15cb2aab503eacdf2c70a878582eb16bff3a3b31cdcaab3d715faf6f4ab1c97ae84cf02e0d594b708fd8ca4db14ac81e7931ac8b8f7b70191e0879f07ae9797c34ce3d89706e99ae8bb13a289898319bec099a71cccdbe1b922e992f1dd09b2ba81c50fcef191e908edbdd2bd0f89f4e2e11bc2e383a921df9a93cd24edb5dbdf059aa5dba311d393fbeb17efcb8c8f1afde6d4a1219a9de4c524a8b9acd74f1ea306b20302008930818c8fedcf25dbb6c1e6eb11908ba5d9a306eab5d7d2bf0a88ceaff18b36bdbdc0aae721f292a49d9f17ccbcd696bb12b9d1ef93890893fca18ca52aa395e3bf9d1ffdc095b8b9239bd8edd78518f6839fd0a104aad883c2d930dfc793fcb50e85a28c9ebd03dfccbe97d925eee680cad11bc990b2c3ed1ee7a98ae2b914c1d3bcdbd536d0ecff8ecd2cab97b187e92798acca84b71cf2d6fbfdd308a7abdff08b34dc9af0a9e7019feeea87f32dd4ddfac1cf1989b2deb4870ee3dd90ada309d0f2a9a9f13685e1b9e3cd21bab69dd6851794e0cfcfa11281f5e8cbef07dca09ac58b02c9b5b3c1d92707a003900581001a059d0117d4fcf0f70f81a7f7db26ab84f8c31dd7afffa71b868e94bb12b2b99b9f018b8fa8e72188c1a2eb21e8b0dbc31994dbe2a707edb1efef27eae3e9f32599c1ff871cc5ed85eb0b9ec393b302caee9a9712c9c7979909f5f29dfd219fcf9ee518cbfaa5c915fad8badd0da783c1c124d0e0c2a91bfd8bc98d1cdcfb81e51489a688c902e1fc969122dfae9095208e8ca5a917bab7ac8d06938db9d52690bfb3d908b2dbe3dd28b08ddde11788e3eba90eb58ef28d0be3ed87a10390988e851ab9f58eed11e6a095d112c68fcea909f2bad58d219c97d5f518c8c2dcd915f7a0f1ed0da3cbf8d124cda8f9b91bf9d4809d03a7a689ff23a4d8848311fdae91cb09a9d998af06d8b7adc326d5e9a7c715aebfb58f0cdaeabbf30dbad9f4cb04e784fbaf1c90e1fc9713bd8d82fb10ebeb988f0898969ef31fc1f39fdb16ee9ea6bf26ecf7a3c11e99a2aaa50cf1f8b7ed049ea3bed101cd81d3e521cab3cde910a389dbb107cfb4e29517ce8ddf970efab8e5fb26a495e6e31dd0c0edc704fe92f7a924fbc4f1ad0ca996fb8f4f1ba106960302008901abf1f1c1c73a8487b28183368283cad0fb348181d6f8f729fbf894c0e327faf6a0e8df23f8f2b9b8d721f7f0c5e0d320f7afcbf4d11ef6add89ccd1af4a9f0ecc518f3a7fd94c10eee9ebadcad0ced9cc784a908eb98dfd4a106ea96ebfc9d25b593ccc3a523b491d8eba11fb28df1bb991db18bfde39513ac82bbab8111ab80c7d2fd0da8fce0a2f50ba7faeccaf10aa7b9f2deef08a6b7ff86eb04a4b497d6e302a3b2a3fedf32f7c095de8b30f6bea286872cf4babad5ff2af3b8c6fdfb29f2f7cd91f927f1f5d9b9f523eff1f289ed21eeeffeb1e920eeaf84c5e71eedad90ede31decec9781e12706c40382030200890587000520010506010000000004000c0a01060100070e010303030003030407000504010303060300100101000100
      (by decide) ⟨81, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_36Block16 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨103,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block15 (.nil))
      11 1120 0x3baceb5f5bd0add81fffad30c978ca8aef10305d402d1030300890db39991013e9e0823000908c30122a686dd4cb0ebb319baf9910301bada0f9112000a05d80115d0f9b10c9dbfcd1ab0f28510fdb8a102f6bdad1abda9c907d6b6811f9da29d1fb691a51682d7c1039be3f91ae2d0950cdbd5a103a89bbd11bbcdf50888949113ebca9f0ab890bb18cbc2f30f98898f01918e9b18d7fab705f186ef1db7f38b1dd0e293149da8af01b6b4e718fda1830af6a68f01c2ecab0fd69ee306a2e4ff10a0ebfb06edb2971580e4cf0bcdaaeb1ec0d5f7158d9c9302a6a8cb19ed94e71a8683ef10d2ca8b1ee5fcc315b2c2df07abc7eb1ef2b4870c8bc0bf02d886db0ebbbce905888385139bb5bd09e7fbd91cdba6e513a7ed8140f9b91887e5d518a0d4dd0eed9af91d80cdb113cd93cd05c698d91d8d84f50aa691ad72d7c90cd68dd703a2d3f311b686ab0882ccc71af5f7d311c2bdef1fd5f0a716a2b6c3018bc6d118d2b2ed05ebbfa51db2abc1089bbbcf1fe2a7eb0acbb7f94f32f507f3030200890cfab2990104b08e1a9b02cd000e03aa010f9984b9e7c110e888ebbce5148691cee7ad15d59680bcd11de0abf8e7851fafb0aabca922cdb98de6f12e90d6e095138ce9a3f8e714dbedd5ce8b17f9f6b8f8d319c8faeacdf721d490e2f8ab23a39594cdcf02d2f18f9c9704a1f5c0f1bb1af4b2f89bb31cc3b7a9f0d71fe1c08d9b9f21b0c4bef0c305cdadcebef7079cb280949b0ababae3bee30c89bf9594871ee897e2acd920b79c9481fd23d5a4f7acc501b5fcc0a5e909c192b8d09d0b9096eaa5c10eae9fcdd0890ffda3ffa5ad22dbfcccbdff3cd495b7a303dadcf8e1eb05a9e1aab78f1888b9f7cfe119d7bea9a58508c7ea8de1d7270c9a03ef030200891a95cca70101a4890e97030300890590809cb50103ec9c18c9028a0006110101f2a3b0cf010bc4d52ac70b001a03a9011ae0e6a096f716d880acbfb910c0f3c2f4d303059e02ca030300890b8392f30139d308c824000802eb0114db89d74bf9bcd919a8bef30301acfa0eeb030300891600062b010fe4a1ef1dff92c120eaf5eb032f9507e00303008907df988b010486f019da1f00060298010001000702b00110ff80f699830ecec5e1c9ef09edcfb8abc707bd94a3dcb320eeb2d1f3cf1ebdf7bda4bb19dd8194869317acc5ffb6ff03c2c5aabdf501928a95eee121d4da81f3b91fa49eeda4a513b1f78698c11181bbf1c9ad0ca0c5c8ab8509f08ab3dbf10ded94a8aad90bbcd993dbc506dbe2eabd9d04aba7d5ee891ddcc68485a51bac8aefb69116cb94c697e9149ad9b1c8d530d8dccfcb23a3e3dda3b71ec2edb4858f1c92b29fb5fb10a08ab8aa970defcfa3db83098ed8fabcdb06de9de5edc71897e3a697bd15e7a891c8a91186b1e8aa810ed5f6d3daed208fbc9484e31ddf80ffb5cf09f580aabcc5270ba703e50302008907ec9a85010197ff0df40303008975c496df0103c7fe188c028a00061001318dc1bd010ad7fa29de030300890000030303000303030303001a0006040103030200090101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block17 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨103,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block16 (.nil))
      14 221 0x28bdbcddecd0106c902e20b000a0199017ed5859aa70113db04e5030300890280f3e1ad0101d8ea0ff1190006250108230102a6dfb5013fb208a6030300894c8894870105b9a61bc217002401970104cd9fa2b8c98d0103e3028c03030089100008730104000303060500056b0102a8abf7aca10105fb02d3030300890f0006540101d4b898e7a30111f104cb030300891fd2b8810101c4dd0f9d1900082301052701baaea90135d307fa030300891c85b2830104ce971ab1030300890000001d000712010601010300030306000600060401030302000b0101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block18 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨103,1,false⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block17 (.nil))
      14 660 0x14eda7c9ac8506be84d4af8b10d3dae4cfd90306dd02ef03030089389f9285f90149ff09c3030327000802c20105038e01b5e3dce48f39b7bd8da101d085e8af8b03149704fc0303008901b190d1eb0101ddfe10c00303008928000a02930104b3ccad09c787e315d7eda1033fe508cf0303008905a196fcfce704eec7f9dce30489a9f39cdb03d6daeffcd701d9cfdfdcc301a780dcbcbf41e2d5fcb70f93d2dcb302dde9f597b102ab9af1f7ad01c5fcebb7a50193ade897a104e69ea08d8d04b3cf9ced8903ceb196ad81039be2938cfd03a78bade2c502f4bcaac2c1028f9ea482b901dccfa0e2b505afbfd8d8a104fcf0d5b89d0497d2cef89503e583cbd89163dea5fd8f318fa2dd8b059bece4b38304e99de192ff02ec92d0f2eb02b9c3cdd2e701d4a5c792df01a1d6c3f2db03f0ace6add903bddde38dd502d8bfdccdcd02a5f0d9adc904f4c6fbe8c704c1f7f8c8c301c0d2d2edc12705bddc1cca0281000602a10104000003000702b301054f01001afdaf0111b1049b03030089030315c787ff0101dfc70fbb1900061101049684b1bd01059ed61ae50b00061301000001c3c493ff0110b8972eb30303008900000303030017001001c90102a3a2a302f398ed7bddcf033e9008930303008909a3e0a71beffde31ee1d29b0f878997058fe98317dc86bf1acddaf70af391f30385edb115d28aed18c3dfa508e996a12198dccd11be93c914afe88104d59efd18f0ee850996a5810c87f9b91ed496f514dcf6e10582addd07f482951ac09fd112d2fb8f02f8b28b05ea86c318b6a3ff0ebf83eb218ba1a701d68f9f14a2acdb0cb588991f81a5d521f2fa8d1298b1890aab8cc71cf7aa83158a85c1270ef103fe0302008903030303030001bf000804010001000504010303060300060101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block19 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨103,1,false⟩,⟨113,1,false⟩],115,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 311 0x3f0f986fc850106c703850b00073b0105200101e801d100820cae90e50101d8b411bf0303008914000a23010303068102da008206e692ad013ddf099111000501eb01060b010b01b70116a3ff10dbee9b189ff9930f9eb9ef15a590bb0ca3d19713e7dc8f0ae69ceb06a5bd9916eb87b504e888ed15add38901eda09512b2eab12febe910f5b68512c3efcd09c2b0a91186bba10884fbfd0e8bd2c9058a93a50cce9e9d03ccdef918d388e70fd1c9c31795d4bb0e949597149aebe30b99acbf12ddb7b709dbf893059b98c115e0e2dd03dde49514a3aeb10fe2cedf06e18fbb02a0afe92714f604d003020089030303030301a800053601000000000400082801000001e9eeeb8ddce7010acd039f030300893eccf5870107dee41fad0303008903030000002500090801030306000303040000000a00
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block20 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨103,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block19 (.cons rankEightThird11component_36Block18 (.nil)))
      21 334 0x1828ecd9c9d01cbc49a9ed301889980b6d1031dac04ff17000e19010eafe281baf3011aa504e80303008903030303060003030600018fbee0b705818becf301cdc6e5eb05bf93f2a702c9d6f0d36ff4ad8f0387def68701adfcb2c303a6e2f8e101cd80b59d03e4eafe95028b88bad104e0fb88fd038798c5b9059f838eb103c5a0caed0289fbd9b5309995f102c883dee96ea19ba503c493e9d101eab1a68d04829bef8502a8b9abc104a19ff1df02c7bdae9b04dfa7f7930385c5b3cf1088b1fb0481d5beb74e90b7af04bfddc3eb6d94ba8904dee1c6c501ab9cbfbd059ce9cbf901caa0c29705bbedced301e9a4c4f12772ea0aeb0302008901df000c53010303018f020100000303070b000936010be4fcf50102b8c511f10303008909e9ecae930101fbbfca01b5c103030089000021000806010107008104000b010105040103030403000e0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block21 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨101,1,false⟩],181,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 766 0x303050003030407000905ef010601010a0283010505d5010d03f601049486c6f1b5010ae5048903030d000803d70101f101d800821fd8a2a6891084bba5cd4ea5f0e7853ed289e6c94df88aa6cd3ea4a3a6911efcd5a5990fa8eea4dd07befae4bf55b497a6b3368cc9a5bb26b8e2a4ff35dee2e583268afbe4c706e3ade3cf54d8caa5c334d5afa3db2581c8a39f05d9faa2a753cf96e49b05ac93e1ef53a1b0a3e333f9e2a2eb24a5fba2af1cbc87e2910ce8a0e1d54b89d6a38d3bb5efa2d14adbefe2d53b8888e2991be0bae1a10c8cd3e0e504a2e0a0c75297fce2bb32f0aee1c3239cc7e1871bb2d4a0e90bdeeda0ad03f4f9e08f2720b00787030201d0000703f5010702810124d781d798f123c686c7cac521a490a8aded20939598dfc11abeadcad7e519adb2bb89b9178bbc9bece115fac18c9eb502d3d48dfa8701c2d8feabdb24ddc1cc89b323ccc6bcbb871df7deeeb3ab1ce6e3dee4ff1ac4edbfc8a719b3f2aff9fb09c6b6d5b19308b5bbc5e2e70693c5a6c68f0582ca96f7e324eac1b5eab723d9c6a69c8b21b7d086ffb320a6d4f7b1870cffe7f98cd90beeece9bead09ccf6caa1d508bbfbbad3a902e793eccbcd01d698dcfda124f181aadaf923e0869b8ccd10b9999ce89f0fa89e8d99f30d86a7edfd9b0bf5acdeaeef1e8b9ecd84f11cfaa3bdb6c509d3b6bf92972709a503e4030201f1000601f60103030500000006000601ed0110e586a09910f4dcafed119488cf9508baf2a156e9c0c566bfd0990185ebefc10195c1ff95019dad86ff01ad8396d301ccafb5fb01dc85c5cf02aab493f302ba8aa3c702d9b6c2ef02e98cd2c304c4c2addb04d498bdaf04f3c4dcd705839aecab05d1c9bacf05e19fcaa30680cbe9cb0690a1f99f06988d818906a7e390dd06c78fb08506d6e5bfd907a5948dfd07b4ea9dd107d496bcf907e3eccccd07ebd7d4b707fbade48b089ada83b308aab0938708b29b9af108c1f1aac508c9dcb2af2713a405bc0302008901c9000501010504010303060007c1acd6c6930109e20481030300890303031600180101000100
      (by decide) ⟨90, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block22 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨101,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block21 (.nil))
      13 774 0x380c4f5f5dd01058302c7030300890f000602b40101d201ba00820c829e9d0101a5e90eda030300891400061d0103b601f1008201a6e7a5012d9c07d7030311000501ff01000002000702830106eea3abe9cb0ab5dc9dd29711c4ce81a3af158c86f38bfb079aa6a5ec970ae1df97d4e311f0d0fba5fb15b889ed8ec7179be6a682ed1ae39f97ebb9029b93f591f105e2cce6fabd17c7e9a085b91b8fa291ee8502c796ef94bd068ecfe0fd89189fef948ad11be7a885f39d039f9ce399d506e6d5d582a118cbf28e8d9d1c93aafff5e903cb9fdd9ca10792d8cf84ed08f6b587f9930cbdedf9e1df13ccdfddb2f7179498cf9bc309a2b881fbdf0ce9f0f3e4ab13f8e2d7b5c317c09bc99e8f19a3f88292b51cebb0f3fb8104a3a5d1a1b907eadec38a8509cebafbfeab0d95f3ede6f70ef9d0a6db9d270cfe048e01ef000801db01030002000801d7010601d3010a82caade104e794e5fd06e18d9ead01c5d7d6c91e92ffc507b3c0ffd909adb9b889049283f0a507dcdaf0af02c1a5a8cb04bb9de0fb0bd0cbe18f0aa9878a8b058dd1c2a70787c9fad701ec94b2f30390fbf5cb0aa6a9f5df0ca0a2ae8f0784ece6ab05dda88fa741f2c7c302bbeafff309d19980876b8cb8990880bab8ad09fab2f0dd04defda8f903b7b8d1f50acce6d28915fbc2c107aba9c2d50af680c2df05dacafafb07d4c3b3ab02b98debc70683e4ebd168afa3ed04b386a3f7271eef06ba01c3001a01de0104c1f1f1a10abeb4fc9509938f84f501eba682e105919d9f950b8de0aa8909e2bab2e902bad1b0d505b8f2f68f0bb5b681830a8a9089e302e2a787cf06889ea4830c84e1aef70ad9bbb7d703b1d2b5c307a6f4ffeb0da3b88adf0bf89293bf04d0a991ab07f6a0addf4eb7abcb0cc7bdc1b3059fd4bf9f089df684d9768d82c50cef9398ad05c7aa969908eda1b2cd01c5b8b0b91a92b9990696d5c48d0994f789c701ed8e87b341e8909306beab9b8709bccce0c10294e3dead059385a3e7271be6069e03020089030303030501cd000506010000000300050401060601030306000303060700100101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block23 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨101,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block22 (.nil))
      13 750 0x30302000a0c0106100105620109100103030603000f0286010888e49cb4810105e202d40b000b028601f101c100820fdbdca10101beb30fa40f000a02860105c10281008205dda9890133f607fd030311000e039e0110e4d9c706b7c0c30fccbefb059fa5f70d9c89e302eef0df0c83ef9701d6d6931aafba911082a18d19979fc50eea86c116e6eaad0cb9d1a915cecfe10ba1b6dd0fd5cae505a8b1e10ebdb099049097950c8cfb8101dfe1fd0af4e0b547c7b119a0abaf0ef392ab188890e30ddaf7df15d7dbcb0baac2c714bfc0ff0a92a7fb04fbdbb918bdf2f503e3c0ed17a5d8a9128f8be707e1f2e302cba6a1270ef404a301a0001803ec0104e2b9b1b2d30105ac02cd030300890f000603cb0101df01bd008216ad9ea30101b0b10efe0303008914000601b501048d01f8008204f09c9d0abbe5c10ab9b8d904ebc2cd0ab2b2a104e4bc9504e28fad0aadd8d107c6ddcb01f8e7bf01f6bad707c283fb01efb49f07bafdc307b8d0db01eadacf01daa0f707a5ea9b07a3bdb301d5c7a7079cb6fb01cec0ef01cc94870797ddab04b0e2a509fcabc909f9fee104ac88d509f2f8a904a5829d04a2d5b509ee9ed90787a3d301b9adc701b780df0782ca83049bcefd09e798a107809d9b27308d07e901a7000701fe0100000200070282010da0e0e7e8b51089e597ac9915dbedf6b3e118c4f2a5f7c5088fb8a1e2e90af8bcd1a6cd10cac5b0ae9513b3c9dff1f905c6e3fee08308afe8aea3e70e81f18dabaf10eaf5bcef9335bbb8dab7039ebfe89e9b08f0c8c7a5e30bd9ccf6e9c714d5ba9eb6ef17bebecdfad31d90c7ad829b01b6fbeadeaf0fc491d8b1a312ad9687f58717ff9ee6fccf1ae8a396c0b30cfbbdb5aebd0fe4c1e4f2a115b6cac3f9e9189fcef3bdcd07ea94efa8f10ad3999eecd510a5a1fdf49d138ea6adb88105a1c0cca68b088ac4fbe9ef0ddccddaf1b710c5d28ab59b02d8eca9a3a505c1f0d8e7891697dae9bce3270de70498030200890303030303000303050001fc00060401030302000b0101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_36Block24 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨101,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block23 (.nil))
      14 272 0x601ea0105938686e903a3dbdc8d1a8bafeecd189c85c3f10eefb1eea50d8087c3c909a1b2ee9107b288c3b506bab3ae8704cb8983ab6cb4adf319c3b2eb8f1096df95c30ea7b4eae70ac8e095af08d9b5ead309898dfcc30799e3d1e703bb8efcaf01cbe4d1d312e5b9e3ff10f68fb9a30d97bae3eb0ba890b98f0ab0bba3e108c190f98504e2bca3cd02f391f8f1148ce78b9d129dbce0c10ebee88b890ccfbde0ad0bd7e8caff09e8bea0a30689e9caeb049abfa08f03a2ea8ae101b3bfe0853beacad727129804b40302008901ca00103c01060100074201070e01073c010601010300000300091001061c010500020008040100000303030305000303040b0005040103030603000a0101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block25 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨101,1,false⟩],113,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block24 (.nil))
      16 562 0x3030200100e01030302001002d30110c0e3b2e903ce90cdd511b09c87bd04bdc9a2a9138f8db0e5069cbacbd11aedc3b1078bf3a0a50ac4b68edf11b5bbebd30bb3eee3b312a4f4c0a70d92e08cdb208da7c70e8298e1af018fc5fc9b12afb488d305bce1a3bf139eecdda706ac99f893019a85c4c7088b8ba1bb0289be999b08fac3f68f0cb386e4c913a48cc1bd0da2bfb99d2fecd4890f81b0e2c5028eddfdb10ff0e9b79902fe96d28506b6d9c0bf0da7df9db307a69295930e9797f28711cfdae0c104dd87fbad0895cae9e72718b9058e030201c700092401075a0108720101a4dca281015a8409b90a00061d010601000b02cb0102aff9d5b3e90106cd02f3030300890f000601ef01029401d3008201828e899bbb0113e905831100101e0106dc02b2008256d2b101409808d9030310000501b4010501010801ba0111cc8edf13df96bb1885a5f30184d5cf0be3fc9b0df783f7129d93af14b09b8b15b9def917cce6d502df9e8d04f2a5e90fd1ccb511e4d491168ae3c9189deba50481a7ad0694af890ababec10ccdc69d17acece92c9cc504d2abfd06e5b3d907eef7c70a81ffa30ea88edb10bb96b70286e5830499ecdf08bffc970ad383f30bdcc7e10defcfbd1295def514a8e6d115b2aabf17c5b29b18cef68927159f04d403020089030303030301a90005370106040103030000000001ab8ed3d9b9010ab703a20299030300892ab792950116edae36db03030089000004000081002c00090801030305000303040700060101000100
      (by decide) ⟨56, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block26 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨101,1,false⟩],103,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block25 (.nil))
      16 580 0x3a9c7a5aad10105fa039c030300890f000601e80101f401ea0082030311c603c200820e00081f010503f701eb0397008203b4cfd90138d209d40e0007048201000002000b01b7010eebd5f71083a2b312b2bbab13ca87e7058886d3069fd38f08ceec8709e6b8c30ab29ee10bc9eb9d0df984950f90d0d14ecfbd01e69bf90495b4f105ad81ad01bfb0b502d6fcf1058695e9069de2a50c93e0d10dabad8d0fdac68510f292c111bdf8df12d5c59b4cded301e4ab8f07daa9bb08f1f5f70ba18eef0cb8dbab0d84c1c90e9c8e8510cba6fd11e2f3b912aed9d713c6a69314928cb12716dd05960302008901a3000502d9010502a9010806010602930102a38097a2bddf010fe003d00c000602a7012ef9e4e50103ead514a00303008901a7af97a7c90183b4a69ddd3bbec48a8517c3d3809903acae868ecd0388b39584e102c0bdb2f189029cc2c1e79d04aeedbdc28f048af2ccb8a303c2fceaa4cb039f81f99adf01eb9bc3e9c301c7a0d2dfd77faaf0cbff5bafffc29301acc8b8f7fb0188cdc7ee8f40d7e5dab71cdcf4d0cb03b1c7a7deff038dccb6d59302c5d6d4c1bb02a1dbe3b7cf04b486df92c104908bee88d503c8968bf4fd03a49b9aeb9101f0b4e5b9f501ccb9f4b0890184c4929cb160c9a192c502f2f49cedb702cef9abe3cb028783c9cff301e388d8c68703f5b3d4a0f903d1b8e3978d019b92f6b2af270bc081238a0302008901fb000804010001000908010303050003030400000033ad929ad9011df705860303008918000a0c0105010103060003030606000a0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block27 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨89,2,true⟩],183,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 1611 0x6029b01030303030605000902950102c6f68501ddb0a301c8a2a90331fa08e20303008913928499bef91b8a96a583ad0de8e5f68ea515e0f881d2d90396a9afacfd0b8ebbbaf1b11afedfd1fa9905e59d97c0dd18aa90c0a1ef0390ce85e8b31380f29cf19b1af984a8b5cf08aeb5d68ff310a6c7e1d4a7038597b2df9f0afda9bea3d305c8d4c7e9eb0dc0e6d3ae9f1fb6a4b9970897c8affdcb12decea3d5df1ad6e0af9a930db5b080a58b15adc28be9bf0ae0e0eecce112d8f2fa919505b7c2cb9c8d0dafd4d6e0c117f6dacab8d502dd988fff9912cdbca788811ac5ceb2ccb50ff8ed95afd717f0ffa0f48b0acfcef1ff8312c7e0fdc3b707faffe0a6d90ff391ebeb8d05a6b0ceceaf270bfc04a50283000605ab010805a901050a9a0190d09a8102b4bafaa766e8fe8d03409809fe03030089030306000d99cbb2df0ac2d39a830594e2e8cb02bdeacfef09f0efedc30799f7d4e701ec87a3af13faeda3f3039fb8e38b48c0caaf1080aeb2970da9b699bb14dcbbb78f1285c39eb30cd7d2ecfb0a80dad49f08d59ec7f105fea6af9550b5fddd12df9bfea105acc382d502d5cae9f9128db8d1e10fb6c0b98513c0ea91bd10e9f1f8e10bbc81c7a908e589aecd10988ecca10dc196b3c50893a6828d05bcade9b114b2a38bb511dbaaf2d90cadbac1a109d6c2a8c51189c7c6990eb2cfadbd0984defc8506ade6e3a90ab890bbe107e198a38502b3a7f1cd14c28df291078fb4f6c504b8bcdde913f0aac5d11199b2acf50fedf6a0c70d96fe87eb07e98dd6b3059295bdd70cc59adbab09eea2c2cf04c0b2919701e9b9f8bb05f3e3d0f3039cebb89712d4d99fff0ffde187a302cb888bd714d9ee8c9b0fabfddae30cd585c2870ba9c9b5d908d2d19cfd03a4e0ebc54de8d2e90880edf0bd05a9f5d7e114e1e3bfc9128aeba6ed10dfaf9abf0e88b781e308dac6d0ab0683ceb7cf04d892aba102819a92c555de86974f2d9d08d1030200891ce6e08de2ef069baebdf28b158ece81c7c31cc89de3b29f05dea9e990eb0d97f9cafbc71c8b998ed0ff05bfe7bee09b189f9088c3a901d3deb8d2c510c6fdfca7fd1880cdde92d90196d9e3f1a508d0a9c5dc8117c3c989b1b97897b9c0d50f8feffe849d16c9bfdfeef907b7ddf1e8f10ef1add3d3cd168cbb8b8dd91dc68aecf8b50eb4a8fef2ad15edf8e0dd890ac89ff8e4d71281efdacfb302f08decc9ab0aa9ddceb48711c4eb85ee9318febae7d8ef09ecd8f9d2e711a6a8dbbdc30680cff3c5910dba9fd5afed1cadbf9985a505e28dc994c118c1b692f7cf01f684c386eb14d5ad8ce9f9270aeb049d03020089030303059f000503a201000000000583ccdef307fdc6bbc70df1b9f4ef10ebb3d1c309c7dbf6d70cc1d5d3ab12b5c98cd315afc2e9a712cffaa69f15c9f482f305b8af928b08b2a8eedf018ed193f30488caf0c709fcbea9ef0cf6b886c30eb3b4f4ed11adaed1c1019be9e0d90495e3bdad12f7c48cd115f1bde9a505dff8f8bd08d9f2d59105faaa928908f4a3eedd0ee897a88511e29184d90abeb9a9ed0db8b386c113aca6bfe920e7f2ad0b8dccf6d10e87c6d3a513fbba8ccd6ffbbf910fd1dc8eb512cbd5eb8902ba90faa105b48ad6f502d4c293ed05cebbf0c10bc2afa9e90ebca986bd0798d1abd10a92cb88a51086bec1cd1380b89ea114bdb58ccb01b1f6bf8f07a5e9f8b70a9fe3d58b02fc8bfa9f05f685d6f30be9f9909b0ee3f2ecef0c84aaa9e70efea486bb14f297bfe301e6d8f2a710c8b9c1cb13c2b39e9f03b0eeadb706aae88a8b07e7e4f8b50ae1ded58910d5d28eb113cfcbeb850cabf490990fa5edeced1599e1a695028ea2d8d903cb9fc78306c599a3d70cb98cdcff0fb386b9d310f083a7fd13e9fd84d115a6f9f2fb4f28ae08b10302008901070398000c01df010691cfc7a704b2b287c373f787fb078894b387069fbbdf8304c09e9f9f0181e39fd7079680cae306a6b1eaf104c794ab8d0188d9abc5079cf6d6d106b49e82cd04d580c2e90196c5c3a107aae2eead06cff6b28504f0d8f2a101b29df2d907c6bb9de506dde2c9e104fec589fd01c08a8ab507d4a7b5c106e4d8d5cf0585bb95eb01c78096a307db9dc1af06f2c4edab0593a7adc701d4ecadff07e989d98b06f9baf999059a9db9b501dbe2b9ed07efffe4f90780b1858705a193c5a304b1c4e5b12724c4088a0302008901cb00060a0101020081040006090103030603001e0101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block28 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨89,2,true⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block27 (.nil))
      17 921 0x3df188f30101ac990e940a000a079101060002000501d001060787010c04f50181efbb0190a7d5019399a703508f09f40303008913c4dd9f09cba6bb0cf5a3b302fbeccf16f39a9b0cf9e3b710a3e0af06aaa9cb0cfc83b90382ccd506acc9cd13cffda910aac0b506b189d109db86c916febaa51787baad0d8e83c910b880c106bec9dd03998ce910bcc0c513e6bdbd09ed86d910bee0c706c5a9e309efa6db1792dab713ed9dc309f3e6df0d9de3d703a4acf309f686e11799babd03a6ccf510ca80d1179bdabf0da2a3db13f3fdc927139904ed01b5001403ab011c8af0f091cb22daf7c79c972ffb84f5b1af36cb8bccbbfb198ac4c8e5b71fdacb9ff0832cfad8ce859b33cadfa58fe717caaeb58fad1e9ab58c99f92bbac2baaf91328ac991b9dd14ca828de3991b9a88e4ede528ba969382fd2f8a9cea8dc90ec9a9bf8af11599b09695bd22b9bdc4aad52989c49bb5a10bc8fd97dedd129983eee9a91fb9919cfec1268997f4898d0a88e78488d310d8eddb939f1df8fb89a8b724c981e0b3830788badcdcbf0dd8c1b3e78b1af8cee1fca321c8d5b986ef05c8a4c986b50c98aba0918119b8b8cea6992088bfa5b0e504888eb5b0ab0ad8958cbaf72da8ccd3c5fd2706df02f701ef000601a801000008a8ff8d11e493910cc8a4891683b88d1586ee8106afeaf50193fbed0acf8ff103a3ceab0cdee2af07c2f3a710fe87ab1081bd9f01aaba9314a0e29b05c9df8f11ab83f702d480eb15caa8f306f3a5e705f6dbdb0fb1efdf0a9680d713d194db0ca5d39515e0e79910c4f89101edf58571aaf90aacbefd0590cff50ecbe3f907a0a2b310dbb6b70bbfc7af14fadbb30dcf99ed178aadf10fdeecab2711e404e101a2001401ca0101acb19f01d4bfa1029cd5ab0345e309c50303008916c2fca3078cbecf01a787870af88d9308fea48f12cfaa9b0ce9f2d316baf8df0edfd9f518b0e08112cba8b90394eae5019b81e10aec87ed0586d0a50ed7d6b118a0d8f908ea9ba50384e3dd0cd5e9e90adc80e514ad86f10ec7cfa91898d5b510bdb6cb0186f8f714a9858f04f2c7bb02f8deb70cc9e4c306e4acfb10b5b38708da949d12ab9aa90cc5e2e11696e8ed0ebbca83188cd08f10b1b1a52710dc04d50302008903030303030001c00006040103030000028ca4f5bd03a8d4e9a7029cbaaad10366df0be4030300891c00052201879cacfd038183a4bb03b2fea2e1035cc40bb013000818010303030306000193e1f29f014f9c0aef0303008903030617001e0101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block29 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨89,2,true⟩],111,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block28 (.nil))
      14 560 0x603b1010291acbca1018897c4e50ea6acdf950d9d97e7d907efaf92ad06e69a9af104d3f0abf903cadbb4bd038690f8df01fcfc81a30f9b919bd30e91fca49708e493ceeb07dafed7af05c8d4e8b704bfbff0fb04efd9f1db03e6c4fa9f01d49b8ba74b8693eb0acddcc7e709c4c7d0ab07b29de1b306a988e9f705e4beae9904dba9b6dd02c8ffc7e501bfead0a90bc2c184a50ab9ac8ce908a7829df1079deda6b506d9a2ead705d08df39b03bde484a302b4cf8ce701f084d18966efd9cd22a59def2719ea05e7030201c70005028c010701e4010801de012d97b2e90173f90adc030300890d000602dc010601000702d8010184bdf37eedfd7dddff0364af0ae70303008906f9fdf7018390b308dcedab02e5ffe70ca2cc9306abdecf0e85bbc7088ece83059397a112e3e1dd06f686d57f99910abbe5bd04c4f7f90c9ed4f106a7e7ad01c5c9f50f9694b103a8b9a910f983e506ee989177aacd08d187c502da9a8113a69b9f0dafaddb01c1d2d30f929d8f0587b1bb12d7fbf706eaa0ef73b3ab11bfb4c90bc8c78513a2a3fd0dabb6b90aafffd704b9929301bddbb127188705a50302008901b5000632010001000b36010181e7d2f501d4f1bfa746fb958d0301d2ed0f821400085b0108570103010007510106040103030003000b47016a98e8a9d1010db803da02b1030300892c8bbcaf0109e7e623ec1a00061501000000000faedbfb8f81014ffd09a0030300890303060003030303061c000a01010504010303040300080101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block30 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨89,2,true⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block29 (.nil))
      15 360 0x179c8fd7010489d314a40a0007029c010001000802e0010602900109c4efcde901a9848cbd09bdf3b2f501a287f1c909affafd8d01948fbbe109a8fee299018d93a0ed09a5c0d4df0189d593b3099ec4b9eb0182d8f8bf0990cc848374e0c2d70989cfe98f6de4a7e308e6e2e2cb4af7a19f08dfe6c7d743fb86ab08d1ee91ef3682d0c308caf1f6fb2f86b5cf08c7b3e9c12bc8a89508c0b7cecd24cc8da108b2bf98e516d3d7b908abc2fdf10fd7bcc508a884f0b70c99af8b08a188d5c3059d9497089dcac88901df86dd089a8cbacf2719cb06bf0302008903030601c200114d0114f783810101b2fb0c80030300890e0006650106010009610105ba03ce0082060006160102eb85990116f305f00900063401030303000400080601062801000001c2ceabb5d7f70114a4048f0303008917efa1f7010ee7dc27e703030089200006040100010005040103030400000500070a01060601030306000303060700100101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block31 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩],91,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block26 (.cons rankEightThird11component_36Block20 (.cons rankEightThird11component_36Block13 (.cons rankEightThird11component_36Block12 (.nil)))))
      24 337 0x30303c9fb99f69b010bb7038401f70f00085d010802c2010400030303000600081a010cfca4e69d011ae004ee02dc0c000e1a01068ee786d50115a904cc02d303030e00060282010501000502820105cde0948cbd010783020a00051a010601eb01028601bc008241c891f5b701158a04df1000101f0106930287008208ebe0a5014291089d030300890314000601bf010701b2011bbcfee70b80c8e309c1d4db18bf96d70584f8c31482babf12c3c6b7028790b309c5f1b118c3b3ad1784bfa506c889a112c7e38d028bad894cb9810fc9fafd0591cec5148f90c112d09cb90293e6b50e93c0a11d91829d1bd28e950b95d89112d4b98f0298838b598f830fd6d0ff1bd6aaeb0b99f4e709db80df18d8c2db5dabd90fdaedd50e9bf9cd1d99bbc9059ea4c7149be6c31bdac7c12710fc0495030200890303030303000303050001ac00060401030302001b0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_36Block32 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨83,2,true⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 1788 0x29988f6ed03cff7a7fb03f4c0cbb10349e60adb030316000608e90103030396029500820303000001c5e49fcde702d6cb9da9a304f89998e09b06898096bbd70bdd838b85830cedea88e0bf0f8fb88497b710a09f81f2f303df9ef8a4b104f085f5ffed0791d3f1b6e508a2baef92a10df6bde3dbcd0f87a4e1b78911a8f2dcee8112b9d9dac9bd089294a9d1c509a2fba7ad810bc4c9a2e3f90cd5b0a0bfb512a9b39588e113ba9a92e49d15dbe88e9b9516eccf8bf6d10aabcf82a88f0bbcb68083cb0dde83fbbac30eeeeaf995ff14c2ededdfab15d3d4ebbae717f5a2e6f1df198689e4cd9b0cc589dafed90dd5f0d8da950ff7bed4918d1188a5d1ecc904c7a5c89e8705d88cc5f9c313a9f3cda3c1270cbb04c401fb0012058c010896f8d8db07aee491cf05debb83b704f6a6bcab6dbfd8ef05ab91e311ccf09cbb10e4dbd5af05b2bbf28704caa7aafb02f9fe9ce30291e9d5d711a0f18b8b10b8dcc3ff0ee8b3b5e70e809eeedb0dcc94cb950ce48084890b93d6f5f10aabc2aee506a2dbcba905bac7849d03ea9df685038289aef90ae7d7e4c109ffc39db508af9a8f9d07c785c89103be9ee4d502d68a9dc90185e18fb11dccc8a5059ede979904b6c9d08d02e6a0c1f501fe8bfae9118d93b09d10a4fee9910ed4d5daf90decc193ed02baa1b0c501d28ce9b901e3dba112b1bdad850ea8d6c9c90dc0c282bd0bf098f4a50b8884ad990ad3fa89d309ebe5c2c7089bbcb4af07b3a7eda303aac189e702c2acc2db7283b4c309eeedb707efbda2ff0787a8dbf305b6ffcddb04ceeb86cf4684a39312f5ddf4f711a5b4e6df10bda09fd3108995fc8d0fa181b5810dd0d8a6e90ce8c3dfdd08dfdcfca107f7c8b59506a79fa6fd05bf8adff1058b80bcab04a2ebf59f02d2c2e78701eaae9ffb01b6a3fcb54e8fb5a91a8591e34f2eb408ff030200890bc1c695cdeb06e0a6e7929718f9b6d7868f149897a8cabb188dc98d8bb713aca9decfe309e9eb81d8bb0588cbd39ce710c5e3a2b4cd0be4c3f3f8f902a2859781d1199cb4b5b19d01b697cd86f918b0c6ebb6c50eee888ebf9d0a8ce8e083c91ace9dbc829115ecfe8dc6bd0caabfb0cf9507c9a08293c10bbed1e6d4bd06ddb2b898e918f6c2a88ce11495a2f9d18d03f6ebfbfdd31af19b9aad9f11aedcbdb5f70ccdbd8efaa310c2eef3bb9f0be1cfc4ffcb029f90e888a31999c086b7ef08fb8988e4b50499e9daa8e116b2f9ca9cd911d1da9be18501b3a39e8dcb18add2bcbd97088f9bbee9dd270b8f04b304fa000601da0103030303000506010604f2010303060006c796fc9f049aa7fd8b06b0fdc8f304848ec9df0684cae29b03d7dbe38705eeb1aeef03c1c2afdb05e3a4d59903b6b5d68505cd8ba1ed03a09ca2d905a0d8bb9502f3e9bc81058abf87e902ddd088d5049bc0878d01eed187f90485a6d3e101d8b7d4cd03d8f3ed8901ac84edf503c2dab9dd0195ebbac903b7cde087018adee0f303a1b4acdb74c5adc702f581c6834892c6ef02dee892d731f993c302d3dbb98126ecb9ed02bdc285d510d386c102b2b5abff05c6aceb02a7a8d2a9272a8108d50302008903030601cd000503a0010000000011a988a3950ccad6c6a9038df38cd11397f1d6ed10a8a9add90bc9f7d0ed028d949795129792e1b10ea6ebc2e109c8b9e5f50bd6ac9d1095d4f6b90da68ccda508c7daf0b913f3a7dde90f94f680fd02b1c4ff8312bbc3c99f08fee08fc704a0aeb2db01b0e689c711bae4d3e307fe819a8b039fcfbd9f1497d8c5d70fb9a6e8eb05fcc3af93019e91d2a71396f9d09b0eb8c7f3af04fbe4b9d71db2dceb0e939f84ef09b4eda88314e0ba95b3108288b8c70d92c08fb308b48eb2c713dfdb9ff70f81a9c38b0b9182a4bb06b2d0c7cf11de9db4ff0cffebd8930a90a3aeff05b1f1d29310ddbebfc30bff8ce2d714848c87e50fa5daaaf905e8f6f1a1018ac594b51383ad92a90ea4fbb5bd04e897fbe509e69ef91181efa7b10ca3bdcac502e6da90ed12f0d8db89108190b1f50ba2ded58901e5fb9bb111eff9e5cd058cc8e3d32e9786e70bd9e3f49706fbb297ab048be9ee971495e8b8b30ad984fedb05fad3a1ef0dffd2c6fd09a1a0ea9114ccedd7c10feebbfad5038b8af8db139589c2f706b1d8c0fd4f28f608d003020089010200810398000a01d20104bafddff305fca5ed9f01e097acb703a1bfb9e303c9a9a0ff058ad1aeab6ec2edc302afeafaef0390bf81c504d1e78ef135d8ce8901f780dbb5029eeac2d103e092cffd06e2e2ead50185ac9cc13bc1c4e901fce9d29504ffb9eced06c0e1fa9906e8cbe1b5018b9593a1048de5adf905cf8dbba506afe1c1fb52aaf3e703d4fb8ebf0596a39beb05be8d838706ffb590b302e3a6cfcb04a4cedcf70585a2e3cd06c6caf0f902aabcb09103ebe4bdbd04ccb8c493068de0d1bf06eeb4d8952725f508b90302008901c800060e01030306000103008108001d0101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block33 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨83,2,true⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block32 (.nil))
      19 1199 0x16decab6f2e334f68ce5d98f04a181ca94e722b8c3f8fb9315e7f7eda1af33ffba9c87db03aaaf80c3b321c1f1afa9df15accec8b8d533c490f79f8102ef85dbdad92186c88ac18514b5fbfee7a132cdbeadcdcd01f8b39289a5208ff5c0efd112c8d6ebc4b930e0999aaae50b8dfee6bd1ea2d0adcce911d284a1f3852fe9c6d0d9b135d6c3b1ddc91dabfde3fbb51196dafd8aab2fae9dabf0d7359b9a8cf4ef1cf0d4bf92db10a088b3b8f72eb7cae29fa334a4c7c3a3bb1bfa81f5c1a70fe4df8ed09d2dfca1bdb6c933e99e9ebae11bbed8d0d8cd0fa9b5e9e7c32dc0f898cdef21abd5b1dce52707e1039201ee000803ac010aaad0a514e7a1a914dedfc10a99ccd514c59a890a80879d09f7c5b514b496b90f91cd8304ccba9704c3f8af0f80c9b304aab2f70ee783fb0edec2930499afa703dde2cf0e9ab3d30e91f1eb03ccdeff0df8acb303b399c703aad7df0de7a8e308c4dfad1381b0b112f8eec908b3dbdd12dfa991089a96a50891d4bd12cea5c10dabdc8b02e6c99f02de87b70d9ad8bb07f88f8512b4e0890d9296d32714b9058d01a1001403ac011ba3d49e86dd0fb393a0fbf1309d97fadd9924acd6fdd2ad21c598e0939115d4d7e388a536bedcbce9cd2ace9bbfdee124d5fb8199ab18e5ba848ebf0184b889f8e72ddefde0e4fb2af7bfc3a5df1f86fec69af307a5fccc859b3480c2a2f1af37bac8c7bec72bca87cab3db13e985d09e8307f8c4d39397059186b5d3fb31ebcc8cc08f1a8aca92aab70e9a89959fcb08a1e8d6da9534fcaeadc6a91d9bacb3b0d111aaebb6a5e50ec3ad98e6c902d2ec9bdbdd23bcf0f5bd8517ccaff8b29911d48fb9ece305e3cebce1f726cdd396c39f1add9299b8b314e4f1daf2fd08f4b0dde89102fc909fa2db2707a5038a01ef000601a90100000cd3b7bb04c8e7e70a9bbedf0290ef8b05abcda71388f3f302f3d4cb10d0fb9701d7d89d0fb4fee91587d5e10cfd868d1097e4a9088d94d50ddfebcd05d59bf901c890810fa5b6cd14f88dc50cedbdf110889c8d07fdccb90dd0a3b105c5d3dd0cb4a78304a9d7af09fcaea701f1ded3058cbcef12e9e3bb02d4c49310b1eadf01b8c7e50f95eeb114e8c5a90cddf5d513ccc8fb0bc1f9a712b0cccd27139d058101a3000e02f801065f0102c6efe0d902eabcf1df02f1cca8ad0376910cd11400081a012cbbdbed47edd2db019db4a0ed036ab20c991200071701071d012bf1b5d7015b8b0bd40303008903030600110006029b01030303030605000902950102c1d0c50295bb8b01cac9d10339b809b3030300890cb39c9bd9e106bcb0d9f8b513fd8d89b4ed0e86a1c7d3c109e2bbb1ebf503ebcff08ac911acac9fc7810bb5c0dde5d51591a4d6b4c70f9ab994d39b03ace29190c316e4aa82aea712c0c3ecc6db0cc9d8aae5af5c81a7a2d71493c998c0bb0d9f8298eb8307a896d789d714e8f386c68f0ef287c4e4e30acea1aefd9704d7b5ed9beb1298929cd8a30ca1a6daf6f715fd8ad3c5e910869f91e4bd0498c88ea1e517d08fffbfc913aca9e9d7fd0db5bea7f6d101c7e7a4b3f914ffaf95d1dd05acdfdba1bf18e4a7ccbfa30cf6d0c8fccb06ffe5879b9f10dbc8ffea910ae4ddbe88e514c0c1b6d7d7270de204cd03020089030303028a00050501030302001f0101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block34 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨83,2,true⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block33 (.nil))
      14 542 0x2b83ff99a2c921f581cd828d0fd786b4c19506c888e8a0d90592a3b2dead2898b4ae9df115fab995dcf90cebbbc9bcbd1eaec4879c9f159fc6bafbe30381cba2baeb2687dc9dfaaf24d1f6e8b8831bc2f99c97c709a4fe83d6cf1680b7b6930583cde38fcb2889dedecf8f15ebe3c68e970cdce5f9eddb0ba780c4abaf029882f88af31c8f96a7a9fb138098db89bf24c3a198e9a11bb4a3ccc8e50996a8b487ed07aae7e7b12ae6d3fa858521d7d6ade4c90fb9db95a3d106aaddc9839517ede686e2f70edee8bac2bb28d5fbe9e1c31fc6fe9dc18704f4f893c0e927fb898f80ad0da98385808f2707ed03bf0302008901f1000616010edcf3f90119a405d603030b000702b0010738010832014de6cdfd7c8dcbcb29af99990301f2b8108d1200192e010b2c0114d3a8ef0101c5ff0f97030300890e00060401060002000601d001030303030605000b01ca0101c5deb301ccefbd019ac5df035c8f0ad00303008910c1b4d706c7979306eeadcb118fe1c707e3f0f31285a4ef12acbba708b29de303b58f810dd6c2fd0dfdd9b50483bbf10ef39cdd04f8ff9905a095d10fc1c9cd11d3e6d507d9c9910880dfc912a293c508f6a2f11397d6ed13beeda509c4cfe104c7c0ff0ee8f4fb0f908bb30595edef1085cedb068bb19706b2c7cf10d3fbcb0bd6ece901dccfa50283e5dd0ca599d907a88af711c9bef30cccb09127168a059a0302008903030303030001c00006040103030200130101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block35 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨83,2,true⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block34 (.nil))
      17 327 0x60a010a02bc010802b20103000c9f99eea90af2f880dd089ab4a5c506ee92b7f910e993fd0c95fec4c909bdbae9b1089198fbe507bb8884ff068ee697b303b6a2bc9b028a80cecf08de8ec8eb07b1ecdb9f04d9a9808703ad8792bb0ba49bd0c309f7f9e2f7079fb687df05f3949a930cc7a294af0b9b80a6e308c2bccbcb07969addff06c089e7990593e7f9cd02bba49eb5018f82b0e907e390ab8506b6eebdb903deaae2a102b288f4d501dbf7fdef2fd690a30b88c9d3a309dca7e5d7098696eef107d9f581a50783e48abf2719d9069c030201ca00055e01077201066c010000188892c1010185a90b0b00051f01065a0106010007560101bfd998b6e9010fb903fd02c0030300892b89bac50121ebe342ca0303008900001be6e698bcf9015bfa09f50303008930000a0601030303030605000c010105040103030403000e0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block36 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨83,2,true⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block35 (.nil))
      16 1037 0x60893010301000504010303070016a88ac925f7aeb753d6aee50305c8bc17da1600052d01a1a0fedd013d9d944ed1030300890e00070101091a011df980bb0104d7e515e00a000705a2010003030604000501f7010605960109effbfeb102aff0fdfd08e4a5ff8501a49afed106ccfa80ad09e794c0f105c1a4818108dbbec1c50aa8cbe1e702e8c0e1b3099cf5e2bb01dceae2870785c9e3e30a9fe4a4a705f9f3e4b709948ea4fb3fc5e7db03d9e0a89f0a8e95a9a702ce8aa8f307f6e9aacf36deaa9b06eb93aba30a85adebe77895cb910492b08bd50ac6e58cdd0386da8ca908afb98e856fae8dd107a3e38ed90abdfdcf9d01b0e5aec704caffef8b258faf9b03bfa9efdf058cb7908108a6d1d0c509f3def0e72719fd06fb0302008903030601ca001103cb010ddbb6c90101cde20cef030300890e000605cd010601000705c90105d0b49bf73187c5db08dbf1a0e303bcc4cac705be89e6db1edd90bf08c9c6ebc703aa9a95ab0599b4fca309aee9e9e708a4f2818f0385c5aaf305878ac787099cbfb4cb0892c7cbf302f39af5d704fdf5acb90993aa99fd0889b2b1a502ea85db8904ebcaf79d0980ffe4e107f787fc8902d7dba5ed04c6f68ce508dcaafaa907d2b391d102b386bbb504b4cbd7c908ca80c58d07c088dcb502a0dc869903d8f7cdbd07eeacbb8106e4b4d2a901c587fc8d03c6cd98a107dc8285e506d28a9d8d01b2ddc6f103a1f8ade907b7ad9bad06adb5b2d5018e88dcb9038fcdf8cd07a582e691069b8afdb97bdea79d0386b8ddff079bedcbc30691f5e2eb72c98ccf02f48ea8e30789c396a705ffcbadcf609ed7b302cfb9beab06e4eeabef05daf6c3973bc9ecfb02bd8f898f06d2c3f6d305c8cc8dfb299fb7df02b3f9eec106c9aedc8505bfb6f3ad208a9d9102a1cfb9a506b784a6e905ad8cbe910ddfe7f50298ba9ed706adef8c9b05a3f7a3c304cacda7028fa5848906a4d9f1cd08afb4a8af4f44960cef0386000602ab010ac5cea101169806a603030089030303030300130008060106028e01000031cf9a89a2ef0117a904b5030300890ff2fee50105d6c818d20303008930df8cd7f902d4bda4e09d0184ccfe93851cd4eaecb902aca8e1899d01c4b0cde2d1038096d2c4a902989ebf9ddd1eb79ff2ff02c295b7fba372a591ae8b0aacfe87bf029a80f4a4a301b288e0fdd702edeee5dfaf0285f6d2b8e30385bdf1d7fb029dc5deb1af4dd5b7e49702f1b3cfecbb01f5b19adaaf018db987b3e302c99f8c95bb01e1a6f8eeef02f39684f381028b9df1ccb53badcaff9d02df8be387c101e389adf5b57b919acee902b6f79fb0c101ceff8c89f502e0ee988e8701f8f684e7bb2985de9aa302cce3f6a2c752fcd6f7e902f6daef808d7cf3cfd5af271183da2ad7030200890288000804010001000504010303040300100101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block37 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩],83,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block0 (.cons rankEightThird11component_36Block1 (.nil)))
      16 275 0xaadc1bbc11acefecbef12b5a7c9850302bca30fbd05c01700086a0102b693a0f9038fb484b7179eade5fd0301bfa18301889a17000c1801028fd88fe701019ad19c7cfc0c000b47011101e2010bb9a59ad108baf9e6bf0fb6ddf2f50301d2e70cf20581170006140105000ce5ebb1cf010186beb774c60303008912000a01890101b90184008201f5cda50128de05dc0f00085c01063b0102c1e7bdde9d010bd903880b000643010641010601000743012c9cdbfb31a998f525d0baa70303a78112e6030300890000030300000303018c79008205f296daf5a30108db9b1ec4030300890303033600050a0103000000000500070a010606010303060003030607001001010504010303050300060101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block38 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨29,2,false⟩,⟨79,1,true⟩,⟨103,1,true⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 300 0x60a0106060103030703000501cd0117067120200c4b39383c180d0c00000023241e2128200811106f282b05110e1f00092f01436947197329240c181b1503150d00056d016445180808080d01831d03101a0e040201010112140005180103000000010600810303080b000801010501900101bf040100004401c711480d26111d01a340231300051101334d2c1367087301863a0b01020c000000181d0d31670354018d655e0c010b010e21000b01860101a302000556019f0201be10136f2b186a019618070a05020000030307001f2b6c7c190d422001b11e120c0b020e000000331e0c300c1309122d01893018230d0c060302010114000000030308004700080c01019502010000010700810a000a1b0102a985f8cb01029796af01bca50303008911000d0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block39 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨79,1,false⟩,⟨103,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block38 (.nil))
      16 320 0x30302000c019a010843281702a6174f5a1807654503250e00001200050187016201f21512187f377402018406070c0000007001ba1e0901ae1a301001080a1f00065501086701c502614d170140262209019f30180e0006670118337d5f04285734130546030c05040000030305c69ef2c50103c4aa15971e001776010606010501c701070003030800010700810a0008510101c30201bd2a061d0a763704183216010c0501c10258284f033911650e351312360c050602100504000009c5e197011fc505cc0303008906c9faccfd0102daf712c64200062b010401000f01010651010000030304c6aed68501079c8e1be5030300891300063c01018ce3b093010b87b522b20b0006230103d8c4929b0108bdce1e8f0303008903aaa8d4c3dd0106e9c9f502b1dd030300890000000003030300030303030300000000003300
      (by decide) ⟨52, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_36Block40 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨79,1,false⟩,⟨101,1,false⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 221 0x303030304000601b6010106008101f5020190032f565d1e01ad3016030a0501f1021b481d018501222013019a3118010c0504002a000606010501ab01070001cb02300e09043201880116019e04085c04010e0501c702030000358ab7d1118b8eff2fcf97d50320e605da0303008906cd8ed8f50102e8e712f53d000623010401000c0101062e01ddb1e3c6b30121e1059b0a0008130114adec869b011ff4ec39aa0b000b2c010532010303000002c7efd7bb0109d802e50303008909d2d9a3010994f01edc0303008920000606010303030003030600000000000c00
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block41 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨79,1,false⟩,⟨89,2,true⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      22 243 0x50295010545010303030300050401065b01060401008002000a7b010389020300053c018804020300051a01e502200e4a050601fb18111f190c0e000506010401000512010103008104000a0101054d01ed04010004000606010501a4010700573e5e712f270198360190010e00081401643001c6026d0a1f01f324020a00000f000504010c7801029702000003030296040200002fc7cfb916a1909707b5dadd032a9f061d00050f0176b5f3bdfd0103d0d515bc030300890f000901010b3501030300005deab1b3010cdd03950303008902adf39eaadb010c84b222ee030300890303030003030303032a000a0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block42 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,2,false⟩,⟨79,1,false⟩,⟨83,2,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 207 0x3030200124c0104c30200060801c20100070f019b01000608019a04020300050a010901d80104890401000500060601054d0107000200060401008002000749010701b00102e904010000029102731701a6020b3b0501d44606100301010e05028f0202d01924286051515a07010a05028d02050030000f0e01030303030080030304000303030001cb02010000030301ad01a4008201d4f0b4c101c8f0d8e88f42faf2f8850327a506f83100062601142401019598bb95a5010496a3178303030089100013010100030300000500
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block43 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨79,1,false⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block40 (.cons rankEightThird11component_36Block39 (.cons rankEightThird11component_36Block41 (.nil))))
      20 223 0x99ef389ff1f9d81edf123cfeb9bbb03028dc10ea50303008919000804010a450104c3d8e7012cdb05f80900062e010608010401000501aa0108260146a2baf6cf109bd2c2e105b3f0ebcb0372e609f11400062601060002000a220123f8aaf0cf08a5cee8e102e1efcdcb0366ea09c31400065c0106040106000303030306000652010496f4ddfcc902f2b2b0a1877bbbbae0ad031a9a058c0303008902af83cd0102a09f10f403030089000000001e91b98f0118bc04f6030300890bfac7f7970117918c36990303008903030300034d00070701030302001d0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block44 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨29,2,true⟩,⟨79,1,false⟩,⟨127,1,false⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 409 0x30302001402e8010e8cf8af9701019bd90dbb0b001254010a99adc5010493a417a803030c000602a70101f70201000006001002a10134d49ab30120848d458a0303008902c99ef2cf9901608ca877d4030300891e000e02be010982b1edcb0102c7f3a601cfa00d000802cb01030322cf8e890190b9dbcd02ec8ef6d503d9f9c4995db697ed01cba0e5b103a6f680b90494e0cdfd7ae9dcdf01e8d4aaa303c4a9c5ab04b29492ef01b5d0e6c302a3bbb48703ff90cf8f04ecfb9cd302ab9efa8b039989c7cf04f4dee2d705e2c9b09b02e68683ef03d3f0d1b305afc5ecbb069db0b9ff0383b9c8e103f1a496a505ccf9b1ad06bae3fef103bea0d2c504ac8ba0890687e0bb9106f5cb88d503dbd497b704c9bee4fb06a59480830792fecdc703f987dca904e6f2a9ed01ccfbb8cf270cb9ec28b1030200890001cd00120601081c01b702080c181739291619190e070415010e0502000003030303070001a902082f0c050c2b0c2503170a2111130201100501a70203340014010106180101ebb9c5c8e10107d7d9f302e6fd030300891200050101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block45 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨79,1,false⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 100 0x303020008330104b1e5eb011ba90796090008410103030000010406000543010835010200810303040600080e01052501000100050401030306000b85a3e50117a406f50303008903030314000713010103008103030600020300810c00170101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block46 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨79,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block45 (.nil))
      15 1404 0x7ccbdab068ba1c50bb5f5970328f008b803030089399b88814ebfd0cf3dc4a5c5037ad20ecf26000802b00119c6908318f7c7ed1ff0fecf0302eff819a80303008916000808a70110e2f8f7b7b517ecdcd8e9a92680a49bcd9106cd98d5db8503c19c95b0c90acafff6e2bd18dec7b9c6a51fe8ab9af89923ad9d8bd19303fa91c5df87128dd988c2ef1997bce9f4e3168bc0a9caa71d95a48afc9b04ebfca6bc830bf5e087edf72284f68ce0cf02d1eac6eec310e5b289d2ab17ef95eb849f14e399aad9e31becfd8c8bd703c3d5a7cbbf0acdb988fdb30e92aaf9d6ad159c8edb88a123afd69dec8903fccad7f9fd70ce97cfc107fab1f981b5168df9bbe59d1d97dd9d979120dccf8df08b01a9c3c7fdff0fbd8b8ae1e716c6eeec93db1a8be0dcecd52195c4be9ec924dab6aef7c327088203de030200893186be990102c3ab17dd0303008961b1e6fb0107ca82298d028a000c08a6010c08a401082f0104000303060500052701049e8497011ea307ae030300890303031000051801030301f601ed008203030a000607e3010601000907e3010aa1fd9d04dc99f315f9eed1032486088c030300894fd7c6d73ed4e7d93ba187f3036c930e8426000807a70114f999bbd3018e8ed587a77bb6eca1cf01f4cca7eda343afb1f0c701bcc4edbc9b01a9ed84d6c31dffe0a59701a09be2daaf14aebea98301d6d5c3ab7aec918eff01ced1fb8fa342e4d6ddf7308cedf89f01a9a2a9c3f363abd7ab9d01dcc192f6f101c9e9aa91993dfc85dfed0191e1efe09105f4cbaee501f89fc2c68d6cb29e94e101eecea0c9f962e0fc98cd508993b2f501c99ecefec91881d981ed01919794cdc17ebfabe7e901f7d4e7b3bd028090d38ab174a3aed98561cbc5f3ad01dae181bf8129c48bc2a501a2d9c78df9019081dea8a10494b9f6f50186b0bcac8d01ffc5f7f7e101ecee8f92896180eae0dd01b4e6d4e18128f9b0afd516a1c7c9fd018fb78395d149c0b0fcfb01c2d5ecc8cf01affe83e2f72490dfb1cb77f6c9b1ef01f18c84fdc301deb49c97eb52c6f7e6bf01d4e2fa9bd748f5d5eaab369ded84d301afb3a8d0a702839992d0cb77abee9f9f64d485b9c701dde9c1859b0197f2eeecc50c85cabb9901feb0c1d2c172c39da19501c6a987a1b93abbe2f08d27e3fa8ab501a0f9b5d6895b82e3bdb301d4989f898701c1c0b6a3af35d391f28301f4df9fd6ad68f1fba58122fba98cab4f1dbf07a9030200895185aceaad42c7b4b68125cbc3cda9178dcb98fd60f78e8ba152b995d6f535bda4ee9d26ffacb9f168effedbdb5ab286a7af3db695bed72ef89d8aab78e1dffccf6aa3e7c8a34da7f6dfcb3ee9feab9f06a685c6b7018a87aa8a8b6d8bb9a1b35ecdc0ed871697e6e7ab07d9eeb2ff7cfd9ac2a76ebfa28dfb1e90d7b7e50fd2df83b90184f68b92e176b892deb52e82b8d8d91fc4c0a4ad02c8cfbbd50186a9f3ffa935fba9a99327bdb0f4e70ac1c08c8f018ea2e4cfe33df499f9cd2fb6a1c5a171a6f3e78b2702c4bb18a603020089000000058f0007029d0116fc89c8a5831bf2acf194ef25def3c2f4c77694b6a6b319c5c582d5cf1ebbe8abc5bb28a8aefda59303bfcff0d6ff1aeaa2dfedf51fe0c688dde129cd8cdabdb904e4adcdefa51db3de9a9ec122aa81c38ead02b7c5dfb08507ade9889ff122c6d58effd927bcf8b7efc507cabcd4919d0cc0dffd8189259090c9b0a527b1bce2910a93f88ec1e90f8a9bb7b1d526b4eea6c8cb01cc8f99fab70bb8d5ebda8f10aef994c9fb28fea9e0f9970495cad4ab830e8291a68adb12f8b4cefac7448588d3bd05baa8b1c3a90fa6ef83a381149d92ac92ed01e8e2e5ebe306df868edbcf1e89d8fdf2c527078803cb030200894398e9ff01029d9116e4030300890280eff09d0106d7b527ba0303008900028e0005040103010005050103030200110101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block47 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨79,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block46 (.nil))
      11 1679 0x78be3eb9f1680b680c30ba9c29ccb1a9e94b1ef13e4feffa322d9d194c71882ddb0cf26f7afc5f304d79d98eb13cbefae8f08f4fbca9717e9cddfbb11b0b8acef20a58ac29315ce96de9b24c2e8f3bf03bcf9efd112b1cc84f507dad8a0fd16cfaab6a110969583d51f8ae798f914b3f3b58123a8c5caa50188b39d9d0ffd85b2c105a691cec9149ae3e3ed0de1ceb1a11cd6a0c6c511fface2cd20f3fef7f124dfbe86f50b93f88dd93d84a9e10fb1d6bf8508f8c18cb917ed93a1dd0d969fbde51c8af1d38922aaf7b4c108dfb1bba526c8d5e5ed0cfd8fecd106c3faba8515b8cccfa90ae1d8ebb119d6ab80d52190d48ba707c58e928b25aeb2bcd30be2ecc3b705a9d790eb149ea9a68f09c7b5c29718bc87d7bb1edc8db8f30590c7bfd722f9ebea9f09aea5f18302f590beb711e9e2d3db0792eeefe31687c185871dc1ea8fd903f6a496bd21dfc8c185089482c7e901daed959d10cfbfaac105f8cbc6c914ed9ddbed1ca7c6e6bf02dc80eda320c5a597eb06f9df9ecf0eb488a9a11da8dabec524e383c9974f18d406980302008939faedaef5cf28c1ece7f0eb05cfebd9e7a32ed7d48a81bf11fbba9e88cb42b9d783e71891a1c0999f06d8a0f994bb38bcc9ccf1892783c985eca50491c7f7e2dd2d99b0a7fcf910bd96bc848539c4feec9ea116d2fdde94d90599fd978ff535c08288e7fd248781c1e399019580b3d9d12a9ce8e3f3ed0dc0cef7faf936c8b7a8959513d6b69a8bcd029db5d386e93481dea6e3b722c8dddfded33a97c5c8f48b28dec581efa70c82ab95f6b3358a93c690cf129892b887875f91f182a332c3bac4def1218ab9fdda8d38d9a1e6efc527a0a19feae11ec3e0fca8af0d8ae0b5a3cb04aea091e1992705f40383030200890584000d0883010504010303060009878187089ccfa902deefe3032de808d80303008908d9df9511b495fb2795c7a9030189b80f862b000805d90131bde2afc927c7b5b18513dadbb3fd09e4aeb5b901bb91b798e501b19b8a9aa1019daeb09d990193b8839ed508bf8db39d01e1c5ca90d901cdd8f093d101c3e2c3958d019292e29cb901889cb59df574afdba0ed6ab9aea2a965be97e3875bc7eae4c347db90e7bb3de4e3e8f70c9582f0a3029ed5f1df01d1aee5d0d701c7b8b8d2933cbfc2e6db32c995e8971edcbbeb8f14e68eeccb01c69397cff701bc9cead1b301a8b090d4ab019eb9e3d5e701cdbf82ca8301c3c8d5cbbf01afdbfbceb701a5e5cecff37495edd79f6a9fc0d8db56b2e6dbd34cbcb9dd8f01a4c0adcdd7019aca80cf930186dda6d28b7ce6f9d3c74b9798daf341a0ebdcaf2db491dfa723bde4e0e31ec2cea1c114cca1a2fd5fc7a5f501d9e68483b101a896a38add019e9ff68c99018ab39c8f910180bcef90cd01d8c0e3819501cecab682d101badddc85c901b0e7af87857f97ce8eb175a1a18fed61b4c792e557be9a94a152c383d4ff48ccd6d6bb34dffcd9b32ae9cfdaef01dc96d8be9b01d2a0abbfd701beb3d1c2cf01b4bda4c48b01afc28e84e901a5cbe186a50191df87899d0187e8da8ad90182edc3cbb778f796ccf373fc808dd14f25bd07ee030200890fb0b5f101039ca81a89030303c7000503ed010703f7011f89bed6d2d917a2cb98a6dd07d4e49bcee52493fdfb8ae921b7c9e196fd19d0d6a2eb810a82efa69389029bfbe7e78d22cecfa6b98f1ae7dbe88d930b99f4ebb59b03b381ad899f56cd9395b31d95e6f2d1b70dc7fff5f9bf05e18cb7cdc305b2e3a89dfb21f1fd87d9ff12a4968b82870abda2ccd68b07e0eeb2e29f24a088929ea314d2a195c6ab0cebadd79aaf08f7f3f884b1019180b9d8b515e9a6dae8bd0e82b39cbcc10ba5ff82c8d503bf8bc49cd91897b1e5ace110b0bea780e50cbd84c7eae704d69189beeb19aeb7aacef311c7c3eca2f70dd48a8d8cf905ed96cee0fd01f9dcefcaff2708fd03ec03020089030307f298ad0102eaab18b8030300890000030359d9cea69101b7e6cceff501a294f1febd2eb698c3a1619fe1aa9501bfacdff3f901a9db8582c135fcabc7a56582eaec9701c38fe9b5fb01adbe8ec4c339dfb589a76cc8fdf09b01cad5fcb9ff01b584a1c8c741a5c88dab7bd5a3f8a307f6cabd8701c490c7d0cf50b1ee95b301839bb6fca70fbcddc18b01cbd6dad4d357f88199b70186fec0bea9139fe7838d01cfb9e496d55bdb8adbb9018ec4d3c2ad1ae5fa879105949f95d963a19ddfbd0192a7dd84af1ec983c99308f7a8d7db6784a7a1bf01968ae6c6b122ac8d8b9551b2ccb0872708bf812aaa030200890003e400050c010300030303050005050103030200090101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_36Block48 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨79,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block47 (.nil))
      15 1103 0x90a01050283010601000502850107f781eff4c9010e9d04d0030300890f000601ee0142f186dcdd0be7d7e5f12ef6e1b89940bea6a1ad078296ef9118c9dbd8a53bd8e5aacd04cfb6b3e131dbd2d8ab43a397c1bf1de1adb3e72fa8f29cfb3ebdd6cadf07b4a7d3f32ac3b1a69b3c8af68faf0fb0eacfc720f8afb8db4487b98b830cfe8a94971c92eec1fb2ddab3ab8f0898c99db719e08e86cb46ecaaab950fe2fbb4a932f28586d144b9c9efe50afdbabdc91cc4ffa6dd3fd488f98508cada829935d6f6a6e3479ebb8ff721dcd1829f33a495ebb317dfbeaffd29a78399910de2abdddb272ad808830302008913b79ae90103d5d21ace01d6000851010a16010606c6010601000a06c8010506b80104cc02c7008207ddd29f0132cc08e90f0008069b0106ed02c1008202d8b2f1c6dd010197e40fa412000c03d301019ec8f2d2ff01cab7c7c9a345ffd2c6eb71eea7bd8f7182b19dc3019cf18693e718b99191af44a7e687d315f5aeb2cb41e483a8ef0199c1ad95b701c5b0828bdb01c4c48bec8f149dc1f3b36bfaebdffb0197e9c0d69f01ade0eb91b101d9cfc087d55597cb859d0181869ffbc101809aa9dbf501ac88fed29927d189cfe153bfdec685258da6f0fd50fbfbe7a101a8d9a5d3e901d4c7faca8d01d3dc84aac123b5bab1e57b92e49ead01a781b994d101cc90dc8e951bea9295b973c7bc8281019fb690f8a5019eca9ad8d901cab8efcefd4680faccc571efcfc2e943bd97ede16fabece48501c78996d0cd16e2ccd7f115f6d6b8a541e5abaec90199c2d59b9101c5b1aa91b501dba8d4ccc72b828ad3eb0182dfb4c0b301aece89b6d701ade293978b01d9d0e88daf5598f38af7018187c8819b52d590ac937ec3e5a2b701d6a18f8eff25fac596a3258ecef6d750fda3ecfb01a8dacdd9c301d4c9a2cfe70eabae9bf93a9a83929d0191f7acfee501bde681f58901bcfa8bd5bd0cd3c1dce164b0ebc9a901909fc0bfcd01a696eafadf01d285bff1834dcdcaeecb79bc9fe4ef018fb3caa08101bba29f96a501d199c9d1b74f29b207fd030200891fbae4970103c7ac1abc03c70007029b010702b6011ee6a1a299ef11ecdbfeac8b1b94adcfdac30e9ae8abecdf13f0c6aadbeb06f78186ee87109ed2d89cbf03a58db4aedb0eb5d8eefce901bc93cb8f850ae3e59cbdbd2184fc91d9d903bffdf7bee519e194ecdb812388e6be89b9168fa19a9bd510efa4a1ccdd03f5defddef90d9db0cf8db123ebab9fcd05f9c9aa8ed91c9ae09faaf502a7d5d7cfad18c8ecccebc93edbeeafd716dff2e3cbf32087c4b4faab138dff918cc718e3dd8ffbd30bea97ec8def1591e9bdbca70898a499cec313a8efd49cd106afaab0aeed0fd6fc81dda502ddb6ddefc10dee8298bdcf74bcf4cfeb0c8588af9df92709f503f4030200890303169b8ceae9010185b10ea9030300890194b5f8eabb0103909318e8028d00061301000001bc9dfa990109b0b92afd030300890000030303000303030303001d00060401030302000d0101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block49 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨79,1,false⟩],157,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block48 (.nil))
      15 1757 0x303030304000603b301040003030605000708ce010984f7d0cdf1149bbebccadf0df0d18dbaf50305c702f20303008902b7c295013d9209cd2400081a010e9cac910ff4b6bf20d4f2950301b9ae10d0030300891600082d01188e84f918bff8d70895a89d0335f808d7030300894ad9a7bd0104d1ae1ce70303008923000501010702b8010d96abe3b6851689e589feb90a8ef0d5dba11382a9fca3d503fffabaa5d90cf3b3e0ee8d78bfaccaf509ebf8d393a90ea5d5a6b7c317998eccfff70b9e9a98dcdf1491d3bfa593058fa3fda7970e82dda3efcb0287e8efccb30afba29694e710c4a8acbabf19b7e1d382f30dbced9edfdb16b0a6c5a88f07adf783aa9310a1b0a9f2c704a6bbf5cfaf0d99f59c97e311d3d1efbbfd1ac78b9684b10ecc96e1e19917bfd088a9cd08bda0c6abd111b0d9ecf48505b5e5b8d0ed0ea99edf99a112e2fbb2bdbb1bd6b4d985ef0fdbc0a4e2d718cef9cbab8b1d88d69ecfa5089aa8c3e3d90cd4859787f3270ded04a001ee000605cd010ce6aaafc30101baa60fcb0303008904bdd48af2c90104aef41b801b00061301000001afc0b2eb010d8cde2ee203030089000003030300170011059301c4d7fff706abb089bb0bf8e09cc30edfb8a6871ce0f0d5db02b6d6f9df0884878ce70aeadf96ab14f7beb6a317de96bfe71ad4edaf0381acf6f31182e5a6c713e9bdb08b19b6edc3931c9dc5ccd73fffebf903a6d7f5bd08f48888c50bdae0928919dc98c1dd1cc2f0cba104ffaef8e907e68782ad11f2e6a2a514d9beabe91aa6eebef11d8dc6c8b50dfe8d92c910e4e59c8d16b295af951998edb8d917c7c1a9bd1aae99b38102ead7e0c905d1afea8d13d2e899e116b9c0a3a51c86f0b6ad01dcd6dab10be9b5faa90ed08e83ed149dbe96f5178496a0b907f4dceacd0adbb4f49110a8e58799138fbd90dd14c2e995bf17a9c19f831cf6f1b28b02ccd7d68f10ce9085e313b4e88fa7198298a2af1be8f0abf308e4dde6ab0bcbb5efef1198e682f713ffbe8cbb04f084d6cf07d6dce0930da48cf39b108ae4fcdf11be9181c114a4e98b8519f2999e8d1cd8f1a7d10dc9b7f1e510b08ffba915fdc08eb118e49897f51a97c49cd71cfe9ca69b05badad3e308a1b2dda709d4dee2890cbbb6ebcd0deee2f0af4f27bc07a6030200892088ff9296a7229a80c5d4a326bc83acd09b28cd84e08e970997c398eb830ba8c4cca8ff0fcac7b3a4f711dbc8e6e2f312e489c0c1f114f58af3ffed19978ddafbe51ba88f8eb9e125fd968fefcd288e97c3adc902a5d1e1d0c104b6d3958ebd22a4e6e5f28524b5e899b08128d7eb80abf95ea3eb90f50bb3aaecc6e10dc4aca084dd11e6af8780d513f7b0babed114fff1949dcf1790f2c7dbcb1bb2f5aed7c31dc3f6e295bf2898fde3cbab1fb6ceb0a704c1b9b5ac9f06d2bae8ea9b07dafbc2c99909ebfcf687950e8dffdd838d109f8190c18911a7c1eaa08713b8c39dde8314c183f7bd812709ba03c904fe001c059c011b96989cef1682fed2930bdccbbcdb06c9b1f1ff0c8a99def306f78094971bf1b4e19f16de9b96c30d9384c5bb07ffeafadf1cfa9fc7e717e785fd8b1da7ede9ff1894d49fa30deea189eb08db87bf8f15e1eecb8110ced580a506a8a1eaed019588a09106d5f08d8501c2d6c2a916bd8b8fb111a9f1c4d507dedaf3cd02cbc1a8f117c5f5f5f912b2dcab9d17f3c4989112e0aacdb508b9f7b7fd03a6ddeda10af99ba7a505e681dcc91ae0b6a9d115cd9cdef51b8e84cbe915faeb818d0bd4b7ebd506c19ea0f91c96efb2b11783d5e7d50cdda2d29d07ca8987c10d8af0f4b507f7d7a9d91cf28bf6e117def2ac8505c4f1d5b731d88adb15ac8cd7e31098f38d8715d9daf9fb10c6c1af9f06a08e99e7018cf4cf8b16e2c5e0c311cfac95e707a8f980af0295dfb5d307d6c7a2c702c3add7eb17bde2a4f312aac8da9710c883c91a9e969bad0ff7e385f50ae4c9bb9910a5b1a88d0b9297ddb16be4c7f91af9b2dfdd08dfb2898f03cc98beb318c6cd8bbb13b3b3c0df0199b2ea911ba78181f5098d80aba74f23c607860302008913bbfbb2ca9f27a0cde082fb21d6c2f59db308a7e5dcff8f10f8a2b4ecdb24dcf4e2a5b71f92e9f7bfef05e48cdfa1cb26a08dd8e9b90cf1b0c0cb9507a7a5d5e5cd1b8bf8839ea923dcb4db8bf50aadd7c2edd104e3ccd8888918c89f85c0e51ed582dfd0ed05a6a5c7b2c92cefcaa2a48113c0ed8a85dd1c91a9e1f3a902e2ccc9d5852aabf1a4c6bd10fd948ca89904a5e5c09987188ab7edd1e312c0ad82ec9b26a4ffb0a4f701e28cc2bbc315c6deeff49f0ffcd4858ed723e1a6b2c7b31789f7e6b8a12aeeca93f0fd25a4bfa98bb50bf5e290ed912cb1e38ab4ff138385f296db06abd7a687c92708c203b903020089030303030300058a0008040100010005040103030603000e0101000100
      (by decide) ⟨78, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block50 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨79,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block49 (.nil))
      16 1031 0x69c8cccbddb0111d8059f030300890f00080882011ea50390008203030300118efdfd11fec49113ddd0b914cd96cd18faf5b119eabbc51bc9c7ed1cb98e811cf0f18b1de0b79f1fbfc3c720af89db24dce8bf25ccaed327abbafb289b818f34b4d7a735a49dbb3783a9e337f2eff73ca0cedb3d9094ef3eefa1973fdee7ab4096cab5418690c942e59cf143d4e3854882c1e948f287fd4ad194a54bc0dab94bf8bdc34ce883d74ec78fff4fb6d6934feeb99d50ddffb15195e2bb2704c7f01e90030201ae000c04a001084d0106068e010601000906ba0106370105980380008204a58ef9013cb009fc0f00081a0127ffe2a51ae4cceb08f6eef90301b59011a312000903cb010505f30101e701d500820ab7ff8f996ec1f3f695018a95cad08d41dfacc38930d0bbe9f50194dab0d0f103edf4b6e967f7e99de57d81b59fad34cb9792a9509eedeca107e8cfdf9d01a399f1fa895ae3d3ed8576b7aac6fd2e818cb9f9608686edb717cfe8e0b333a3bfbaab0197adb4a1a701869ec3c8933de8a5bb8f59bbfc95871185de8883268faa89cb018a999ef0c701a5ecf5cabf5db6d7bdbb4ca7e6e4a703f1c8d7a31fc59fb19b0183cf9498975ee283b5f316abe5a8ef31ffbc82e7019689b0e9e30184fac090cf3cc4a283cb5897f8ddc30fe1dad0bf24eba6d2870188f59bb98301a4c8f292fb5c92d485f74b83e3ace302cdc59fdf1ea19bf9d70182ab90e0d307eff8a0916bf9ed878d0187cdc3e1853f97a5d4812e88b4faed019292a9e1e901a5edc7e165afe2aedd7ab9aeb0a5328390a3a14dd6e6fd9905a0c8f09501a0d1eb8b81589bccfdfd73efa3d7f52bb985caf15dbdfffeaf1587e1f1ab30dbb8cba30194e5adb29f0183d6bcd98b3ba09ecc8756f3f5a5ff0ebdd798fb40c2d1ccb901a4ccc6b3b513e08a99ad77e9ff80a901a9eef9b3e761b8dba6e30193bdd5daa14f34f40983030203ad000612011be882c10104c5ff1df6030300890e000601010802b20118f084a3e8a905d2ffc586ed16aefff7b3f50391fb98d2b911acf79ecb8d19daf7b7e1d10eebf2f296d91799f38bad9d0dcbb0dbfcbf15f9b0f593830b8aacafc88b13b8acc8decf0688a3d6dfa30eb6a3eff5e703c79faaaaef0bf59fc3c1b312cd8ec49ceb1afb8eddb3af108c8a97e8b718ba8ab0fefb0b8a81beffcf13b881d8969308c8fd92cb9b10f6fdabe1df07a8bafcb1810fd6bb95c7c504e7b6cffccd0d95b6e993911bb0b2ef8be50893ae90aaa918efaec2d7b105d2a9e3f5f517ceecacbd9704b1e7cddbdb158de88088e301f0e3a1a7a713eda5e9eec950a18b8d8d12cce3d3d4af270ff404b50302008901f200062a01129b9abd0104c6b31c870a0008120145b0f6b7010ebeb330cc03030089000f00050c010300030303030300080006040103030200090101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block51 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨79,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block50 (.nil))
      15 581 0x3030303048202e600820a000601fa0118aedbfbc1bf10c7e895a59b7a80c8ecd3138b8fe59daf0680cfe8dcfb1891df858dd708c3f7b8d58f5d83d2b8eb09e5cba0d19901fed7bab4f50ca8f2f0c9ad04c1ff8aad8911afc290b9d509c8ceaa9db113f2e9e0b1e90c8bf5fa95c506cbacedbdcd18dcbc89eea9098ed4bdb5e101a7e0d799bd0e95a3dda68906aeaff789e510d8cbad9e9d08f1d7c781f911fa9f959aa70a93abaefe8314bdc6e592bb0cd6d2fef69719c4968582e311dda29ee6bf028fbad2adf714a0c9eeded303b18ebaaa8115c29dd6dadd05f4b68aa2951885c5a6d2f1079689f29e9f19a7998ecefb08b7ddda9aa9270faf04c7030201ef000702c101070289010a0299010601000602b301fed1e79eff0110ef05bc030300890e000601f2011df082a48b21f2b9d79729f7a8bdaf2df9dff0bb0debe1d6f711ee998a8319f387f09b1df5bfa3a705e9d1b0ad09ec88e3b911f0f7c9d115f3aefcdd29ffc3fc992e81fbafa501ecd6fcbd05ef8eafc909f782e1f10df9ba94fd15fea8fb951a80e0aea12e8cf5addd328face0e905fa88ae8109fcbfe18d268ae587932a8d9cba9f32928ba0b701faafbac31686c4b9ff1a88fbed8b228dead3a32690a286af0e84b493b51286ebc6c11a8bdaacd91e8e91dfe50682a3eceb0a84db9ff7269380c5fd2732cd09bc030200892183fddf0104acd81fb50303008900000001dd00071601061001052601072e010604010303000004f1caa4bc82f50104f502b2030300890303030303000303041d0005040103030603000a0101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block52 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨29,1,false⟩,⟨79,1,false⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block44 (.nil))
      13 87 0x3d7aceb0103c19415b80a00064b010bc0dfbdb0a70109c40398030300890f000a40011e50010000000055c7f2b50114f18635be0303008900001400180a01060601030306000303060700100101050401030304000400
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block53 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨79,1,false⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block52 (.cons rankEightThird11component_36Block51 (.nil)))
      16 987 0x6ae918f09a8f0a1038dd08b0335f30af0030300892ea9f3ad3bfc90e33ed9b0a10301a1da12eb0303290008079b010ae280aec10dd4a3ee9d13b8eaedd516ab8eadb124e6bfebfd27d8e3abd92dbdaaab9130afcdeaed58efbee6f55be1e2a6d161c6a9a68964b8cce5e572f3fea4b175e6a1e48d7bcae8e3c57ebd8ca3a17ff69e838f0182e8c1c2eb0188cd88c2a3018bbfac81ff08d8f680cb0bcb99c0a711afe0bfdf14a283ffbb3ce1f4fbc33fd498bb9f45b8dfbad748ab82fab356e6b4b8ff59d8d7f8db5fbd9ef89362afc2b7ef47db8aacab4acdadec8750b1f4ebbf53a498ab9b61dfc9e9e764d1eda9c36ab6b4a8fb6da8d7e8d704c6e1a4df07b984e4bb0d9dcbe3f3108fefa3cf1ecba0e29b21bdc4a1f727a28ba1af2a94aee18b2bcdc0c0f92ebfe480d534a4ab808d3796cebfe945d1fffeb548c4a3be914ea8eabdc9519b8dfda579dafef9ad7ccda2b9890182b1e9b8c10185a48cf89d02bdd6f6e905affab6c50b94c1b5fd0e86e4f5d90fbff6d5c712b29a95a31896e194db1b8984d4b729c4b693832cb6d9d2df329ba0d297358dc491f336c6d5f1e139b8f9b1bd3f9dc0b0f5428fe3f0d143c8f5d0bf46bb99909b47f4aaf0894f309c09eb030200894cd2dea9010492b620d103a3000702a5010b03f8011794e7a5f0d10ec094bcc2b514b4afcee5fd0bdfdce5b7e10ef3c0a0d0d5069eedb7a2b90c9388c9c68103beb5e097e516b1cd90c0d70ddcfaa792bb13d195b9b6830afcc2d087e70e90a68ba0db05bbd3a1f2bf0bafeeb4968702db9bcae7eb14eb98e5e0e30c96c5fcb2c7128ae18ed68f09b68ea5a7f30cc9f1e0c0e703f59ef792cb09e9ba89b6930194e7a087f71487fed0b0e90bb3abe782cd11a7c6f9a69508d2f48ff7f90be6d7cb90ed039284e1e2d109869ff4869931cd8ad7fd13a4e4bb80ef0ad091d1d2d310c4ace3f69b07efd9fac7ff03c5b0c5f0f1128e9ec1c2d50de3f58cebc72710cb04e80302008901f2000601f20110ab90d0d70101b38811d403030089028e96faf2850104999a1ecb030300891f000601e30102c5ef96990197efaa85018bcf91e502adaee5d966eec9850288ce9cf901fcae84d94eae98c5019f9e82bf02c0fdd6b302b4ddbe930186ddd1ff028ffcf5b361fd899f55dcf0ff01f7bcc4f301a1db9b9302c3baef8702b79ad6e701899aead30292ba8e8764baa1f3589a89d301f9f9ddc702cae9c7c1019ce9dbad0190c9c38d02b2a997816be8faad028dc8cea10281a8b68153a8c9ed01a498b3e702c5f887db02b9d7efbb018bd883a701dcc7eda12ec8818d7fb7eb87270da7a234fe0302008901c300060e01030003030303030008000a060103030200070101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block54 : (⟨[⟨3,8,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨29,2,true⟩,⟨79,1,true⟩,⟨103,1,true⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 147 0xc0a010a2b01085c010881020300053201800402000000000700050801dd0100074b01074701010225032511124508010a0000000e0008250108000107008100000800071501e7020200051001e60402000003030700063d01030303bf0401000008000a060103030303070035b9baab0127bfbc4cdb030300890af4b4eecf810176beb40184ef030300892500190101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block55 : (⟨[⟨3,7,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨29,2,true⟩,⟨79,1,false⟩,⟨103,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block54 (.nil))
      17 123 0x3030200121c0100000303048f04010800164f0108a1a3e8af0101bffd0ef90b00206c0111b8c18d0106a28119f2030300890e00072101101b01ff0100060801fe04020004000b060107000303030322fe92ebd70101939f0d8b0303008915001b010100089af7ad830103eefedc01e69103030089000000001600
      (by decide) ⟨52, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_36Block56 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨79,1,false⟩,⟨103,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block55 (.nil))
      14 649 0x2987889ac90120e90c8a03030089028bd2afd9b574a0cacfdb019ce8a2dac90362bb14f524000703ea01050480011ecf07e1008224c8bbf0971788e9f3d33e99f29acb30daa09e872facb2cfb321ece0d2ef06edbcd9e73bbe96fda334deadff81279edc82bd0c9fb889b540f092acf13fc2a4de9d3282d2e1d91783aee8d109c3dcec8d12f9e5fcd505ba9480912ccb9ca7891f8bcaaac51ddddcdbf1109e8adfad37af9386a529efc189e1238fd88bbf15d0868efb3ce18eb5f32fa1bcb9af2df3ceeadb20b3fcee9705b4d8f58f3a85b398cb33a5ca9aa925e5f89de50ae6d4a4dd3fb7aec89938d7c5c9f72b97f3cdb324b88acf912702d992249e030201d10005028f010b02ab0105849ecdb1f904c296bae2fd03be8695c58502fbfe82f68931d5a5eb9d12dfc9e5a4a111dbb9c086a91199b1adb7ad07c0aefb8bef06fea6e8bcf305fa96c39efb05b88eb0cfff02ede5d3c59302abddc0f69701a7cd9bd89f65c58989a30cb8cfd6bfdb0bf6c7c3f0df0af2b79ed2e70ab0af8c83eb07e686aef8ff07a3fe9caa83069fedf78c8b05dde5e4bd8f0ef4e08499d10eb2d7f1cad50daec7ccacdd0cecbfb9dde10aa296dcd2f509e08eca83f908dbfea4e6810899f692978511b0f0b1f3c710eee89fa4cb0fead7fa86d30fa8cfe7b7d705cfcdb58c99058dc5a2bd9d0ea4bfc299df270e9f05ac03020089030314bfcacd0103a2b821fc01fd000812013babc28f010af5f13aeb030300890e00071a010003030303030007000c060106550103f3a9a10101e2810ddf030300890e000e45014debe3a70112e6832cec0a0006230101d482c58f010eb5b327a30303008901e18adcb789010bccfc96038ece030300890000000025000804010001000504010303040000000600
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block57 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨79,1,false⟩],103,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block56 (.cons rankEightThird11component_36Block53 (.nil)))
      21 618 0x4c808d9f8505b3f0ebcb36b0c9f0d90326a205da14000e24010199c0ea97a557d78d91eb018eb9abe0f90322a305c0030318000603f7010601000503f70124d194dbe7010db0068203030c000601da010503db01eb039f008208b0dd999316cbfac9bf07f2b0cd97168dcdfdc306f5d7b59f1590f4e5cb06b7aae9a314d2c899cf1be096f1e529fbb4a2911ba1eaa5e929bd87d6951aa5918df128c0aebe9d19e6e4c1f5288281f2a117af85c68925caa2f6b516f0d8fa8d258bf6aab915f3ffe295248f9d92c115b5d3969923d0f0c6c52adebf9edb0de9d7f2872aa092d2df0dababa68b29a3b9bae70caed28e9328e58ceeeb0bf0a5c29712fdf49aad219991cad912bfc7ceb120dae4fedd27e8b3d6f30af3ccaa9f12819b82b52728910ab701cd0005028501060b010b028701018fb8e6e7970e8199efafd30191ff8e9acb0e83e096e38701978bdd81b30e88ece5c9ef0199d284b4e70e8bb38cfda30aefccb4d88104b7ff848dbd0af292dc8bb504bac5abc0f10af79faaf29d04bfd1faa7d90af9e5d2a5d104c298a1db8d0b86c597a6d504cef7e6dc910b898bbeda8904d1be8e8fc50b8e988dc0f104d6cadcf6ad0b90deb4f4a504d99184a9e101bdaaac84bf0eaf8bb4ccfb01bff0d3b7f30eb1d1dc80af01c4fda29edb0eb6deaae79701c7c3c9d28f0eb9a4d29acb0b9dbdf9f5a904e5f0c9aae50ba084a1a8dd04e8b6f0de9901ccd098b8f70ebeb1a181b30ba2cac8dc912710f805a403020089030303030301f8000535010a060103030000000067e1df82ecbf010de903da030300893690d69d011ea3aa3e810303008903030026000908010303060003030407000e0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block58 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨79,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block57 (.nil))
      16 588 0x3036af69ecd010ef303b603030d000703fc010504bc010703f4010503f0014593f184a71484c5f7a303eaac92c89b03b99ce7bb9701c3d08ffa830192c0e4ecff30a28ed2f704b7d986b0f30282ee9fb4f101d1def4a7ed6fc09e8de53eb0f380e10381aabeaacd02d09b939dc901edfcbd83c101bced91f6bd45dcd9ab8514cdae9e8103eaf4faeef903b9e5cfe1f501c498f8a0e1019389cd93dd30eaf6f9d504b8a1eed7d10283b787dbcf01d2a7dccecb708986b4c33ef9dba7bf0381f3a6d1ab02d0e3fbc4a701eec5a5aa9f01bdb5fa9d9b03c191b68c990390828aff9502ade3b4e58d01fcd489d8890480afc5c78703cfa09aba83019ab5b3be81271ce60b8401e5000701fd01090285010ec2baf8878f0cfaf6bb82ab09ebedc0f8e308a4a983f3ff3ed2d2dc8b0eb192fcd6a70ba28a82ccdf09dac5c5c7fb08f6e3a785c907af9eea80e504a095eff79d02d8d1b2f2b90aacffe8d9c508e5bbabd4e105d6b2b1cb99048eedf4c6b50d99b8ec81bd0bd1f4aefcd908c2ebb4f39106fba6f7eead0ecfd5add5b90d8890f0d0d509f987f6c78d08b1c3b9c2a907cde19afff706869cddfb9302f793e3f1cb01afcfa6ece70983fddcd3f307bcb99fcf8f04adb0a5c5c702e5ebe8c0e3028289c9feb13ac58cf9cd0ce5c0f9ef850b9dfcbceaa10aba9a9ea7ef08f2d5e1a38b088ef3c2e0d92710d105f403020089030303030301f600053c01080601062a0100000298e9a399c1f70115ab04920e0006100122cab687010fc9de2886030300890e000604010001000908010303060003030407000a0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block59 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨79,1,false⟩,⟨83,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 149 0x1083fbe13584c09b4ee1afa1030181b909be03030089160006019c010601890124930200050801249204020400096f0107320105dd0401000500081001074f0103010007040107000200070b018203030303030007000a060106210102d8868701209c05850303008916f1b8d70112daad30de0303008903031d0006180100010005040103030403000c0101050401030306000400
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block60 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨79,1,false⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block43 (.cons rankEightThird11component_36Block42 (.nil)))
      14 189 0x13d9f6caaf0fc7c9c8a10eddc0c7eb030384ab10b7150006018201060002000517018001000601a901088904010400061901086c0103d9020005080103d8040200000303008075020100000f000a6b01670201000400081601073701064e01030100050401030307000180c6ad8b010ed103b3030300894593aae1b3010deb9225b11d00062101030003030303030000000107008107aea4f3fd0104fb89ca01fda1030300890303040003030426000c01010504010303060000000600
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block61 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨79,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block60 (.cons rankEightThird11component_36Block59 (.cons rankEightThird11component_36Block58 (.nil))))
      19 517 0x47c6aef551d7a8976bf58d950359eb08a011000603d5010601000503a80103010006040103070003e998c4b704aba0dbbb05afb189c305f1b9a0c71389a39b5591ba9f01d9a1e8a7029ba9ffab018fc3d1a301d1cbe8a702d5dc96af0397e4adb305e28da0c706a495b7cb07a8a5e5d307eaadfcd703f785cff904b98de6fd05bd9e958505ffa6ac8920f6aedd62fec5e101e78ef3e902a9978aed019db0dce501dfb8f3e902e3c9a1f103a5d1b8f505effaac8906b282c38d07b692f19507f89b88990492dfe6fd04d4e7fe8105d8f8ac89069b80c38d3cd0c5e17ed8dce50282e98aed02c4f1a1f101b98af3e901fb938aed02ffa3b8f503c1abcff9068bd4c38d06cddcda9107d1ed88990893f59f9d04a0ccf2bf04e2d589c305e6e5b7cb06a8edcecf4abdd1a3018cc5e8a70290d696af02d2deadb301c6f7ffab02898096af038d90c4b703cf98dbbb0699c1cecf06dbc9e5d307dfda93db08a1e2aadf04aeb9fe8104f0c2958505f4d2c38d06b6dada9158aadce5019ab2f3e9029ec3a1f102e0cbb8f50795fbfcd707d88493db33bbd1a375c3e8a705aaf4ac8905ecfcc38d01f9d496af4f36a20dda03020089030308df06d90082030303030300039b000a06010721018ed6cf011c8204d90303008928c6ffef0113a7d12dba0303008903031c00061401000100050401030304030008010105040103030603000a0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block62 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨73,1,false⟩],109,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 291 0x34ed95b9d919a1b0f0b724dcefbc9d036fa409f414000a018f010604010601000501890106590101ebececfccf03d99be3eaa102c2dbe1cdcb031cad05a617000501ce01afecccab0102b7f811cb0a00077e0106019a0184a79399011abd05900303008909db96d4d1011984bc38b1030300891c00072c01053201030300000303018d0186008201efb7d589fd0106b6b11cc8180006310106000200060601030303000303060700053d0106ad86c70125ee069c0303008910f8fa8d0103a0c214d2030300891b0006550154bae5d3810115e104dc03030089018d020100000303071700073b0101a999ca8d012493068a03030089029da0d7cb0101efb50fd30303008907d0d8f3efb50101edc5e501b0b30303008900000303043400140101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block63 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨29,2,false⟩,⟨73,1,true⟩,⟨103,1,true⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 270 0x90a01053501070100066a01895b2419230c180d4a1801a506060e0005018501490c36019a53381d240d0208090c0e00060601000000030303030808000601a201ef010005080101ee040200000303080001060081000001c50227040a1a5b0e120602087a770c0502000001bd020100290006160107008101b10201000003030080030303000303070001a1020100000f012e0b6e0c190e01ac415a050129000526010195018104240101b2047e0b0006230101f8450c0c0a03071801a301800d0903010e00000069750a266272400a02010a20000d1101019d020104000501010f310104f3fe95012dfd06e00303008905adf1e0f7fd0102ae8fb801c3f00303008903030422000e0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_36Block64 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨73,1,false⟩],103,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block62 (.cons rankEightThird11component_36Block63 (.nil)))
      16 280 0x3030200050601094b01080100054d0108370101f9040100004ca8df013094060d000501a2010a8f86ec95010491df16f60b001768010606010501b90107000106008101f3024d121d0c27091569184702010c0501f10217019e09330b018a1a3c1a010a0501ef02050000049dcc9101229005e80303008911b2fafffb0102f7b913a64600062b010401000f01010651010000030307d0baf6f30107e8881cf4030300891300063c0101ed85fdc3010cf9d3259c0b0006230105c4d1d7ad010996eb1fab0303008904c8b89cef9b0107b1b0b602be8603030089000000000303032800052601030100052a01269dd9b4f92793fd9ff727abd19bdd037c9e0aa4030300891800060601030306000303060700060101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block65 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨73,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block64 (.nil))
      20 294 0x3030200051f01e8a5810130b20696030300890c0008029d010400020007029501050291010303020005028501054f017d175d5324090e6e1001d317020c000f0005460103008103000601810102c7020005080102c604020005000606010501cb01070001d9412b050c112e22393b3f18300c08020102120000180005018201010600810000000001ff0247144c173c01841223131847020c0501fb0203000033deb1c707bbc1a915f0aca30323bf05f70303008902bbe182c3010386bb13d74000062301040000000005000d68010a8ba8beedd50124c405b60b0008130116ac8ac8ad0122c4cb3bd20b000b2c010532010303000004a4edf18d010abe02f3030300890b8eade50109f5a31ffa0303008920000606010303030003030607000c0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block66 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨73,1,false⟩,⟨83,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 253 0x13ae97d4d918a593d997088cb19ddd0303a4a0118c0303008919000601f9010619010801ad010797020300053301960402030005720180010700810187024e0e36482c170448200201020c0502000019000a01a8017502010000030307080007140106630106018901030100050401030307001ca6b9d3909b0109fa02e60303008916a3eefd14a49dd313f18db10305d78417f90303008900000303000001c6cac7bd010feb03c40303008902e78adfb495010efcdc26f14900061b010300030303030300000008a2f2b8eca30168cd098a150008150106979cedfb0105afa2f50287bb030300890303040003030418000c0101050401030306000400
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block67 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨29,2,true⟩,⟨73,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 865 0x30302000604010600030324feeaa9ef010191c60dae0f00061301030314d199e5cd0103b4d317920303008911000601860103030200073401b5027d1c1c04d9019a01c018011701c10a0502000004ed02b703d42402a0250b02ac0201e2133202020e2a00054e010800000001ad020108000c05f901179ac4f7a70153818f72940b0006230106d7d5e5d30101d38c108b0303008902d5c9a1a8f50101f983ad01c5dd0303008921000805880102fbd9efb10881ddc6956de381dd05f3e6d8c105a1f69fb501d7f8fd990393ffb1e1089a8388c5028d83faf7079387d1db08cf8e86a3058590e48704b3a0aafb69a388df02a5a9bda707abad948b2fd8928305b5dbe8e706f1e29daf03a7e4fb9302d5f4c28707dbf898eb47fdd4b305ce81ab9708918396c904c785f4ad06838ca8f502b98f86d901e79ecdcd06eda2a4b108a9a8d8f904dfabb6dd07a2ada28f03d8affff30594b6b4bb01cab9929f048dbafdd143bddbb50386bfc6e7270a9df9288a01c4000603b40102f3eaab8f02d3baeacb0292dbe9c301f2aca8ff50bee6ab308fa5e70488edb0bf03e8bdeffb01cbc7c9e901ab9889a56ab9889d4a89c7d903c1d990e503a1a9d0a102e0cacf9902c09b8ed50394bf92fd02f48fd2b902b3b0d1b102938190ed7193ce9950e48dd510858ccd048992d7e901ec9cb1d701cbecf193018b8df08b6adeafc703e2adf8d303c1feb88f03819fb78702e0eff6c343f9d0b123ca8fed03fca89ac503dbf8da8101bf82b3ef019ed2f3ab039b99d8f92704f9a41bef0302008901c7a69ed0f90292be8afdfd03a8ede3d88503f485d0858901eddca7ec9d02b8f49499a103cfa3ecf3a9049abbd9a0ad04c087cfb6ef0cfef5e9f301a3aecec3fb01eec6baf0ff04e6bdd8d29333b4ff859701c9e4d7df9f0294fcc48ca33589a58edb0180a191bbdf0296d0ea95e702e1e8d6c2eb5bbfaea9ff01a6d79ad78302bd86f3b18b03889edfde8f03adead5f4d103f982c2a1d51191d581dd5ca9c1aee103d4a0df8ff5049fb8cbbcf937c7de9d810182dfcaca8501a8abc0e0c701f3c3ad8dcb0389f385e7d303d58af294d703fad6e8ab9904c5eed4d89d04ebbacaeedf2705eb8a8902d6bd0302008903b2000a370103033efdf4b8ad010186ea0d8d0d0006100112a4a2a7010394c016d9030300890e00080601010700810400150101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block68 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨29,2,true⟩,⟨73,1,false⟩,⟨127,1,false⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 434 0x30302000806010c5e011588cbcd870101b6ac0ec80b000c710108039d0105fbd6b7950104ee9a199e0b000a710119019902ee02a1029201fb6d03f848010a1100073b0102cb0201000006000a06010303030307002ae8cdd50122d58c47ef030300891aeaaefea8ff0167ffa67cbd0303008924000801010602ac0106e1a696fd0102e2ecff01d7cd03030089110006029701038fa9a5bf010ecace2bda03030089000001e8de83890108b0f721910303008903c0c8c5a2a10287f7b19ec503b09294f78d01f7c180f3b1038fa5b4a0e501d6d4a09d8902feef83f5d101c69deff1f569f5a5f08703cae19dccab59bef5c4f303baaaeda19738d294eecb0399be8ccaef289be4c3b7038987dc9fdb03efc8fecbd302b6f7eac7f703df92cea0bf02a6c1ba9ce303bea5edca970285d4d9c6bb03adefbd9f8301f59ea99ba70198f5df99b903f9e1d6f5dd0188bfaeeea503e9aba6cac967d2ce97fd03c8bec5f4a1579c9dece903b88895c98d02dbdfcbc79f01a38eb7c3c302cba99b9c8b0192d88798af36afbd96c103979bb4f2e502baf2eaf0f72708a8c6fe02f5b80302008900000000029300060401030300000400
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block69 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨73,1,false⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 629 0x3030200070e010604f101050401030306001b8cf0a90bb2ffa70ef9868d031bdd07df0303008950ffa8fb4ce7cbf519cd99a70353980db52a0008029901030302a9029e00826bd2dfc7f977dfa2f0fd018ff8a9c385019c84ecec8938c6a3919d44d2e6baa15cebed8ca968f8b0b5ad1f8084f5ef2b8cc89ef343a5cef0fb4fb29299ff018bf0e2e7930197fda69097109992ba9f1ca5d5e3a325d7e9f9db31e4ada2df49fdb3f4e75689f79deb0192c8c7eaff019ed58b948316f0f7be8b22fdbae78f7982a9cfd101858eecf8d5019da7f3cadd09b79ccbe145f5ed98f55282b0c1f96a9bb7948176a7fabd852cafcefdc738bc92a6cb50d598f8d35ce1dca1d712e9b0e2991ef5f48b9d74fae2f3df2701f9ca179e03020089000001df000c5001139cb0fb1c8ca9c509aee397031adf07d4030300894f9abda11c96edaf5f98dde503509d0da22600061a0103030baaf3d323cdc6fd28baf19f0301f0d916fe03030089000000001c000801f901068587cd9cbd09bb8bf7dee104f9978cf4d908af9bb7b6fd02e1b68ca5910697bab6e7b501d5c5cbfdad058bc9f6bfd1018fcdabe9bb04c5d1d6abdf03dcebc1d703b9e19683fb0999f9aae0df01a28095b4b3088e88eab8fb168fd58ccf02d2d6a8f2870688dad3b4ab01c6e5e8caa304fcea938cc70add82a7e9ab02e58992bcff09d191e7c1c701d998d2959b098b99c7add50193a0b281a907ffa98785f107aff1d9c505e7c886b6a9099dccb0f8cd04dbd7c68ec50891dbf0d0e90495dfa5fad307cbe3d0bcf70389eee5d2ef06bff390959302c3f6c5befd05f9faf081a101fdfea5ab8b2715b506f00302008903030301f300070b010103008104001b0101000100
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block70 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨73,1,false⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block69 (.nil))
      15 267 0x303020008410102d8d1dd011dc907bb03030b000501eb0107380102a00286008206000612010901e101051a010601c7010400030306050007100103030303000601c1010504010303060007dfcef50ac194e905bafcc1089cc2b571d7d903d39dcd0996a9b501aecb9902dfae9305c0f4873adbdf039ca1d306badb87099ca0fb049688d306f7cec703a890df0689d6d30183beab03e5849f0783bdd309e583c704deeb9f07c0b19308f1948d0189b5f106ccc1d909ae87cd02839cf104e4e2e50aa7eecd02c090b103f0f3ab06d2b99f01cca0f704ade6eb05dec9e508c08fd909f0f2d327199907990302008903030301aa00050e010100008103030600000003030c00150101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block71 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨73,1,false⟩],211,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block70 (.nil))
      13 1554 0x3030ba1bbbd18d3b4f310f3e6f1032c9f08e3030300895ccabfd73b8ec2d934b5dcf3030184dd0f9a29000a08a60164a8e8eef31be2d1bcc7699cc8c6cf20d6b194a3738487f6872abdf0c3db77f7e7cde32fb1d09bb70190bac684af47f4aed2830195aea5dc8b4ce88ea9df019f95e58bc356cfcdd99701a489c4e39f5bc3adb0f337a0a1d7dd01cda0b094913c9481afb901d2948febed45fbc0def101dbfbcf9ba54aefa0b6cd02a98984a163b1feed991aebe7baed68a5dec4f51fdfc792c9728d9df4ad29c786c2817780fdcc892ebae699dd01bbd5b99891738fa1e5e501c0c998efed788381bdc101cab0d89fa50181eac0ecf901cfa4b7f7810186dea0c4d509a0f0beed019fa0fefba10e94d096c901a494ded2fd17fc8fc68101adfc9e82b51cefef9ddd01b2effdda91018eccf280fb4686dacecf0193c0d1d8d74afabaa6ab019da891888f54e1f9d5e301a29bf0dfeb59d5d9adbf01badecf96b77298b7e48b01bfd2aeee93778c97bbe701c9b9ee9dcb0180f3d6eb9f01ceadcdf5a70185e7b6c2fb61c4aae9e518fe93b7b966b88ac1c11df1f38f95709fc9f0f927d9b2becd7593a9c8d52ccd9296a908aa86bd93019eaa94f9c70d9de694ef01a39df4d1a37efae8f88d36b4d1c5e11291c5eccb4f249907f8030200891ff4d4cb01038e971aab03bb000604c7010804df010f80a7c3b6c30fa48593e0af0febc0b4b487108f9e84ddf311c1f296af8f11e5cfe6d8fb12ad8b87acd312d0e8d7d6bf12e2d7bfebb51386b59095a113cdf0b0e8f913f1ce8192e515a4a292e48115c7ffe38ded168fbb83e1c516b398d48bb11aa7b7b8d5991acb9588ff851b92d0a9d2dd1bb6adf9fcc91ce9828bcde51d8cdfdbf7d11dd49afccba91df7f8ccf5951e89e7b58a8b1eadc585b3f71ef580a687cf1f98ddf6b1bb20cbb28882d720ef8fd8acc321b6caf9809b21daa8c9aa8721ec97b1befd228ff581e8e922d7b0a2bcc122fb8df2e6ad238cfcdafba323b0daaba58f23c2c993ba852708d603f1030200891df1d7bf0102ddf518d801fd000504df018a8db7eb01fa85dad7018a96e0a701fa8f8393018aa9b19f01faa1d48b018ab2d9db01faaafcc702b2a78dfd52bff0e102b2b0b6b952c9999d02b2c387b152dbea9502b2ccafed52e592d102b2fafa995393dcfd02b384a2d5539d85b902b396f3cd53afd6b102b3a09c8953b8feed018bb590a301fbadb38f018bbeb8df01fbb6dbcb018bd189d701fbc9acc3018bdab29301fbd2d4ff02b3cee6b553e7c99902b3d88ef153f0f1d5018bed838b01fbe5a5f702b3e1b7ad270899df2ae101be001804da010829010400030306050005210106aff8910120e107d4030300890d00060c010001000504a50106049d0106010009049f0118b5898b07e7c9b515ba82c703278108b60303008914c79a912dd99ebf32dcec950375850ecc030328000603e1010fd9dfb311a2cced11cae2df0302df9119a4030300890017000703d10119e8a991a6a51ac1c5e5f1d91bf3ff8f88c11ccd9be3d3f5208bab8accf920e4c7df98ad22978188af9522f09ddcfac9239cec87a0a323f688dbebd725a8c28582bf2681ded9cdf302f1c8c8d79703cae59da2cb04fd9ec6b9b305d6bb9b84e70fb7ccbba4bf1090e98feff311c3a2b986db129cbf8dd28f15daceb4cb9316b3eb8996c717e6a4b2adaf18bfc186f8e318ec8fb19ebd19c5ac85e9f11af7e5af80d91bd18283cc8d1f8f91aac5911fe8adff90c5219ae7a8a7ad21f483fcf2e122a0d2a798bb22f9eefbe3ef24aca8a4fad72585c4f9c68b25b293a3ebe5268baff8b79926b7fea2dcf32707d303dd0302008911c6c1b90102b4c917d90303008901c78bc9c534feb2e960c3c5b9029e95eee501e392fda95185e6cd7ccaf99d02ba9da2c901f196d79b5f89c0bf018aced38f02c8a0fcbb028d9e8aff7b90f4a301a6d686f314c8f09702c5acf2c701b39fdbeb01dee4eebb4cd7d7df11d4e6a301cfa78fcf01faeca29f68df8bc31fd8c09501ddaae9c10288effc9176e2e5b53bdff3f901f9b29da502a4f7aff50192ea999949e3cdeb0287b5f79702b2fb89e701a0edf38b57e7a7dd0295b9d18901ccb385db27079ddc29860302008900000303030003030303c800050501030302000f0101000100
      (by decide) ⟨105, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_36Block72 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨73,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block71 (.nil))
      11 1643 0xecfefbdb1088e92f7e520c689e0b51a84ad9ae91ef78eb2d518b5b1ed890bb1f8e1f104f09c9ca51a8a9ca9b513c8bfe3e906c586d8d103aa938504f68baaf123efded98d16eca5cdf510aac988a91fe7b2dfb719a5d699eb0ca29d8ed305e0c0c9870ad3a1e0f30491c59ba71cc9bc83f71687dfbeab05e6afd7d324e08385ef17dcc9fad7119aedb58b168dceccf70fcbf287ab02c8b8fc9321c28caaaf1cdb89afdb1699acea8f0995f3def702d49799ab07c6f8b19701859bebcb19bd92d49b12fbb68ecf02da86a7f721d3d9d69314d0a0cafb0e8ec485af1381a59d9b0cbfc8d7cf24f7bfc09f1eb5e2fad308b79cddf901f5c098ad1aadb780fd13ebdabbb118debbd39d129cdf8dd10599a682b92492f9b0d513f1c9c9fd0dafed84b12cb3f9991fa687a7b52498e8bfa11dd78bf9d510d3d2eebd0a91f6a8f119cedfffff138d83bab30689caaf9b25839dddb704bacf81bb23b4a2afd716b0e9a4bf0fef8cdef31fabf6b68118ea99f0b50be6e0e59d05a5849fd114e1edf6df0ea091b1931ddcfb88a14f1ad706b80302008926b5d7deefe910b7cfe8ccdd1acad49dc6b504cccca7a3a902f4cd9af3cd2385d9c690b12d98ddfb8a89179ad684e6fd27a39c9ab5af11a594a492a31bb898d98bfb05ba90e2e8ef03e291d6b99323f39e81d5f72e86a2b6cfcf18889ac0acc328fea591c0bb13809d9b9daf1d93a1d09787079599d9f3fb05bd9acdc49f25cea6f8e1832fe1abaddadb19e3a3b7b7cf29ebe9cd868113ede1d6e2f51e80e68bdccd0882de95b9c106aadf8989e526bbebb4a6c930ceefe9a0a11ad0e7f2fd952ad9ae88cbc714dba692a8bb1eeeaac7a29308f0a2d0ff8718f8e8e6cdb902fae0f0aaad1383a785f8df2706b20393030200890585000f07dc010704010600030314c9ece104dfe7ef01cacda50331c90985030300891386a2a319e1d3cd08cb9bef030194dd0fd4030300892f000603c70128dcd5ca8f5b8aa4f8f301bfe5c3d6bb2099a4b9df4a83c2d8937cb19286f70f92c298ff41c091c7e3018cd19cf49b01befeeca2ff51e09cb58701848debe3eb01adf88a829f0eabeae5c3738789c38b01a5b4d8f1ef01becbc0c9a11effa1acc50183dac08a8d01b6888fb8f10df8bf8be540a68ebac901a581ad989105b58dfbb550c699a7ed0182f3e8d6d115d598e8d94882e897bd71ed86b5f101a49ad5e4d536fc85f6dd69a9d5a5c146b5b9b0c578e388dfa90bc4b8f1b13df288a09567dca6bec9019a89f5edad2ceba5ffb55f98f5ae9901aaaa80dad10adde1bdf56fb9809bbd01a1e6cfcaa101cbd0ede8d52c84cecbf90190dfeda9c101c38dbcd8a50aaab5e4973cd88592fb01a1b3a3f0c301e784d3e72bd1a2f29b5dfef2a0ff01c2da90fec7238df1e1eb6e9efd8ea301a0ccccbd8733adfccf8f65dbcbfdf3018fc5ea9ca701c1f3b9cb8b54d4e9dd93018782b98bf701a099a0e3a94d81c6cd65a8a0a4950197d5efd2f901c1c08df1ad21f3eed4d10186cf8db29901b8fcdce0fd19d5ecef32c7a59bd30197a2c3f99b01c9d093a7ff10ed8cb3f1439adbe2d55cb1c3ba874f28c808960302008946f4c0a70103be991b8f03bb0006028b010001000703d4011de6aba4e5bf16f49cf3bd9b09908090ecd3029df1dfc4af01acfcbaf7fb1c84c0dbccd70ea0a3f8fc8f07ae95c7d3eb14d9f7d7fe990de7e9a6d5f503ccc485ad1adb90e4da8919ea9bc08dd512f88d8ee5b10593f0ac94e91febb4cce9c502c190beafcd1d98d4df84a90fb4b7fcb3e108c2a9cb8bbd07d1b4a6bf895fa5f596e514c4dbe4c39d0dd2cdb39af91afeafc3c5a7148ca1929d8306a884afccbb20ffc8d0a197208ed3abd4e3199cc4faacbf0bb8a897dbf704c699e6b3d311f1fbf6de810affedc5b5dd1ee5a3b4e29517f39583b9f103d5a4c1e79f1eace8e2bbfb0a8ef8a0e9a92709dc048003020089030311ded0db0103888f19b603030089000002add3bde701a8fa91ab01efa6f8bb6acdcbff72cdede302bdd481af34a1a8b701ffa7bc83158b85e101e09199ad02a6be80bd01a1e4d48101a9e4f5e5258bc9a96bb8b0b902b6bec4850183b995e502cebfa9b1458cd0b9029092e48502989385e90193b9d9ad01d9e6c0bd558d948101bad09de735f6f1ab7ca3d8bb02c7a9ec8702cfaa8deb01cad0e1af0290fdc8bf018ca49c8301f1e7a5e96d8df9ad01b3bae0bd2ee1b4810194a4bde70fcb91ab758e9b91270998ad2c840302008900000303030003030303030003ce0006040103030200090101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block73 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨73,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block72 (.nil))
      15 1119 0x30302000714010b4e0104000303060500054601078eb5edd0cf010fb3040a000506d401072f01f6b1ed012e9a08ac030300890bffdaaf0103fc9f1bd716000d04a9010508900106088801060100054e010808860117a291abe48515ccdbe29afb0799c9a0dea90304fd02e20303008909d3d0890136e00997240006180130e9baf53bd0ac9b4fe090890301a4a00ff3030314000807b0015780cba6c92ba8c4fed5019fcc8ba8dd73f48580e9658fb8b39539b7b28ba101addaf8b5a9018282f28db50181ad92ccad55d58ca4b901c9f8d2cec1019ea0cca6cd018fbbffd8f963e3f9b1850cb3ece19d01acafb9b39930d9cce2a70581c6bab379a58ce4bb4dcd86bcc73ee8b9eef31390b3c6ff0187b3f9f1875bdbf3c9935b8694888b2fae8de09701a3d1d48a9f77f9cde2ab69958194d73dbcfaece301b1e0c196eb018688baeef701afdfa2d3d30184879cabdf2cd78fdbf77f89b48301bdee8fe09f01929689b8ab3ae5fce8c30f8df6c0cf0eb896ffc701aeb3e3d1c35783d781db2babd0d9e71cc7848c9301bcc2d0de8f6592c48ea739babde6b30189b8a48fb15de09de7bd06b09197d501a6abdde9d10197c7919bfd6bef8af48914befea4a101b4bacaf69d01b3e4ebb59501888ce58da130dcd8bdb90584d295c501c1f3d8c1e101969bd299ed3eebc5ca851393bfa2916391a5cb8f37b99fa39b01abdce5cda3018084dfa5af71a092d7db45c88cafe701b9ebd2d9ef018e93ccb1fb12bddfe18901b2b9acb3855b899fe39d2fb199bba97faeffe4a753d6f9bcb301a3d4dfe5b14f2ce608a60302008934b8b6d10103ece21bc5030303bf000503e9010703f301048d8b8295b9099ef5e1bd18caa2b492e514c6b6a7dee93399e9dafd1cf889b4c0a114f0b19bd8a910ecc58fa4ad0eeacf898aaf0ae6e2fcd6b302df8ae3eebb1fa3faaed3df0b90ddf0cff3078cf1e49bf71fcdf5a2cd9f1bca899699a303dcfbbfdafb20a1eb8ac09f189a92f1d8a71496a6e5a4ab038aa7a0bf1cc7f9f285e314c0a1d99deb10bcb5cce9ef0ebabfc6cff10ab6d3ba9bf502aefba1b3fd1ef3eaec99a10ae0ceae95b506dce2a1e1b91f9de5e092e11b99f9d3dee5199883cdc4e7159497c190eb0d8cbfa8a8f30988d39bf4f70786dd95daf90382f189a6fd0180fb838cff270ade04880302008903030fd9c79d0103b18519e8030300890000030366eee6b7c1479a8cd3c507f0d98bcd01aaa99aaca10c81d9b8b501aeba9ad9896f90e791914fbc8dad953fd1e0bb971ffd86d79b01a2e0ee93f301838c94aff701a6f1eec0db01879d94dcdf47f3e194e7289f87b0eb01b3a4efc7930193d095e39754a6e29b9f34d288b7a358b7e2c88738e388e48b01bbc6f0a0e3019bf296bce7018c87e9cae96cb38fe6ed2d89dc9ef50db582baf9319adccbdd11c682e7e10194a9eaa4b974d590c0bd64eae3cebf459689eac305ecd6a2cb01a8a597c39f0198baead1a178e690eda568fbe3fba7270a938f2cdb030200890003e000050c0103000303030303000800060401030302000d0101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block74 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨73,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block73 (.nil))
      14 1756 0x3031482faad04cfb9e301c593a10335b709fe130006180102b7a2c70c9ef9e91db1dfa30301a4b811a60303008916000803be01018a83b8d5c3018aaff1ebb7018b88e4979f018bb59dad93018d93bb9ad7018dbff4b0cb018e98e6dcb3018ec59ff2a70193b3c0a4ff0193dff9baf30194b8ebe6db0194e5a4fccf0196c3c2ea930196effc80870197c8eeabef0197f5a7c1e342819fdbed42add8f1e14386cb9dc943b384b3bd4591a2a18145bddbb6f54696cde2dd46c386f8d14bb1a7aba94bdde0c19d4cb6d2ed854ce38c82f94ec1a9f0bd4eede386b14fc6d5b2994ff38ec88d5e91b6caa15ebdefe0955f96e28bfd5fc39ba1f161a1b98fb561cdf2a5a962a6e4d19162d39de78567c1be99dd67edf7afd168c6e9dbb968f3a2f1ad6ad1c0def16afdf9f4e56bd6eca0cd6c83a5b6c1168f9dd0cb16bbd6e6bf1794c992a717c182a89b199fa095df19cbd9abd31aa4cbd7bb1ad184edaf1fbfa5a0871febdeb5fb20c4d0e1e320f189f7d722cfa7e59b22fbe0fb8f23d4d3a6f724818cbceb7aa1cdb8d57ace86cec97ba6f8fab17bd3b290a57db1cffde97dde8993dd7eb6fbbfc57ee3b4d5b928efacefc3299be685b729f4d8b19f2aa191c7930180c1d2c2fd0180ee8bd8f12afa83f2fb4f2eed09840302008910af8cfb010483b71dfb0303008903b400080a8f010502be010012a9c488f7f30fafa5d1b5df09bae8e2b1b706c0caaaefa313a1bb86caff10a79ccf88eb0ab2dfe084c307b8c1a8c2af13ddb6c5b4c510e3988df2b10aeedb9eee8907f4bce7abf514d5adc387d111db8f8bc5bd0be6d29cc19508ecb3e4ff8116c59bbeade913cafd86ebd50dd6c097e7ad0adca1e0a59917bd92bc80f514c2f484bee10eceb795bab90bd498ddf8a517f98dfaeabb14feefc3a8a70f8ab2d4a3ff0c90949ce1eb18f184f8bdc715f6e6c0fbb31082a9d1f78b0d888b9ab4f719ad80b7a78d16b2e1ffe4f910bea590e0d10dc486d99ebd19e8fbf690d316eeddbecebf07cfc9ea9a95270eff04b60302008901f400063e0105d1a3b2c50101b0a4109b0303008901bfd3abb2cf010490ec1c8b030300891f000607e9010186dea8fd010d9cf330d303030089001000050c01030002001002980102eacbfd01a1d4a301deecd9032adb07cc03030089188aeaf585f107c3c6f3d0850dabc8b483bd23daedf5ece11ee3ccf59de50e9ca8f3e7f91484aab49bb103bd86b2e5c50ed4d993da972583fed5c3bb03f5b6d2d7e31aa4dc94c18715adbb93f28b04e69792bc9f0ace98d2efd720fdbe94d8fb22deff94a1f31297db92ec8717ffdcd39fbf07b8b8d1e9d302c197d19ad718f0bd9383fb1ed8bed3b7b30e919ad281c719a8edb2f69908e1c9b1c0ad0ec9caf1f3e524f8f0b3dd892081cfb38e8d0fbaabb1d8a115a2acf28bd904db88f0d5ed0ff2dbd1cabf26a28193b3e30593b990c88b1bc2ded2b1af26dab1b3a68116938db1f09521aae092e4e7270a9e03dc0284001c059d0119a0ba82990ef2cfa99d178bd9f5cd0cddef9cd112e299dcb508b4af83b910cdb9cfe9069fcef6ed05e5d990ed18acceb69903d0f984a11697eea9cd1c9c98e9b111eeae90b51a87b8dce50fd9ce83e918fd88d6bf0ecf9dfdc316e8a8c9f30cbabdf0f712bee8b0db0890fdd7df10aa88a48f05fc9dcb9305c2a7e59318899d8abf03adc7d8c715f4bcfdf31bf8e7bdd711cafce4db19e487b18b0fb69cd88f18b6a5ff8b0e88bba68f16a1c5f2bf0bf3db99c311f885d9a707ca9b80ab0fe3a5ccdb05b5baf3df04fbc58ddf17c2bab38b02e6e5819315addaa6bf1bb284e6a311849a8da7199da4d9d70eefba80db1892f4d3b10de589fab515fe94c6e50bd0a9ede911d4d4adcd07a6e9d4d10fbff4a181059289c88504d893e285179f8987b102c3b3d5b9158aa8fae51b8ed3bac910e0e8e1cd18f9f3adfd0ecc88d58117efc3a7d70dc1d8cedb15dae39b8b0bacf8c28f11b1a381f30783b8a8f70f9cc2f5a704eed89cab0e9292ef8103e4a896850bfdb2e2b501cfc889b90af382dc8f4598839309e8d2d5e94f26bc07aa030200891fb0f7c5bc9909b7faede39d07a7f788b8951b90effae68977ebd8b6fd14e0e4cae4f112d0e0e5b9e926b9d9d7e7dd1bbd9babfb9f05c49ed4a2a303b49aeef79b179d93e1a58f26e68588fcf310ed88b1a3f70edd84cbf8ef22c5fdbea6e313d5e2f8f9ab27bedbeba79f25aed885fc970fb5dbaea39b1efeccd5faff0985cffea28306f5cc98f6fb1adec58ba4ef0fe286dfb8b123caffd1e6a521bafbecbb9d0bc1ff94e2a11b8af0bcba850591f3e4e1890381efffb68116eae8f1e3f50beeaac5f7b71fd7a3b8a5ab1dc79fd2faa307cea2fba1a726b3da99bbd910baddc1e2dd05be9f95f69f27099c03cb03020089030303030300058b0008040100010005040103030603000c0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block75 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨73,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block74 (.nil))
      14 792 0x3030c9acd830aa4edbd09f3daaf0334e90a960303008918e488f921ed88d723d5a29d03019ebd11d0030300892d0008059d012c9ffeb5ad0181c089c9f9018691f2e38135c3d0e7bd019487aeae9943b98cb2d5488af5cbdd019dab80e0a917f9b3ffd16d99bf949d71eba8ada5219d86b1e17fe0e3f8bd2f92c1fcf933e4ab9681018984b6aacd0de68ee4e3638699f9af67d88392b71789e196f375cdbeddcf24ff9ce28b29d185fb937ef1918fdf019fadf1bf974edfcfc3d353b1b8dcdb02e396e19761a6f4a7f310d8d2acaf15aabbc5b76acac6da8376e0dcd3df2692bad89b2ae4a3f1a3018084af85ef38d9dfbcbb018df9ead1870192cbd3ea8f41fdb1eecb62ba929e8311ebf0a2bf16bdd9bbc76bdde4d09324b39586df79d3a09bab7ea589b4b32dd6e7b8ef58a6ed839507d8cb87d10caab4a0d961cabfb5a51a9fefebf16fbffb80bd7491e499c523c3c29e814480a2cdb90199a0ade285019df296fb8d4da3f4ffc905f9a5b6955b99b0cae15feb99e3e90f9cf7e8a539ecfdb2cb018f8d88c7970193def1e09f4390cfe4db01a1d4adabb751868baff355d7f4c8fb0589d2cdb72fd9d897dd0184f9e3aca90189cbccc5b138fdaac9ed63cdb0949312ff8e98cf3dcf93e2f54f2faf099a03a0000501eb01c8d0a7d983019681c8e6af3188a89ac701fedde6c1b30282c0e3d0cf03d096a1f7bb02eb9d81abd338cea2b8ff019fb981ccb502ed8ebff3a10288959fa7b903d5eaddcea503d9cddaddc101a6fefbeaed4285db9f85028fdb99c5f14daed2ccd9029b8490f3c501b68af0a7dd0383e0aecec90387c3abdde554f4cceb9103f09fc9b8e901bdd0eac69502a4bbc9d9cb03f2918880b7038d97e7b4cf5ac988c1fb5eac85d19702ac81c3f88301c788a3ac9b0394dde1d38703fbc8c0e6bd01c8f9e1f3e96480c1a88102b1d5ffceed0398c0dee2a365f1ffefcf01ccdcdf83852704898e1ec40302008903030401ed00070101084b0117d2ab010ff904c003030089030316d0cbf1010494aa1ccf180008130101a1a2dad3010cef9631c9030300890f00060e0103000303030500050b0106040103030200050101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block76 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨73,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block75 (.nil))
      16 1107 0x189e0b6ffb8b30105a902be03030089100008029101040003030605000502890103ceb0bb988d010f9705ba03030d000807ec010aa9f490d10fc39be29519f5eb859d1f8f92d6e104cf9d9bc509e8c4ed89149b94909119b4bbe1d51c818fcab7219ab79bfb2bcd86bf8330e6ae90c716a6b8d5ab1bbfe0a6ef25f2afc9f72b8bd79bbb0af18aeb93108ab2bcd71abd81dfdf1fd6a9b1a30596b3f6870aafdbc7cb14e2aaead319fbd2bc971cc8a6a4f921e1cdf6bd2c949d99c531adc4eb8916edcfafed1c86f781b126b9c6a4b92bd2edf5fd2e9fc1dedf33b8e9b0a309acfd80bb0ec6a4d1ff1192f8bae116aca08ca518f8f3f587272dc509b9030200892a94a3cd0103f4fb1fab01d60011048b010506c0010605fa01060100073b010806b60106e594f10ec0bc9f04eae9b50334b50ab0030300890d81ca9328f2b1dd3cc5cb9f03019da111fc030300892b000803ba0150c48dd2ff018f95d9bae36cf0dfcbeb0bfa99f58f0681f1ff8344d3bde6e722aec3f7ef61808fdfd310c5cc95cb4f9797fdaf2cf29e8eb76bc3e9f69b65cbc2808f04d4fca9b30181f893f8fb2181cea29f01908ebcf5b12f97f79ed50cf2fdafdd4bc4c997c145cca1a1b501849ded899961f8f39aa10182adc3c5508ffbb7fd018ee1c79fe16cbccdb0e90bc687da8d05cddfe481449fabcbe521fab1dced60cbfdc4d16fdb89fbd50ee4c4a4f9018c87dbf4c12b91969de52598eea7d963eaba8fbd41c5c0a0c50180978c88a92fdcc8bea16eae94a6854c899ab78d018adae69ef10184e2bea8e523ebf8d28901c6fee3914098cacaf50fdda7dfc74eaef3c7ab2c89f9d8b36adbc5c09764e39dca8b03ecd7f3af01818fefc2f72099a9ec9b6fa6f7e0d30eb0b289f7018bd3c9d9bf2add8482e324e4dc8cd763b6a7f4bb4191ae85c37fe2f9eda74fa7d781f9018df9a2e9dd6bd4a8fae50adde3a48904e5bbadfd43b78795e121928da6e95fe3d98ecd2fa8b6a39f6dfa828b834bd5889c8b018aa6d483ef59ebb198c10198bcfd80a56881da94f74f2cf809b1030200894781ff970103eeaa1f9103ac000a02a6010802c90108e8e5c1ceef18adc097888b04b2bfcabcc313f79a9ff5df15888ed7f6eb0b8aceb1d18710d1e8e0e4bf06d4a8babedb01d5c8a7abe9119aa2fce58516e1bdabf8bd0ce3fd85d2d90df4f1bdd3e503f7b197ae8109becbc6c1b91983a69bfad50cf1a8eec4dd02f3e8c89ef908bb82f7b2b117ffddccebcd1990d284ecd90f9391dec6f514daac8ddaad0adcebe7b4c905de8bd4a1d715a2e6a9daf301a7e5dd8fab10ecc0b2c8c711fdb4eac9d307fff4c4a3ef0dc78ef3b7a703c9cecd91c3188d89b5ddd10e8fc98fb7ed13d6e3becba509d9a398a5c104dac38592cf149f9ddacbeb0fa0bdc7b8f9270fd004cc0302008901f300063e0112d4dfede90101aca010ec0303008903fbe2b8c7bb010484e11d97030300891f00062d0101b9bbe5f1010d9ef032c6030300890f00060e0103000303030500050b0106040103030200090101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block77 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨73,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block76 (.nil))
      16 557 0x3030182d9d501deb5fb01b2a4810338f50912000503fc0116ef89d8c1c910b09ad0d4cd03b2bcc0fad514f2d09edba90cb7a7dd888d05f8b8d59b9110f9ddab8ee90abaeea3a1ed079bb6dfabaf5cc7d7beb30bddecadb28b059efda5c58f14e2d7c9bfc30ea3e8c1d2c701a68ab1f8cf12e69e8fd9a317f296b89a9b11b3a7b0ad9f04b5c9a0d3a715f5dcfeb3fb0dbab4bce0df06fbc5b4f3e311fcea8ae7bb0bbdfb82fabf089ec3bf848101dfd4b797850ce0f98d8add06a28a859de115e5e4a998950fa6f5a1ab9902a99791d1a113e9aaefb1f510c9f3abbbb70a8b84a3cebb158ca8f9c2930ecdb9f1d5970bae82added904ef93a5f1dd01cfdbe1fb9f270dd204de0302008901f200050298010f029e010303060300050288017da9f1bec9010e9205d8030300890e000601f20107ffe692ed28e5afa3b109e6c4b6992acc8dc6dd0db480fcf12e99ca8db50f9adfa09d3080a8b0e128a0cdd5bb18e1989eef2a87abf8e71ac7f6c29b2dd4e8bfbf1e95b388f32fbbc6e2eb1ffc91ac9f08989fccb728fde8dcfb09fefdefe32ae4c780a70dccbab6bb2eb283c6ff0fb398d9e73098e1eaab28b9878f8518f9d1d8b92a9fe5b2b11ae0affbe52deda1f9891eadecc2bd2fd4809cb52094cae5e918b4f08ac308f5bad3f71a9bceadef0adc98f7a302fcbe9bfd23e287acc11c82acd19b272ab709ed030200893abedcc90103d2df20d70303008900000001dd000b160106010103000303060006000a060103030200090101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block78 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨29,1,false⟩,⟨73,1,false⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block68 (.cons rankEightThird11component_36Block67 (.nil)))
      14 114 0x30302d0cfef0101a2830cf00c0006180100000303000001a0d3b696e4e1010aa803a912000a4c010e4a0104c887c50102d58e14ba030300890000030000811400050101113a015f96d3c90143e6a060b0030300890e000e0a010606010303060003030607000c0101050401030304000400
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block79 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨73,1,false⟩],109,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block78 (.cons rankEightThird11component_36Block77 (.nil)))
      18 1354 0x189f590fecb13df8394fd3af984aad703258c05dc030317000603f0010601000503f00110fba4f3c503b592c588c965f9c492b1048a90e4a7b5028ff682d08968a9c294fd02e4f4a1eef501bda7e1b3e969c1c196a3048dd8e1aba701bebfe0b58f16f39ffa8302e8bc9ef2e701c0efdeb7db03bdbabe91d30295edfdd6c7029acdf9dbdf7381b9a0d302efcc98facb01c7ffd8bfbf0499c8d7b8a302f1fc96fd9722e39686ff03c6fab69c8302f39495febd01cbc7d5c3b103c892b59da902a0c5f4e29d26ab938af103cac2b39ff57ba9b2a9dd049fc0d2bee103cbdab2a19b02a48df1e68f04a0d8d1c08702f98c9184fb02a5a5f0e7b57dd9b0aca929f3908ee3271bee0aed01e4000701fe010902860110d2c4cabe9107e8afccf1950883f3e6c5cd1189ccfde78108d6c0b3c2f511dc99cae4a907efcfcab1098dc8e6ebe504d8bea885a70dde97bfa6db0df9dbd8fb93058fc6dbae970ecca8a5f8bb05e293a8abbf05fdd7c1fff70f83b0d9a1ab10c48e8cf0b307d9f98fa3b707f5bda8f7ef10fb96c099a308c889f5f59711cde38d96cb11e9a7a6eb8308ff92a99e8704ca87eab7c90dcfe181d8fd0deba59badb50581909de0b90ebdf1e8aadd05d3dceadde105efa184b2990ef4fa9bd3cd0abfefdced8f01d5dadfa09301f19ef8f4cb0af6f89095ff06c1edd1afc10fc7c6e8d0f50b92bca9eab7270eb005bf01ee000606a5010606c9010601001106cb0119c9c0b4c9010efa03ed0303008925f38fd9010af5f9259f0303008903031e000503f201090801030306000303040000000694ca9906a1ddb70cca84bd0329a40ba8030300892bfefecb2a87d8a535c39db7037bee13cc30000a05cd0178ace3fd9708b4f3d0db35a3d8e7e34bdb8bb3a735c0e5b4fb4bf89880bf78e6fd97c708ef8ceb8b36988b9cc34ccfbde88779bea2ff8f09c6b2d2d379dbafcca709e3bf9feb36d2a4b6f34d89d782b758a5b0a8996edce2f3dd159ca592e52bd3d7dea915b9b1dffd2bf0e4abc158dfc9c2c96f96fc8e8d1690d7c7c52cc88a938959b6efaa916feea1f5d559d3fbf7a9708baec2ed16caf0e1f52d82a3adb91896c8fe9d2ecdfbc9e15bbce0e0e971f493acad5bd9edae8172919ff9c518d0e298cd2f8894e4915cb19395c972e8c5e18d19a88880952fdfbacbd919c594cdad2ffcc798f15cebacaff973a2defbbd7ebeb8a19f0ec6c7f4e33bb5ad8beb51ecdfd7af3bd2b9d9835289eca4c77ef8d1bbcf0f80e18f933ca9dfc0cb52e1928c8f7fcff7a3970fd886f6db7fed83f0af0ff593c3f33ce3f8dafb539baba6bf5eb784cca174eeb797e51badf9b6ed31e5ac82b11bcb8684853282b8cfc95ef19de6d175a8d0b2950180c4a9d7f710ccb9abbb3dbb9ec2c353f2d18e875f8eaab3e975c5dcffad0180e1b6a58f4f26b60a9e03020089139dadef0103a6da21f903a000070291010b02ad010cdd88edde8710ffdcf9d5830486c680f2fb08a99a8ce9f70897ffb7ece30cbad3c3e3df14fffbdbd1d703e490d6f8d310d4daa59c9114f7aeb1938d07fe97b8b1850ca0ebc4a8810c8fd0efaaed10b2a4fba1e903b98e82bfe107dbe28eb6dd0385be83c8a507a8928fbfa10fedbaa7ad9914908eb3a49513fef3dea78102e388d9cdfd0ba8b0f1bbf50fcb84fdb2f106fd8fbb86af0b9fe3c6fdab13e58bdeeba302c9a0da929f02b88685958b06dada918c870fa082a8f9ff13c2d6b4f0fb0af4e0f2c4b90f97b4febbb5029e9e85d9ad06c0f291d0a913b1bbdff3e70295d0db9ae30f869aa9bea1270eb405810302008903030e98df830103d4831fe901ff000812011bc3cda1010be9ab378f030300890e00060e01030003030303030008000a0601030302000d0101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_36Block80 : (⟨[⟨3,9,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨29,2,true⟩,⟨73,1,true⟩,⟨103,1,true⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 223 0x30300000400054801930204082f2205020c0b1609190602010e050391026101030108031905312910051a090e05038d02052900052401060802071303151308010f212a030310001100061601000100067001066e01ef0100062401000002e10209050a30021614352d2d041601020e050200001800051c01c90201000005000f060107520102910201dd04e102c91601f06c4c0198200f01010c05028f02030000028b0201000003030700030308290005280102850201000001f302090404080c182a02080709071e1703091005020000030303030723002a0101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block81 : (⟨[⟨3,8,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨29,2,true⟩,⟨73,1,true⟩,⟨103,1,true⟩],113,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block80 (.nil))
      19 189 0x86f012801ac07cf01d601a42d0301902e030f00060185010501010301000e0101051101ed0401030006170107cd020300052d01cc0402000511010a580106d3020300050c01d2040200040007390106bb040100050005040110060103030303070002c402f1049a04a60902972d0302b202a70a1800061001030800030305000a3f0103bf0201db02049a2b02f00b01e01001bc01b40c050c0503bb02031b00081a010da1c2b5b0d70101809cfa018a9c030300891200110101000100
      (by decide) ⟨56, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block82 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨29,1,false⟩,⟨73,1,false⟩,⟨103,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block81 (.nil))
      21 197 0x30302c4e2d70101f4cb0ea60303008910000e01fa0106530109a102001853011294a7c29f0101e0ea10960b001653010c9ae5dd010697ac1c82030300890e000a01990108ad04010005000f060103030700030314c2ad8ef101019fac0dcf0303008915000e010108540106cfd896850103fb9dcd01efb4030300891100083d0103dc8190970114ec9630c40b0008240101c19db1d9010fa8b728ed030300891dc2aa9e8f010ca9c4ca039ed5030300892000060101080401000100050401030304000400
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block83 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨73,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block79 (.cons rankEightThird11component_36Block82 (.nil)))
      18 849 0x30302c6a69a8b01109003c8030300891000053001056c01072801075c010db20bbc04000512010a048501f906920082030307000605f8010601001105fa01019be8818383b101178b04a70c0006100142a8a7930132c8ea48950a000603d9010001000908010605ea010400000002b9cc8bed013ed915e1030300896be3f4cb851dc7c6fe915bbbd4c7a90d9fa6fab53aeb94bff159e59ba4bd2ac2f4bc9549bcfba0e1469088db89658a8fbfd535e7e8d7ad54e1efbbf91597a8cff53491afb4c104ef88cc9923e98fb0e533a692e38b52a099c7d722fdf2dfaf41f7f9c3fb02adb2d7f721a7b9bcc35f9bc785db10ff99b8e70dd2a6f38f2cccadd7db6ac0bba0f31ca48dd3ff49effb99bb68ea81fe8739c7db95df58c1e1faab2fc183c4d74ebb8aa9a31f98e3c0fb3e92eaa5c76bded7eb831dc2aa9e8f5bb6b7e7a70d9a8a9ab309ed97d4db28e79eb9a766dbac82bf18befeb5cb468aebfb876584f2dfd335e2cbf7ab54dcd2dbf76499d68e9d15fda8c1a953f1b68ac105d588bdcd33a0f68389529afce7d522f8d5ffad41f2dce3f93ec5ea9ea15dbff182ed2e9dca9ac54d97d0ff910dcd8a938d2cc790f7d96abb9ec0f11c9ef0f3fd2bdbf4a6a34ad5fb8aef1bb3d4a2c73aaddb879367f9c8cccf19dd9affdb57d1a8c8f309b4fafbff18f1feaea537ec8592f108c9deaac927c3e58f953780e8c1bb55faefa68765b7f2d8ad4f01bc8d25d90302008903a7000c02910108a305c7008216ace1eb0102cddb23ab100006029b0151c88699c7019a939fc8c3699cb7a1eb01b1e7d0d0e70198c599b2b31f8397dcdf01b099cabad736d7c8e5835afd95bcc101a3c8aeebbd72d1c6c4e501bb9cdff3e101a1faa8d5ad28b8a6ffd901b9ced9ddd1408cd887fd6de7b482b501b6b2cdb1b10185bbe58ad90bf9e3b58501b4e4c79ba13ba2c5c5cd0aabdd9ef552f6f6cdf1779cc3a5af01bfe7dcd4ab018ef0f4add315aef2d7ff01be99d6be9b44d7d4e8c713e0ecc1ef5cac85f0eb0180d1d2c8a9078fd0f2d50198a683d0cd1ee481faf94389ced2b7018bd4e881b301affab4d8f12707e9933d9a030200890001e000070e01030003030303030008000a06010303020006270152b4b5a9cb07e5d5879d339de18cd70329b405f80303008903030303060003030621000e0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block84 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨73,1,false⟩,⟨83,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 367 0x3ec499871cc3b3912886b3a703018c8a09ef0303008903030619000639010702d301178f0200050801178e04020005000810010702b0010301000704010700030303030307000506010a028c010188d9810122ef059f03030089219cc1bb0105e0981da30303008902e485defce702b2faa2ccd301d0e3a9ecab019fd7edbc9702b5f4eafaa30284e9aeca8f01a2d2b5e9e771c6f9b9d3029eecb0f98101ede0f4c8ed018bc9fbe8c55abebfb8b101f0dbbcf6bd01bfd080c6a95db987e6812cadcbb5ed0194b9d4f1b563ae98c1a101979fe0f902dbe28edfd566a8e0eef1359da4bedd02dedcd78da502add19add914fa0a6edcf1e94eabdbb02c7d49d8c830296c8e0dbef218fb2eb8b02fbdaa1e9e70299c3a989bf01e8b7ecd9ab0a86f8e9e902e4d1e7e8c50282baef889d01d1afb2d88902fed4ea97b702cdc9ade7a36f98b9f7e12711a0c832da03020089028200060601061a0100010005040103030403000e0101050401030306000400
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block85 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨73,1,false⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block84 (.cons rankEightThird11component_36Block83 (.nil)))
      17 118 0x5487fe931cdae2815aa0f5e303619c08ca1100064d01060100074f0103010007040107000200070b018203030303030007000a06010621010290b499011ea904f2030300892ab6fc990111cdc72fa40303008903031d0006140100010005040103030403000801010504010303060300060101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block86 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,4,false⟩,⟨29,2,false⟩,⟨73,1,true⟩,⟨79,1,true⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 221 0x3a702030005019d01a604020004000552013d603828790a20353601cf020204050101100000000f224e01cd2001ea104d034e02010c00000003030400032c00057b01010600810400053901eb020200053a01ea0402000005000653010300030307000107008102ab0203347812270140162f2110010c050200000303082100065501a30100062f010283020d67105a5c790344403a06010c0502810203000017000901010300800303040001cf0201000003030f000a0101142d01028e99a7e102ecfbccef02fff5d4a5031cfbe143b7030300891900130101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block87 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨29,2,false⟩,⟨73,1,true⟩,⟨79,1,true⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block86 (.nil))
      17 235 0x62701030100051f010000030315a504010800061a0114fd020005080114fc040200050008340109018f0111fd0408ff020100030308fe0403000f000d0a010604010701000517010601a50106bd0200062301bc04020000050006040100800303040500050401030303000000068b0800050801068a040300054601008001b83a0422160805125f2d4b02400c0302100000000b01ad1206084c01aa1e0e0202010c260006010105040103030803000b3c0103c9020000030303c804020000000004dcbf9d013bf907db0303008907c2cdcdf5c5010389f3dd01dfd5030300890303043100100101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_36Block88 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,2,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block87 (.nil))
      14 235 0x30302000501b601848304428d0500057b014281040304000801da01030002000501eb01a70100167501078d0200054001078c0402000006c8b5f7013ee507f203030089358cfd9d0105b2d71a961d000968011366015ae5020005018c015ae4042db5050005018c012db2040404000601920103031ca104010007000b0601070003030303030700052f0106f7020006370101c0ded1ab0104fe9c1995030300890303041200110101061001063b013589040100000600060401008003030405000504010303030000001fff02000003031ffe04108502010003030fff04041b0007010100030300000500
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block89 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨29,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 116 0x30368c9ad8d017cfa09f6030300892dd5b3d4b50147a1d054eb030300891e000501a201070b017901000c28012026011455017b020100000500080f0177020100000500102f010819010080020007170105210173040100000303008003030303070003030712000c0101050401030304000400
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block90 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block89 (.cons rankEightThird11component_36Block88 (.nil)))
      13 212 0xcb70200060f01008002000b49010653010001000901c3010cb302000003030cb20402000c00050b010001000616010105008103030807000501a101018f0200060f0104010005210100007b0201000600081e01050801070100056e0106080104000303030500060401030700039f8683010bb503800303008908aa8bc7eb010ae5ac2181030300891f00063c0107c2a6c7fb0111f1d02ac00b000623010589b0fbfd0110c3dd28ed03030089029884808d93010a99e6fe02eb9403030089000000000303030003030303032e000e0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block91 : (⟨[⟨3,9,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨29,2,true⟩,⟨73,1,true⟩,⟨79,1,true⟩],193,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 204 0x3030200050e01c3040103000a0190010aaf040104000601860109b1040104000801a70101d601c3069802d001934d01804804019430010c0000001700071101db0100061101da0402030006440108cd020005080108cc0200061501067c0106c7020005080106c60402000003030800094f01090401030308000106008108000c4f01030304ff040100070007250104c3020a241820041c20010424042210100603100504c102030000030307000303030307001eacbbf7010b83ba34ce0303008903033500230101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block92 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨29,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block91 (.nil))
      22 218 0x30302d5f7ff0101f5bd10a90303008910000d01f701055b0123ead69eb70101fcbc12bc0b00081301079b8ae9a50105f5b51fff030300890f00092b0186a9b5c10101e9a61109000913010ab9baffe30105bbf21ee00b000b5301100601030303030705000b0101054501efefa083af01018ffec0019dea0d00081601058986bde68d0103bfbe840291af0e000e3e0103c790b5ef0112ebd337b50b0008250102d18aa9e9011289d435a20303008902acb5efeaa7010b93faf903d9be0303008900000000250008060100000303000500050401030304000400
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block93 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block90 (.cons rankEightThird11component_36Block92 (.nil)))
      16 160 0x801c301080e010301000801b3010506010614010701010b1e010303008004000b7f01080183010b3901000001a3020106000655012c0e1f2a0a023c010801a208010c000000053514111d25020348134f06220401021022000810010500810303080000080007360101a10242040d12110c013b1827090c0802010210050200170005040103030400000001890201000b000504010303070300060101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block94 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨73,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block93 (.cons rankEightThird11component_36Block85 (.cons rankEightThird11component_36Block66 (.cons rankEightThird11component_36Block65 (.nil)))))
      17 170 0x14f0e7f3c91c8c849c8715fcb6da8d0302a3d50eee15000656010601000756010676010301000704010700030309de98d505dcf3fb2087e2a90304f8a716ab03030089000003030000018c87a0d5010de303a62a00051001f9e5fda2ad010d82ff24a20b00062a010300030303030300000001ded48b015afc08bc0303008905cfdbeca30104d5ddbe01f5da03030089030304000303042f0008010105040103030603000e0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block95 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨71,2,true⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 246 0x303039101a4008209dbb8970105c09617e612000b3b01aea880cd9d0112b003ec0a000d019701074a011280ebbb13e193b5148e81e7030598d717c912000b5c01e989ccfb010ebd03bd090005100185b1e7dce3010dd8ad26a3030300890f00064f010301000679010d0a010303060004000601810101b90196008204b2cb830103feb916c010000a460102fdc8fbddf5010bf403b70b00065201030303030009500115c1afa904fbb2a701d3e68d03288306b30303008968c4c9ad0103b8a8159d0303008900000303000000002181eeff8b2886beb9e51ef5b8e2d70307e1f920ce03030089030306000303064b001a0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_36Block96 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨71,2,true⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 1461 0x3030200050bad01beebe6db0485d49ae703ebe08dbf018b83cc8b039e83e5c73da7a49323b396eb02ea9bcaf701b9edaa9d0480d5dea903e6e1d1810186858fcd039985a98938a8e7d51eb4daad02e59d8eb901aff0b1a103f6d8e5ad03dce4d8857c8896d1038f88b08d2eabeed914b7e1b102dba095bd01aaf1f4e303f1daa8ef03d7e69bc77789da93038a89f3cf29adb29b0fb9a4f302d6a1d8ff01a5f3b8a503ecdbecb103d2e7df89728b9dd504e9a1f2bb0288c5b187589790ad2733e809f001bb000601dd010801db010609d7010801d70171e0aa950ad7aeb1049785f59103affcf9ad058790cce104a087d0fd02d1f5d9b501eaecddd104a4c8bef303bdbfc38f01efadcbc70188a4cfe302dfb8a39701f8afa7b32a9dafeb059dd4f2af05afd8aa8704c8cfaea302fabdb6db0293b4baf703eac88eab0383bf92c701b5ad9aff4ea49f9b03888080bd02a0f784d952e58d9105c69ccfd501c2efe4e15be6e8fd04e895afdd04818cb3f960a7d6f305d3df99b70485cda1ef039ec4a68b05d8a087ad04f1978bc901d0b2aec3272c9309c301c1000603a201060100050882010a07fe017ec7f7f70acdf08bbb0be689a38303aefaa7870faed4e9db06f7c5eddf088fdf85a711df8798eb088280aea311d1a8c1e7638ac9ef0ab2b2ddb304abd690c70dfafea48b0f9397bbd306dc88bfd70bc3dcc9b9038ccdcdbd04a4e6e5850df48ef8c907edb2abdd11bcdabfa14ebcc7a90a9de4daed40ddf0a50a908683e90ba89f9bb102f1909fb50ef0eae28906b9dbe68d07d1f4fdd511a19d91990ec7cedcfd0690bfe18107a8d8f8c910f8818c8d0af1a4bfa102ba95c3a503d2aedaed0da1d6eeb103c4d083e90d93f897ad0eac91aef505f582b2f911f4dcf5cd09bdcdf9d10ad5e79199029ed8959d0786ac9eff10d5d4b2c311ededca8b09b6dece8f03b08281a30cffaa94e70e97c3acaf05e0b4b0b30e89e4d5ab05d2d5d9af06eaeef0f710ba9784bb0ab3bab7cf01fcabbbd30394c4d39b0ce3ece6df11cbc0f0c10994b1f4c50aaccb8c8d01f5bc90910df596d2e505be87d6e906d6a0eeb110a5c981f50386e5fc970cd68e8fdb0deea7a7a305b798aba70a9eecb58901e7ddb98d06cfb1c2ef4f27e009a3030200890303030393000504ef010a85e490850bf1dbbcc90fc9ca95d111b5c1c2950897e3c8c10a83daf5850ddbc9ce8d0fc7c0fad104bbe2b9b906a7d9e5fd09ffc8bf850bebbfebc902cde1f1f504b9d99eb90891c7f7c109fdbfa48501d6e1ce9303c2d8fad7079ac7d3df0986bf80a312a293def701d4d8b39305acc78c9b0798beb8df0ec692cfef10b289fcb301d0c5fd9303bcbda9d70cd89288ab0ec489b4ef129bf88df701cebce29303b28fa2d7059e86cf9b08f5f5a8a30ae1ecd4e701c48edb9303b08687d70787f4e0df08f3ec8da310a1c0a4b3128db7d0f703abf3d1d70597eafe9b0eb3bfdcef109fb789b301bdf38a9303a9eab6d70dbcbfb98d0fa8b6e5d146f2e6b102b2ea92f50bcebef1c90dbab69e8d1192a4f79544e9cbb107f2bde2c109deb58f850db6a3e88d0fa29b94d10684bd9afd07f0b4c7c10bc8a3a0c90db49acd8d058dbcf79b06f9b4a3df0ad1a2fce70cbd9aa9ab039fbcafd7058bb3dc9b08e3a2b5a30acf99e1e702a8bc8bf50494b3b8b907eca291c109d899be8501b1bbe893039db394d70db088978d4f26ab0996038e000801c80102fcefb48505ca84c69104c5f4a0a174cee8a501b9c3aed10486d8c0dd0382c89aed05cfddacf903e78ad0fb15e598ff05b08fbd9701deea859b02a3decbc704f0f3ddd303ece3b7e31bbdffe705bbc18ae701ea9bd2eb668bacfb03b3a0bf8703f89585b326efcdb705c199f1cf01eff4b9d307a1ddd502d4b6efe101d0a6c9f1049dbbdbfd04e2b0a2a901918aeaad0cfac4bd02da8fd6c971bcfacb03bed28cd702bac1e6e70587d6f8f3039f849cf505ec99af810483c6d3832725c3098d0302008900000001c700050401030306000103008108002b0101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block97 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨71,2,true⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block96 (.nil))
      16 1507 0x21ed9e939fbf0f8beaff9f9b1ad3cab9c89307f297a5c7ef0ca0a38699bb2ac9b5d4c2d70586cfacc28f23afe1faebab19ff88b0eb99079dd59ceaf512e5b4d793ed0481c393c904b28da3e59522db9ff28eb12ea2ffacb7a91bc1cc98b7850aa2dcec82cd28cbefbaabe903898992aba121b29be0d4bd25e0a7c1a68912fef4ada5e51ec6d3e7cedd0be5a0d3ceb902b4c789cea720ddd9d7f7c32ca5b992a0bb19c485fea0971df291def1e30b90decaf1bf16d8be859ab703f78af19a932bd0f789c3c118efc3f5c39d24b7a3afec9511d5f09bebf108a596d1ebdf26cea9a094fb1d9dcfd694e927079103a801ee000803c30109b5cbe91196fbbd0de4839502cfdb9903cb9a9d0bacc9f107f9d1c90fdb819d0a90ed9f11f29cf30ebfa4cb03aafccf04a6bbd30c87eba708d4f2ff10b6a2d30bc7b08b33888f0ff5e7b704e1bfbb05dcfebf0dbeae930a8bb5eb11ece5bf0ca2d1c1018ea9c510d188ed05bce0f106b89ff50e99cfc90ae6d7a112c886f50cfdf2f701e9cafb11acaaa3069882a74deea908af9dfd02e589ff2712e805b0019f001404920106f2e7bd01ceb6c5a702c2b4f3f50364ee0cc2130008069d010be5a99bb8c915b4a8b79a8d28d2a6eedd9532a1a68abed92fdfb5a5b0ad06e1c7d19bf119ffc688def923cec5a4c0bd0f8fcebab69f18decdd697e32bfccc8ddaeb02fedeb9c6af3cedd4b8830a8becf099c71da9eba7dccf26f8eac3be9315e498f8b1cb1fb39894938f04a9dbe09709d3a8f7c1db0791b892b3af10e0b7ae94f323feb5e5d7fb2dcdb581b9bf198ebe97afa122ddbdb390e503aecefadded0cfdce96bfb10abbddb1b185148adccd92c927a8db84d5d130f7daa0b7951cb8e3b6acf72687e2d28ebb06d8f499dbc310a7f3b5bd872eb5e9bba8e905b7fbe794ad23c5f1ed808f2706bb03a101ed000601f60100000ce492ade8ef08e392c490cb6192f0e0830ff69be4d69f0f87a5b1ebab0b86a5c893870384a5f4e2bf1299aee8d8db06cdeac585a902cceadbad850de0f3e5cafd09dff3fbf2d908f0fdc987e504effddfafc1108486e9cdb90c8386fff5950db7a3d18cdd09b6a3e7b4b901b4a49483f110c9ad87fa8d0fdab6d58f990bd9b6ebb6f503d7b79886ad12ecc08bfcc907a0fbe8a997039ffbfed0f30eb48588eeeb0ab3859f96c709c48eecabd305c38f82d3af10d7988cf1a70cd698a39983018ad3ffc5d1109fdcf3bbed089ddda08ba5049cddb6b3810be7a1f0ae8f07e6a286d5eb0fb0e6c0d0f927118405a601f0000e0297010602930101b3b6cf01b7f3d101eddcfb033fb60ac1030300890abfa3ca86d30bcbe4f19abf0de4e7bfc2970ef1a8e6d68306c7adceff019388d4e2eb03ac8ba38ac304b8ccca9eaf04feed9de8a5068baec4fc9108a4b193a3e909b0f2bab7d50eefb8fe9af10ffbfaa5aedd1294fcf3d6b513a1be9aeaa10ea7a8c295e90fb3e9e9a9d511ccecb7d1ad12d9addee59903eecca5de9504fb8dccf2810794909b99d908a0d1c2adc508e6f295f7bb09f3b3bd8ba70c8cb68bb2ff0d98f7b2c6eb12d7bdf6aa8713e3ff9dbdf301d3d9eefbab02e09b968f9703a6bbe9d98d04b2fd90ecf906cbffdf94d107d8c186a8bd089ee1d9f2b309aba381869f09f1c3d4d095270f9905920283001202b20127908d8b0145800b8703030089030306001100060293010303030306050006028d0105028701058a02d90082030300000ba4a7969db512c3e9e09ed90afcd888cdb1129c9ad2ced50aadb9edada911ccfcb7aecd0a85eadfdda511a5ada9dec909f28398f5a31191c5e2f6c709cab48ba59f10e9f6d5a6c308fb95f08597109ad8ba86bb08d3c6e2b5930ff389acb6b7078dbb9ea4ff0eacfde8a6a306e5ec90d4fb0e85aedad69f0696cdf5b4f30db690bfb69705eefee7e4ef0d8ec1b1e69305db97a0fced0cfad9eafe9105b3c893ace90cd38addae8d04e4a9f88ce10c83ecc28e8504bcdaeabcdd0bdc9db4be8104a8f3a3d4db0bc8b5edd5ff0481a49684d70ba0e6e085fb03edbccf9cd50b8cff999df903d9d588b4d3270db304f80302008903030302800005050103030200190101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block98 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨71,2,true⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block97 (.nil))
      19 963 0x30306ac03de008208000601ac0104cdc9df01909bbb08fef2b305c1c48f02f8909b0ea495b707a9b8ef03ec8acb028db3b90db9b8d506bedc8d0381ade937f9f50be3ff9104e9a2c901abf4a50bf6baad08b98c8901beafc10ceab4dd0aa180e906e3d2c50ed2a9bd0b94fb9909b6a48705f8f5e30de7ccdb0aaa9eb707e0eac304a3bc9f0c92939708d4e4f306f68de103b8dfbd0ba7b6b507ea8891068bb0ff02ce82db6fabc92718e6068a019f001003ad010803a70110a3bbf2f5cb21c4d8fab5971c8ab7f8d5ef05aef9efb6fb0bdbd4f3b7f71cfcf1faf7c317c2d0f9989b6792eff9a71db68efc88ad06dad0f2e9b901a0aff18a9112c1ccf8c9dd18eea7fccad90292e9f3abe524d5a482aafd0df9e5f98c890fded9fdcfb120fff7858efd1bc5d683afd504ea97fa90e10b96f2fe91dd1cb89085d1a916fdef83f28122b0fad38d1cf1ad86e2930695eefdc39f5bcdfbe3f711fceb83a3c318a9c687a4bf01ce87fe85cb2490c28d84e30db58483e5ef0287a4ff96b513a8c286d6810deea184f6d91f8fbe8cb6a513e1df87e6eb2582fc8fa6b719d59d8ad6fd2707ce03d601ec000a03ae010f80e1ed01f3ab9106c18ab908e7fa8d04f68281079cf1d50bead0fd0e91c0d10fa4f8bb0297c1df06e5a187098c90db059a98cf07c188a30c8ee7cb0eb5d79f38ffa702dfeefb07adcea309d4bdf705e2c5eb0889b5bf0cd794e70efe84bb5d95f5038485c907d1e4f109f8d4c50686dcb908adcc8d0cfbabb50fa29b890181acc303a89c9707f5fbbf0a9ceb930bb0a2fd0dd792d10eeacabb2719b905fb030201a1001402980105aeafd7d3b507b38f85c8a90bbccde1b2910dc1ad8fa78517d989f4efc919dde9a2e4bd1de7a7fecea51fec87acc3990c8ef5f4a8930e93d5a29d87129d93fe86ef14a1f3abfbe31eb9d091c4a720beafbfb99b24c7ee9ba38326cccdc997f719d082add1cf1bd4e1dbc6c31fdea0b7b0ab21e2ffe5a59f02bbdaacc2e304c0b9dab7d708c9f8b6a1bf0aced7e496b320b0c8caa6ad22b5a7f89ba126bee6d4858928c3c681f9fd099ca0c997c10ba0fff78cb50faabed2f69d11af9e80eb9127918ee6fb8b2995ee94efff03e0aad2aee705e58a80a3db1bc6fae6b3d51dcbda94a8c909eec8dc8dc32707bb03cd0302008901f3000616010d96a0a50119ae05ed030300890d00065f010001000b63013ec1b9b177d4fec301838c8cad0301a1b90ee21300081b0177c2afe101a389e1f736adf5fd030191b30ea11300071701071d010899a0bf017cbe0dd003030089030306100005060103000303030306000800060401030302001d0101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block99 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨71,2,true⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block98 (.nil))
      15 492 0x70e0d0c70488de8acb01f9b7c2d30591b4fcd7048ae5a6eb07a2e2e0ef0593bc98f708abb9d2fb01ffcd97b30597cad1b70388a489bf06a0a1c3c30599d1edd708b1cfa7db06a2a8dfe37b84dde702c783bae905df80f4ed03cfdaacf506e7d7e6f905e188918d39e48f9106e9df839901c2bb819d03d5f081d506ededbbd904dec6f3e107f6c4ade506eff4d7f901c8d0d5fd07f8cbca8502d1a7c88905f3c98fad4ca58db106fca081b901d4fbffbd4eaca9d103e6a9e3d501d7839bdd04ef80d5e10782b5d69901db91d49d088b8cc8a502e3e8c6a901dd98f0bd04f596aac102e5efe2c905fded9ccd07c9ebf9cf02a2c7f7d313a1afdb03ab9ee9df02a4cf93f305bccccdf703ada685ff06c5a3c08319b784bb03b1b4bebf01a28df6c704ba8bb0cb03b3bbdadf06cbb994e304bc92cceb07d49086ef60eda7f103f8eae1f501e9c499fd0581c1d48103faf1fe950792efb8990583c8f0a1089bc6aaa501a8a3cba704c0a185ab02b0fabdb305c8f7f7b70794f6d4b901edd2d2bd03b9d1afbf4f45dd0dc603020089000002c7b1f10116b806d103030089039b000533010f390173d5d4954ecae08b018ad086910302cba812ea130026300138b6cc9b01028ec911df030300890e00060401060100050601030003030303060008000a060103030200110101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block100 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨71,2,true⟩],109,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block99 (.nil))
      22 642 0x61001087101030100076b01080601064401000001c8eae90101b6990db80303008910000604f3010601000704ef0160b0df81a101158e04d302e3030300891fedccdf010fb5a12cf81a000617010000030300001292e5f794f1017dd60bcc03030089150010060103030303060017e886a5cf010199ee0dde0303008902dfdfe3aced0103cdcc17e50303008900000189f1bb8b8114f9a9c2954d99e9c5ed01fab2bb92b101f5fba9d0f501818398888901b9a3d88be144abc6c2f5019af7efa99725ffdde0ab5ea09de483028bb8efb0c7028781ddef8b019289cca69f01caaa8ca9f755b1fae18b01bd84d7e5c3488cc69cd70180ad86a0af0bb4f4d7c306fde3968701b496b4e2cb01ecb6f4e6a377bee39db701ce8b8c83d95992fabaed0191b3babec51cbba8f5d9188497b49d01c59ce980e101fdbda984b90188c597bbcd01df91c0a1ef6a99aed98301a2b9eedcdb2dc1dd93ef01848e85fa910f95f4b1a565e29d97c7270ae8e4299b0286000a01f6010ceca1f70103abce17aa0303008954c8f5ede33ce6dde39f0da2adce970297d0f8d98301a0e680a4af018983e899eb59bfb884e341dd9ffa9f01c6f4c5bfd501af92adb5917fcdfda08967ebe595c5029391cff6a101fbafb7ebdd01cbeb87d6d501b488efcc910189bb81ce8971d8e9c3c54294b9aebd2ab2a1a3f901d5d88c84d501bdf5f3fa91018eb1c3e58976cfabdac501fbe6d19ffb01e484b995b701b4c08980af019cddf0f5eb25f2f8c1970e90e0b6d30280dd93b6fb01e8fafbacb74c81bddcbd349fa5d1f904daf5bcf1028f89c0c7dd729082f7e35aadeaed9f01dfc590b2d5270a82eb28b50302008901f000060a0104000081040015010105040103030403000a0101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block101 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨71,2,true⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block100 (.nil))
      14 960 0x303039e8fef011ca104dc0b000a01ef01030002000807b301318ba3f901a9e8dadd7abcd6ad01f39a8d91028d9fbb956596808135e9fbd101aec7b2b501eaf68de742ecd2d313c0cea3018c9e858701a6a3b38b029f80e9ef01efd4e5bf47cbaaab1cfdfdd30195dbb4b766afb08701df8ce6eb01f99294ef5188d9db21dcd5ab019aba8c8f01d6e8e7c12edfacad02a09a99f57890dee10192968ce5028af3c3c901dbc7bf9933be84856fecdfb701e8ca969b01b99e91eb1194d6d74dc3b28901c6a0e8ed0282cfc49f273dd80f980302008901bb000505ee011103c60109b88bb10102999a0f85030300890e000605c0010601000805bc01bd939adf029d9384e306d0c5f1cb05b0c5dbcf0683f886c304e3f7f0c702a3f7c4cf0183f7aed3049e8ec5ab02fe8eafaf3e8e83b70691c1869b06e4f3b18f05c4f39b930384f2ef9b01e4f2d99f04cecc9ad103aecc84d56ecbd8dd06c1fedbc121fdedd505f5b0f0b903b5b0c4c10295b0aec505afc7c59d048fc7afa101cfc783a92fc6edad0182f998a106d6ac9b850496abef8d02f6abd99106f1be9ab505d1be84b90391bdd8c101f1bdc2c502c4efedb901a4efd7bd05d8a2c4a504b8a2aea95f86aca106b2b9af8503f2b9838d02d2b8ed9103a5eb98850285eb828906b99deef105999dd8f5018fc481c706e2f784ab04a2f6d8b30382f6c2b703d6a8edab02b6a8d7af06e9dbc49705c9dbae9b01f0bfac9350bf96970583f282ff03e3f1ed8304b7a497f70397a481fb57a3d68306aad6d8e702a0fd81b90180fcebbd05b4afd8a50494afc2a904e7e1ed9d03c7e1d7a10187e1aba906db94ae8d02d1bad6df01b1bac0e305e4edadcb04c4ed97cf3b93c0a1068ec6c3850284ecebd74f42800f850302008903030ae607ad00820303030303000399000606010802860100007f87b7011ff00594030300890fa5b2fd0106c4c71ce70303008901f79ba2f5d124abfcf6c501c2eef7a38d029290b4b9b15a969ffe8501a9b7dd94a925e9f4abc1758bb1c1e5019cdc908cf701ebfdcda39b68afe4bab301b7d1a1d0d702a1e7f0aadb4ef8caabcf01edbbc4d8971acc9ed98b0289eecdd0f336ffa7d1e701d5c2a1feaf02d2fbffa36ce9cad9a701bc8b87efcb38bd9f86e30187dedc9d8701afafbae89901fed0f7febd7b838f95d501caa4ccabf912aab7f0cd61cbf586f102808eefb3b92d9fc9b4ad54f0a7ffbf01a491e595e320c3fcacfb6fe5b9c39f0197b6988eb101e6d7d5a4d5028ea8b3efe72713cdd631f30302008900000280000804010001000504010303040000000303030306000303060f000e0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block102 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨71,2,true⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block95 (.nil))
      12 170 0x3030f9d04000508010f9c04020000030300800303040000007d020100000303071800070e01030304000303030700050401030307000dcbf2ea8b09d6bc91e511b29cf7b7031a9ec533bd0303008915b6e09ad70102a0cff901aade030300892e000b0101093e011680baa0910adb8dfedf03c984d4f5030285afcf019f9c030300891b00081b0105ab9ed0cd01139b832c8603030089030303120005040103030603000a0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block103 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨71,2,true⟩,⟨79,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 256 0x30302000a5d01095901b3020c4427015e481d1a4d06020202010e050213000d490193020103000958010701ad01018fef0200000303018fee0447f9020100030347f7040417000569018003030804000501bb01019b0201000006000a01a9010185023e520c1725070c0b29020a0501830203001400081401053001067e010301000704010700030310d2a5b319b986bd08bdd7bf0306e2ce1af503030089000000000303000002b7c99cf301148003fc0303008942c9b5ccdb0112f4b82bd93b00061c010300030303030300000039cdd6a7faad0101848b0a9a160008150107b3bcd1d50106e3f1ec02a888030300890303040003030418000e0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_36Block104 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨71,2,true⟩,⟨73,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 292 0x84e010303080004000501c901d902430c0198160c133430121e07060c050212000d4b01af022a29120b122412180a0224010c0501ad020314000c590105018101800107008101b902180d1810140197183e020d0a0501b5020319000c01c9010199020e39151a062c1b07222501010c050197021d351e13030d0112222401020c0504002400081001052c010303030300070401070003030db6c29519a6ebfb1bd6f4a9030696931b150007680100000200052a010001d483fc950115d20491030300895c9bcfe8ad0114bbb02dbb1a00061c01030003030303030000001cf2a18edccb01018ef90acf1600051301030400059f81e1cb010ceeed2486030300890393f694a9e30107ab9cc202b3ff0303008900250005040103030403000e0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block105 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨71,2,true⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block102 (.cons rankEightThird11component_36Block101 (.cons rankEightThird11component_36Block103 (.nil))))
      18 410 0xf02c2010f028e01019eca8f012c83050800050e0119fae2a50106a0d820f20a000502af01a888e8cd990eaabb9cfd029f8fa6e7a50185b0f9b78901eb8bc0868d51ad92d5f140819b8ae901c8b3d0effd7bc4ba97ef0283f6effd8301f2caf8b1fb58eccb81df01bec791d0e324e8e4a0c713bcecd5bf019befa2bad322bbddad9b01aaee9392af0199c29bc7a702a1f4d1acbb65beb4e68f01edf0eacba301dcc4f3809b42e6c5cfff029888928da17ea9e4dd856cfded91fd01f5b0a2f79138fa86b0e501c1acbc95f901b080c4caf116a2979ad501ebc3e3d7f751e5b6a7db40b9bedcd301c8ebf4c1e77bfcdde9d90284af93ceed01b7bffcf6df2712e28938fd0302008901e200060601081c0100010005040103030403000e0101114b013aceb1d53292a2b73e86a7f50308dfc11ddc1200054b01fdc1bad10103a8d212a70303008903030400000014000b4501074101000003030305000504010303070017e5ccb929c69eff0decdfd50307cdd31bdb030300890190c4b6c50153d69b5bf603030089290007010105040103030603000e0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block106 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨71,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block105 (.cons rankEightThird11component_36Block104 (.nil)))
      19 404 0x30303030505000722010303000300067301f5020200066101062c010700810300094701fd04010000257003150e240b030f0523202906120b010112180007170101a3336309130a1b1130066c370c00000000120005040103030803000d02c60101f1040104000a02a801050e01bd020103000a02880101d3b5f9012cfd0690030300890e90cbf30105c6b9229c0303008901cdddaab99f4793aea59b5c909992c301f7d78093ef019b86d9dabb14bcddc6b729b9c8b3df01c580afb58b0181dbb1ab89029da298acb5108ea084ad01abd58785d94f84e0cca501eacbc7cdd101ffc8b2baf978feb6a6f5028be8a2a48d01859ea69089019a9b90fdb113d194e9ad01d991d1c5a952c7d5b1a567c4c09ecd02838ba79ff901bfe6a995f7399cad81f34e9997ef9b01e9dffef0c7018d8fd8b79306c5dca38f1bc2c790b701b789ae91e373e4b087e1028fab97898d02979ee185019dde85e2b15ab987d8af01f5ffeed9db01b2daf0cfd92710d3ac3ba30302008901fe000c0601000000030005040103030403000e0101050401030305000400
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block107 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨67,1,false⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 184 0x3030200054701054901061e01019f021f7e091808080e135a152038040202011005021600056801030702000d0198015ca7efa70127b206ac0900071f010304000000050006630103030abbc0f8b10105d1e71b96030300891100062a010bb1f7f8e3010a97c924c30b0006130105f8e9b3e90105aaaba502aafc0d00052401050401030303030005200153f8d0972efcfa994bbc89b30301eab70feb03030089000003030000001d000904010303060300160101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block108 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨29,2,false⟩,⟨67,1,true⟩,⟨103,1,true⟩],111,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      21 275 0x3030303010300810800060101052301d7040200075501008003030400070198010701940102cf020000030302ce04020000181015575a24194001bb0b551900055c01590f716f2d01aa300e02010a0c000701b1010679010000028102010600072201066701e1020c24303419200830018c2a0e050c0501df020300000303030307001b01a51a2a0418018a2601a21648010c00000001a03b16144d2501a25052010a3d00055401040003030007430101c702023d0a2737242401c711010a0501c51200051a0106008101c302103d30100512019c3504050a0501c10203000001bb0201000001b3020123000e0c01030302000d0101091b0134a2f3bf01328c07860303008903030303041200080101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block109 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨67,1,false⟩,⟨103,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block108 (.nil))
      13 168 0x30302001b3801e904010000030307000743011141010c45010501a50107290102d9040100000890ebf301259806890f00074701030402000e01010a0a01056801070003030705000701010650010000030304d5f492990108c1d01e97030300891300063b010896cae3db010fafea28c70b0006220174a5e387010a808620db0303008901b2b89d94d1010886858002cbfe03030089000000000303030003030303030000003000
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block110 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨67,1,false⟩,⟨101,1,false⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 178 0x3031eb4c6ed0147f107cd0b000b019001050e01074c0107018401049b04010005000b06010701000501940106640102f3020000030302f2040200001acc89952b929afb0eb0dea90326d606981e00072501030402000c0101052e01128ad78bb7ff0127e705d40b000813010495c881870125d0bb3ea00b000b2c01053201030300000493cdc5a7010bb603840303008909adcfef010ae6f821ad0303008920000606010303030003030600000000000c00
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block111 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨67,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block110 (.cons rankEightThird11component_36Block107 (.cons rankEightThird11component_36Block109 (.nil))))
      19 195 0x6480106a1e2830134dc06b9030300890d000801c901040002000701c1010701bd013dd5abb3cb14a689a3c53babfcd8d7030187ae0ade15001226012bd2c0afeb2addd5a5a52ac6a6a39703799f0aac030300891800060601060401060100056401063a0105a884ed0bc18da31a8edee1031ef205c41100071b0103040200071d0117adb2a3f3011ba3b83aed0b000b2601052c0103030000030301ab019100820ae9b2f7010780841de8030300891a00060601030303000303060700180101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_36Block112 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨67,1,false⟩,⟨83,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 174 0xdea99efab09e6a1d8a503a28b9db70303c9f111eb0303008919000601ac01054e018001000c018a0101870201000500081401053001076801070401070003031c97a6f71fc698b90ac288930305ebdc1980030300891a00065601000025ef9bb70111a103d80303008904f781c2c9bf0110a8af28cc1b00061b01030100051b0103000000069697d585e90171fc09bd0303008913000606010303040003030407000c0101050401030306000400
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block113 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨67,1,false⟩],285,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 62 0x61c01060c0106000103008103030600030b00050d0103030200090e010301000a2001030303030007130101040200060801020300810400150101000100
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block114 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨67,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block113 (.nil))
      12 577 0x30323d0cce3089cb98d02dee8af0357b50ded13000802bb01058cff8913aef38706baa6ad030286a117ff12000502a1010901ea0102a3029e00824aeaab9b0101e6bc16bf030300890199cb97b701c3f28ffb0298c0818302c2e6f9c701c6ca949301f0f18cd702c5befddf2086b69b01dd89d2c10287b0cb850c9efc8536c5f4c9028a88cf9d02b4afc7e1399df8e163c4f1a514a788cd3ece819101939bf29901bdc2eadd41a685a96bccfded01c09aeef501eac1e7b957e5c3d701828cbc9b01d6daada3028181a5e70184e4c0b301af8bb8f70283d9a9ff02ae80a2c3019ba3fee101c5caf7a5029a98e8ad02c4bfe0f101b1e3bd8f01dc8ab5d349ae91f12705b3b426fa0302008901d600081a010802ab01063101030100050e01060293010601000701f7010303158bbccd58c1a3c31dc0b6c10352870dda030300890000030303037ea8bcee9f69efd1b3fb40fdfabfb32cc58f858f5fe7fbfddb4baf90c3b722bdb9ceef0e84ce94cb03e898b7b90188eeb399955ffcdca4cd4bc3f0eaa97ee6dde2f56aadf2a8d141bc9bb4892d83aff9e541e5dc81ed2dacf0c7c904bb99d3810189c1b4b4dd23a59b91a90eecafd7857fb9defebd6b80f3c49960e4bde7874cabd2ace323b9fbb89b0f818ffdf742a3fcf6c32deb91bc9f04f9bac7d70189ffd5a9b37fe39fcca16baab491fd42b8dd9db52dfff1e39123e3bc85ff0faad0cbdb058e9aeec92701f69717de0302008900000001f000071c0152938ecf0105898426c50303008903030300031300050501030302000b0101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block115 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨67,1,false⟩],243,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block114 (.nil))
      16 171 0x54a01f002ae0300154a010601ae01087901d902aa00820303070006019601060100092001071e010501820102b902a2008206000b78010704010600030314f8e1f13a9eccdf13b4eef5035ad20e80150008470112fdafd3139af69d13a0eadf03028ff718a11200052d01073701030302af02a1008238d4e8a90101eefc16de0303008902b591f1830105ccf627b1030300890000030303000303032e0005050103030200150101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block116 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨67,1,false⟩],225,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block115 (.nil))
      13 404 0xc038e0104a602c304000b038e010f02de015fec9fb31dd2c4bd4b8ea9bf037fc30f9e11000a1c0112f89d991db9e5f71fc6f4bd0302feca1ab112000502930107029d011eada9c7a3cf11a893c5c4ab1adbaffca7a30dd699fac7ff13b7bce6aecb06b2a6e4cfa70fe5c39bb29f02e0ad99d2fb0dfcc6b5f48977b0b494e50aaacceaf7dd20e2ffa3b9f90386d9d4ff8519bf8c8dc1a122f2a8c4a49915ed92c2c4f510d8c8cdb6bd03d3b2cbd7990d86cf82ba9101b980daed05e2dbecc1b91c9b8ea583d50290e2a1c58d18c994da87a927e5bc86f716e097f4c9932093b4abac8b138e9ea9cce718efc195b3b30beaab93d48f159dc7cab7870898b1c8d7e313b4cae4f8f106afb4e399cd0fe2d199fcc502ddbb989da10df9d4b4beaf74beb2df8b0c90d7cf80992708aa03f2030200890ce5ebcb0102d09a18de030300893eacb2910107f0cf2aec03030089028b00051401061a01063001071401073601092401051a01bb02b800820500081201060100050601000000000303030303000303040d000504010303060300100101000100
      (by decide) ⟨112, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block117 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨67,1,false⟩],199,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block116 (.nil))
      13 687 0x3030303189d9de939f9cbe72fd6decd03018f8810ac030300891a000a02e3013c9cceb50103cbff1ca70a0006028c010a02e1011ba5d6de81bd02efa3c8e1d10fdcedaac5f91693d29bb88d17b8b2c9e0f11def97bad3850befc996a5ad12a6ae8797c1068b94bcc7cb0cc1f9adb9df19afc38f9e87798ff9fe9b029df0a8a6ff08d4d599999315c29efafdbb1bf983ebefcf19b0c085f7e77a8cf0d7fb0de7d6d2bca3149ebbc3aeb715c39bf1d79b1bfa80e2c9af09fab2be9bd710b197af8deb0495fde4bdf50acce2d5b08917baacb794b11df191a886c528d9d09da906dfbec18fbd13cd88a2f3e51a83ed93e5f90de8d3c99683149fb8ba8897029fea95dabf08d6cf86ccd31ba8cdc28edd02f29aaceef115c498e8b0fb270acb049601ec000602e30114a2eea10103ab9d1ac40a0006110102b981adeb010a81d92dfb0b001b02e2010502d10102b7b8f3e98b01018e880fef0c000a1a010602c4011685dca10103b1eb1bbf0a0006028c010001000702a4010183c298ac8907aacaaffccd13f8dadf9dd51a9fe2f6ee991988fa859bed1fb0829cecb10ba480e4a8b911cb88fbf8fd04b1c493eedf0ad8ccabbfa317a6dcdae0ab1dcde4f2b0ef1cb6fc80dec30283f2b0ca870ed282dfeb8f14f98af7bbd30b8dc88af48b11b4d0a2c4cf1e82e0d1e5d703cfd781d19b02b8ee8ffeef08dff6a7cfb315ae86d6f0bb1bd58eeec0ff0ebbca86b6e114e2d29e87a556d0e5c3ad06fdd8fd93f105e6f08bc1c50c8df8a3928918dc88d2b3911f8390ea83d511e9cc81f9b71890d499c9fb0484d2e186830aabdaf8d6c71deca7f8b1a903b99ea89ced16f9eba7f7cf2709b904870302008903030b99c8dd0102fda019e201fe000610013bdae79f0108f7e02cd1030300890e0005140107100108040100000303030303000303040b0005040103030603000a0101000100
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block118 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨67,1,false⟩],191,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block117 (.nil))
      13 666 0x303020008039b011fccb58d0103bf971cf2030300890e000a4e010836010602f3010601000902f50106200127b2a3df48c9d7d14f9b959b03018cbb10cc12000802b1010502c1010502c2010401000904d6010502b6010011caade1d5eb01a8928197f71cd190eaed8f0caef58aaf9b14e7fbe7f39704c5e087b5a301f883dbe1fb0fccc390ccc707bbb5a0adcd158ff4d5989912c298a9c4f1029ffcc986fd0ad983a6caf918adc2dbb5c515dfe6afe29d05bdcacfa4a911949fb385d17283d2c7dd1c9b82bc9cf50bf8e6dbdf8114b1edb9a2fd048fd1d8e58901c1f5ad91e10f96b4e1fcad0785a6f1ddb314d9e6a6c7ff128c89faf4d701e9ee9ab6e30aa2f4f7fadf17f7b4ace5ab15a9d88192830587bca0d48f1aed89c5ddd50acaede59fe107fd91b9ccb915d1d0eeb7850dc0c2fe988b1b9582b382d71383f4c2e3dd270bd9049f01ef000602be01189bdafbcd01019da20fc70303008902d3f9f3b6a70103d7e81af9030300891f000602b40138caa0a5010b87ba2ed6030300890000030303001400120283010efe9fde88cb06ee89bacbf728ab9cbfb3af209b869bf6db29a7d6b6a8972197c092ebc310f793cbf29b08e6fda8b5c71dcdd1fcc7cd15bdbbd98af9059d8f9291d12eeab8bab5dd0699c98986b92fe6f2b1aac51fc6c5eab19d17b6afc6f4c9098ef6ede4f17ee0caa89d22bbf3cf8fd51aabddabd38123b8adc684bd1ba897a2c7e90b87eadbcec102f7d4b891ed17dea98ca3f30fce92e8e79f318ba5edced728fb8fca92832aa098e2df29f7c9c186eb19d79cfa8dc311c786d6d0ef26addbaae2f51e9dc587a6a10dfd98c0acf905ed829cf0a51ad3d6f182ab12c3c0cdc5d727aa95a1d7dd2706fb03a50302008903030303030001f7000804010001000504010303060300080101000100
      (by decide) ⟨95, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block119 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨67,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block118 (.nil))
      12 537 0x30306c8beccaca308a5f3b7baaf0be0dd8dd6c70dbe91f8e4d316919a90ab8f17eecefbb99b1ba9b8d1d5b31d86edbce3bf0c84a2d3b7f50de1d7bec681119cc194e29912f9f5fff0a51bccfe97b6e11daab382c4ed20e59cd8e18522c2d1c3ef9116fbeae1cf9918d99fccdda51c9489a2f9bd1df1be8e87c902e1fbe7e8e504bfb0d2f6f107fa9aa9938909d7cf94a1951cb7cee8daeb1e9583d3e8f721cfedaa858f23ada295939b089ddfeef4b709fb94da82c30db5feb09edb0f93b39bace721f3b2efe6bd23d0e7daf4c903a986f3abc10586bbdeb9cd17e6bbb2f3a319c3f09e81af08c1a5b4d5e5270a8d03f001f10020028e012596add3a6db0ee89da79fa708bcb89dc79f18bee3bff6cb1be9c4cef5e705bbb4a2eeb325c08ae7cd8b0f91fabbc5d703faf2a5c1fd13fd9dc7f1a90dd1b8be99a11dd3e3e0c8cd20fec4efc7e90ad0b4c3c0b504a4cfb9e8ad14a6fadc97d90ea4f2e6e6811ea79e8995ad17fbb8ffbda501cda8d3b5f104f889e2b58d14fab584e4b90ececffb8cb11ed0fb9dbbdd13b9f387b88323bc9ea9e7af1d90b9a08fa706e2a8f487f30a8d8a83878f1a8fb5a5b6bb13e3d09bdeb323e5fbbe8ddf18cef3a88a8502a0e2fc82d122a5b9c0e1a90bf7a994d9f560a0fed69b10e2cca185c705cbc48b81ed2709f703df0302008901f20006260100000200080401000002000a0a01081401060101030003030405000504010303060300100101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_36Block120 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨67,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block119 (.nil))
      15 886 0x30304b38beb259ad385399ba3d7037ae312b313000c04b8013181f48f01039a941fef0a0007028f010c03f901a7e1f8f6a704f5c4bea0a3089189c8f49b09deec8e9e9711e3d8e8f08313b1bbae99ff16cd80b8edf7189ae2fe97f351e6b0bdb1029fc8f5e7ad05bb8e80bba50788f0c5e5a10f8ddda0b78d10dbbfe5e18913f784f0b58115c4e7b5defd13d5dd8ffb8515a3bfd5a5810f96efc9b901dcf9b4f3b509e1e68fc5a10bafc8d4ef9d0ecb8ddfc3951098f0a4ed9110ffe1c7c28f12cdc48cec8b15e98997c08317b6ebdce9ff078beac78cab08d9cd8cb6a70bf592978a9f0dc2f4dcb49b0ea9e5ff89990ff7c8c4b39513938dcf878d14e0f094b18915c7e1b786871795c3fcb08317fcb59f8581270db604da01ec000604ba010dedaff30103bccc1df00a000a02930117aaf1c38f7fcfa1878b019de9a28ae353def3cabf4688c791cb01aeacf6d5c71a9899d4ff0182bcc998fb5db7b1f8e913ad83b8c531c784bc9d0199ebb48099018c9587c7a5428ad9878160a4da8ad9169aabcab537a1d4dffd019fc684a3f90bb1a7a3b173d5d6e7ad65ffaaaeb91bf4fbee953a8efcf1ed01a2b3acb5e97dae9595d733a3e6d5b351bde7d98b07b3b998e701ac8beae4936281bca3ef01809bbda7c736918ee7a3118bf7c79179b0a78b8d0197caa88ee54dbff9cec128bae2aeaf0190df91f2ab6bd9fad299270b9a9f33df03020089000001da001402ed010a02e7012bfbc6d50fc1cebb33d7b4e9037e8f128711000716010502be013593c2b1010397f71fa3030300890e000601010802b20116b5dfc1829908b2b9c9849d05d298baa1a510f59da3bca916d7dfef91bd08d4b9f793c105f498e8b0c911979dd1cbcd0a95cad5cccf15b8cfbee7d312d8aeb084db04d588b886df0ab7cb83dbf315dacfecf6f712faaede93ff04f788e696830afbcbdffabb169ed0c995bf13beafbab2c705bb89c2b4cb0b9dcc8e89df16c0d0f7a4e313e0afe8c1eb05dd89f0c3ef1881e1d5ddf109febbdddff5079e9acefcfd12c19fb8988118a3e283ed950aa0bc8bef9907c09afd8ca112e39fe6a7a50be1cceaa8a71784d1d3c3ab14a4b0c4e0b306a18acce2b718c5e2b1fcb90ac2bcb9febd03c0e9bdffbf270e9104ce0302008903030bd6eded0103c8d41da901ff0008130102958be9e7010baebd32e4030300890f00060e0103000303030500050b0106040103030200090101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block121 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨67,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block120 (.nil))
      16 577 0xa2201040100070401060100060e010506010835010604a8010601000f04aa0103030bcfddb91bc6de971edec4dd0373eb12e113000703e5010503fb01339bfe958339be9c92ef4682d88ec74ca4f68cb319bce2e9cf1fdf80e7bb2ca3bce39332c5dae0ff0ccd9593f512efb391e11fb3ef8db925d68d8ba54581a380c14ba3c0fead05d4d3e2850bf6f1dff111c2eca9d917e58aa7c524a9c6a39d2acbe4a18949f6fa96a550999894910acaaaf7e910ecc8f5d53d87acc0cb43a9cabeb74fee86ba8f03fcfb9ffb23a891959729caaf9383368eeb8edb3cb1898cc716b8c3bfbd1cdae1bda9299f9db9812fc1bbb6ed09c8f5e9e30feb93e7cf3c85f7b2c5270385cb20bf030201cb00050290010b02ac0108c7bec7c1cd05abebde84a116adf78acfc91392a4a1929d03888691dfc117a5e4a7e89510eebed4edbd0dd2ebebb09128a9f6eebb14c6888cf78f0e8ee2b9fcb70af38fd0bf8b12a2a2c0d2af0f86cfd7958308cfaa849aab05b3d79adcff07a3b1d58e970487deebd0eb1589ea989c9311ee97aedee701e3f99fac8b1681d7b5b4df0fcab1e2ba870caedef8fcdb16bdce84818513a1fb9ac3d90cead5c7c98109cf82de8bd510fe95ce9ef90de2c2e4e1cd07ab9d91e6f5048fcaa8a9c90e9eb9b3adf30b82e6c9f0c704cbc0f6f5ef01afee8db8c30bbedd98bced08a38aaeffc112b1f9ba83eb270dfa04e603020089030311cb8bb10103acf11ebb01fe0008120138e0b4db010b8bf834e2030300890e00060e01030003030303030008000a060103030200090101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block122 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨67,1,false⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block121 (.nil))
      15 795 0x30303033ecce6c4bb1082ebee873d9cf8c19f0ed2fdeaeb3abd9cbae70bf3a1e4b3398daeb7cb0ac3b3e19715e9f6f5fd2cb6fd9fc914ba88f2e12b878f9cad11daaceca928a7b395f510aabee98d26f7c592d909bb98d98120889f82cd088baad5e51ed8b0ffb105abcecfad1bf8d4f8f903fbe0cc911ac8e6f5dd25efaa8ac33cbcb0b48f24bfbc87a73b8cc2b0f321dfe080ef38ace6aabb20aff1fdd336fcf8a79f42a3bbbc8513d9c0e5d140f3cdb8e912a9d2e2b51dd095f79b349d9ca0e73fc3dfb5cd270288e623b7030200890001d2000b02aa0106d0c1959d951286d3d19e8901b3fdd0dff10cea908ce0e50adab48485a902b18983e69d05bdf0bfc88510f482fbc8f902efcedda9b30ea5e199aaa711b2c8d58c8f09899dd4ed8306f9c1cc91c712afd48892bb01dcfe87d4a30d9390c3d5970f8da7a9e1ef06e3fca9c2e309f0e3e5a4cb01c7b8e585bf13979a98ca830aedef98aaf70dfad6d48cdf05d1abd3edd30bacb4f1ee8d038389f1cf81068ff1adb0e911c683e9b1dd0fb6a7e0d6a1078cfce0b7950a99e49c98fd01f0b99bf9f107cbc2b9faab1381d4f5fb9f02aefef5bd870de591b1bdfb13c09acfbeb50b96efcf9fa910f1f8ed9fe3270bf9059d03020089109894990102d18f219c01fd0006110101a5a5d1ab010982d339c4030300890f00071a010001000d028d010d02a3011493da9f999b06c9f9a8aaa701bcba839adf09f8dbd4fa8b0899fedcbaa710d6a0ae99d30bc8e1898a8b148582dae9b70da0929fb1fd15dcb3f191a910cef4cc81e1038593d592ed01a6b6dcd38909e2d8aeb2b504d59989a2ed0d91badb829915bf84e8b1e107f5a3f1c2ed02e7e4ccb3a50ba4869e92d109c5a9a5d2ed1281caf7b2990cf48bd2a2d115b0ada481fd0ecbbce8cac30181dbf1dbcf11fa9f959aa704b0be9eabb302d1e1a5ebcf0b8e82f7cafb0680c3d2bbb30ebce5a49adf07d7f4e8e3a5109496bac2d10b86d795b38913c2f8e792b50cde88abdafb159aa9fdbaa70eb5b9c282ed270ba904f90302008901f300051e01103201070401060100060e0109160106010103000303060006000a0601030302000b0101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block123 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨67,1,false⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block122 (.nil))
      22 504 0x30304c4a88d0101b0c40db803030e00060286010303000001e8a292fdf383010b9f03bc0303008914000f06010503d501060004f1d7df0102f3d415ac03030089000043f9b5d901c3deefbd03c3a9e38504c38f9ce902cf85d8fd03ceeb92e105ceb686a906ce9bc08d03d4cbeacf04d4b1a4b306d3fc97fb60dcecff05dfd88df306dfbdc7d701ec83d6bf02ebe990a30382ebefdb0482d1a9bf06829c9d870efcf28b058df892ff068dddcce3019aa3dbcb029a8995af0693bea4d1209ef9d5029fe9ed9d039fcfa78101abc5e39502abab9cf904aaf690c105aadbcaa502b18bf4e703b0f1aecb05b0bca29306b0a1dbf703b6d286b904b6b7c09d01bce7eadf2772e20c8b0302008903030000000001dfb0828705c185a38305efe6e2bb02bcf380f706fc8ba0e303c997bf9f03f7f8fed745859d9302b5efedd10697c58ecd06c6a6ce850393b2ecc13e8289ed049fd7aae904ceb8eaa1019bc588dd03e2efc4e52ffbe3a15edda2d904c0b2c3d501eb81e18105ccd781fd05fbb8c1b502c8c4dff104b9afb0af0186bbceeb01b59d8ea30596f2af9f02c1c1cccb06a396edc706d1f8acff039f84cbbb058fef9bf901dcfbbab5028bdcf9ed05edb29ae949d3e8e704aba989e3069c93daa1276bf20bee0302008903a7000622010601001a01010512010606010303040003030400000000000c00
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block124 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨67,1,false⟩],103,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block123 (.nil))
      17 201 0x30304000901ef018201caa2cc830103e0d63ff103030089000003030315000601850107019d010c01970102f79ae50101fcab0ef6030300890e0009018101050a0105018f01070193010180abc1acc97ab7f581d728e7fcab9d032d8f069915000e220119efb2ffb91189c3e8a765f6fcabed0328b505fc1400084801060100051e01051401091c01078d05dd008203030303030b00052a010a06010303000000000283a6d6c195bb0110a60482030300890303030304000303060003030423000e0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block125 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨67,1,false⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block124 (.nil))
      16 138 0xc8ddbe931ac8b9b38e5aea50369f608fa1100063301060100051c0103030303000504010303070300075b010c690102e5c2cb012185058d09000968010c6c010d1a01051601054e01071c01051801050e01083c0182030303030306000526010a060103030000000067a2d301199404bf03030089030303030400030306000303041f000e0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block126 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,4,false⟩,⟨29,2,false⟩,⟨67,1,true⟩,⟨79,1,true⟩],133,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      29 200 0xa0191010301000501b60105850200050801058404020400066e01070001070081000003d50a00063b01d4040200001b0602a00c2d35475f480c080301010e00000001832b553d783d0b402c150a2400076e0101060081040005018701c3020200052201c204020300053001f7020d0182350f50077a77103009080c0502f5020300001700090101030080030304000295090006200102890242144574100601b6462e030d010c0502870203000001f70201000003032000180101101201030302000f0101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block127 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,1,false⟩,⟨67,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block126 (.nil))
      15 239 0x3030aa104000508010aa004020400060a01060b011010010e77010569010504010601d701668f0200052701668e043393020100030333870404000010000501b901800303030400074a0107fb0200061501fa0402000006dd070005080106dc040200000303070000000c00055b01b3d6ded70141a908860900073401030402000c01010001000567010002968189010cb803910303008904f4ff8ac1010be18622bb030300891d00063e0101cbd0f9d30114e9a52ea70b00082501018dcc87f7011281992ad303030089039de29c96b9010b8edf8202fb8903030089000000000303030003030303030000003100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_36Block128 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨67,1,false⟩,⟨79,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block127 (.nil))
      15 119 0x30304000701ae01083e010105008101cb02010800134501a301000718010914010c2d01053701051501010500810400095c0110460101910201000500081801052c010700000004000720010704010700030352d6a29f014dd2be58c70303008912000606010303040003030407000e0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block129 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨67,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block112 (.cons rankEightThird11component_36Block111 (.cons rankEightThird11component_36Block125 (.nil))))
      15 205 0x46ef89ad33cc82a72fdecdd9030198d00aa612000a60010001000c68010504010501a5010002b6f8e30125fe05bc0a002001a3010fb4e98dfb1581d89ab50780c888e70302bde40fc2030300891900060180010654010664010301000704010700030312aea5bf0dea82f104ce80fb0305b0f717a80303008900000303000001a4d1fcff010f8103b803030089158fc087010e98a425ed380007180100030303030300000066bda101638f08ec030300890303030304000303041e0008010105040103030603000a0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block130 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,4,true⟩,⟨29,1,true⟩,⟨67,1,true⟩,⟨73,1,true⟩],151,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      22 174 0x3030803000c1701ab020200051201aa04020300082201000100051801038104010000243710240c701f01183e09020c00000003030800000002e102283f450313153908080502dd020a0c1f1c1409151b273010010c0502db02053e000d4b01053f01180a010606010821010289020e1f1c3f5321140810010a0502870203000003030080030307000303070001ff02120d080b5901751d04010a0501fb0203000001ed02013a00290101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block131 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,4,false⟩,⟨29,2,false⟩,⟨67,1,true⟩,⟨73,1,true⟩],151,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      34 156 0x835010301000901d00106c30401000005c7020000030305c6040211000601b90104e10401000006000601010b610183025b1b09241477033e018769100502010e0502ff1500063d0102ed0230100636030761780c01eb10020c0502000002cb020119000c200102a702252a4d451a3601e2400c050a0502a50203001500060a01800303040003030303090036010106080103030200050101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block132 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨29,2,false⟩,⟨67,1,false⟩,⟨73,1,false⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block131 (.nil))
      19 112 0x30302000c5301060b010c18017fe9d30147e308c90800106e01072601091601075b010eef04010005000b0e01030307000400063701030100053e0107870200000303078604020b00090101091c0101a2e8be910146d808af0303008903030303041300080101000303000000000700
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block133 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨67,1,false⟩,⟨73,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block132 (.cons rankEightThird11component_36Block130 (.nil)))
      24 179 0x50188010701b801097401c8cc8f010d9903a10303008901bff2cd97010cbd9023ec030300891b000601900105a394dbb50112a3a4309603030089000000007be7a9e70112ed822e930303008921000c2501050f01bf040100000000078b0900050801078a04020000030300800a001b0a0105280107000303070500160101070e01030100051f0103010005230103030184abea89015483ac5c8f030300891100060601030304000303040700080101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block134 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨67,1,false⟩,⟨73,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block133 (.nil))
      15 140 0xa63010001000866010501010301000b5e01ff0100156401c302160b132519021c0511070a0501c102110145071808122f080501bf02051f000c57010303020009300101000200084301073f0101050081000001d3020100000c000606010303040003030400000001a902100d1706060637091a010a0501a70203001e000504010303070300060101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block135 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨67,1,false⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block134 (.nil))
      18 134 0x300054b010b018d010a2901b5020a01884a0807412e551805060101010e0502000002b1180006120108010009720102a10201040012560106200101d704090e01051605081006011c0202010e05010003036b0419000e1c01f3b3ab0101bed611dd030300890d000806010000000004000606010303040003030407000c0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_36Block136 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨67,1,false⟩,⟨71,2,true⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 191 0x901a501d9b1cb0129a406b3030300890c000e01d701064a01132201dd01000e2201055a018001000c019b0101bb0201000500081001053c010303030300070401070003030eabd2dd13d187b30fb1bc910348c608e7030300891fdea1ceb101069e891d9c030300892800065401062a010182e19ebf01158a04a8030300897ab9d7e6c70113f6f02fba1900061e01030100051e0103010005220140e6be8a9ce101019be00b8a030300891000060601030304000303040700120101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block137 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩,⟨67,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block135 (.cons rankEightThird11component_36Block129 (.cons rankEightThird11component_36Block128 (.cons rankEightThird11component_36Block136 (.nil)))))
      19 297 0x30302000658011b270102c70401000006000702980111029d01090e0101f50401040007010105040103030603000b01e5010d9fcec2ef013ef309eb030300892dd7fbf1bb1fd1fdc2b703c680e4af259cd08bbb0edba5f6b755a7c7b314a5f8bfbb069ffa90b7178ba1e3fd0985a3b4f91cd5f4ad810ecff5fdfd27eb99bf8919e59b90852db5ec888d1fafedd98919cebb9f910bc8bcf08d1f998de89511938fb9912aaeb2fa9d1ca8b4cb991cb7ed9121f387949d0381e191d324d8b0b8df08ccb3dad72aa38381e313e1d8ecdf05dbdabddb19acabb5e30ba6ad86df1c91d4daa50e8bd6aba121dca7a3a913d6a8f4a524c1d0c7eb16bbd298e727a6f9ecad2701bcdb11850302008901d9000c0601000000000400060601030304000303040700120101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_36Block138 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩],63,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_36Block137 (.cons rankEightThird11component_36Block106 (.cons rankEightThird11component_36Block94 (.cons rankEightThird11component_36Block61 (.cons rankEightThird11component_36Block37 (.cons rankEightThird11component_36Block31 (.cons rankEightThird11component_36Block30 (.cons rankEightThird11component_36Block36 (.nil)))))))))
      28 108 0x4babf8db42dcbfc153a9af830369b608f803e8030300891700070401075c010bb8dea4a901429607a6030300895f95c0a1ed0eb2eeed8325ca84ede1033ebb079c22000812010de7cdf1ed012ffc06f303030089030303030413001801010504010303050300180101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)
end

theorem rankEightThird11component_36_closed : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩],63,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  rankEightThird11component_36Block138

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
  change rawFangClosedBelow [(3, 3, false), (7, 1, true), (11, 1, false), (29, 1, false)] 63 4 (10 ^ 21)
  exact box_closedBelow_iff_raw.mp rankEightThird11component_36_closed
