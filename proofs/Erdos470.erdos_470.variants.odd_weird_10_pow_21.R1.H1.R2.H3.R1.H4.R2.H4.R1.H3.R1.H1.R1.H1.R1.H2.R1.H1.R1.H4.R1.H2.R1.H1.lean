import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
  private theorem fangRankNineRaisedNeitherAt11At13component_69Block0 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨163,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 226 0x299adb6e301cba7ebf10203d4c819951000051d01053501070001abd9a48fe701cfe5f8a88d0220bb06de05030089040507000cd79483a701a5b198c5cd021dfe06c12b000624010700040503050700030504050700029ffabfe502d8b1b9f70201f0dd139f05030089030509ecb1bb108b87e90202dfeb17a23200061c010000020006430140f0c5b315d097910201d9fd12fa0e000615012bedeea70196abfc8d0201c2c212b40f0006160101f0be8cfb02eefce4a90201b4e711f410000a190101bbdc98c13ec9b2eb0201abc411d505030089000003050718002e0101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block1 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨157,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 215 0x76b399cd27bbddef0203e6bc19d20e00051c0105340107007ba3eda6f902cb9a939e930221d906ee050300890405070001fbf7d396d953fd9bdcf3021f9006d105030089030507000405033500070601070003050405000003050697e9850eb2f4d70202eda417da1800061d010000020006440103c8c48d01f7f3cdaf0201e2a713a80f0006150152a0c099019e96ccb30201c9fa12e00f00061601019085b4c501ba96a4970201bbdc129f10000a1a0102b5bff1ff0382f1d1d50201b28c128005030089000003050700010200811e002d0101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block2 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩],151,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block0 (.cons fangRankNineRaisedNeitherAt11At13component_69Block1 (.nil)))
      23 209 0x405020008018e0140d4f68d01dfee8daf021aed05f50e00065b01000003051dc9c1f722c3e3fd0203fe9a19e61200062201040502000a01920102a4c2b9ed61c0e8cf0220e906e303fa1000087401040100073a01018bb99d850299c192b7021d9d06b603ee05030089040506000f9788b5d518dba8af870219cb069603e3050300890305063100054201040506000305070001a2a5d0b902e583a4930201b88c11b5180006160102becad19503aba68d870201a4a410f50503008914000c140103050600020400810800230101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block3 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨139,1,false⟩],173,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 211 0x18ab4e1fcdf02af99a7c7f502268807a5050300890405070001a7d49393df02cb84949ef502239407860503008903050731000b2e0107000403000728010fd592d3059cb0f102039cca19990e000628010405000000000305080006700104050000030513bd89d511b68ec70202f5cc18e8050300891800065e0130d2c09f018489ebb50201e48d13f70f0006150101ccd0d493449af1b10201d48313b20f000a1a0102c9c0a88901ebc4a5830201c994139105030089001500050801040100070401030507000104008108002f0101000100
      (by decide) ⟨86, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block4 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨139,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block3 (.nil))
      12 195 0x1bc9dbbf301ed9fcdb1020696e81ec510000801c9010601c501030507000305070050f8abb501c7d785e7021db006b416000c510106c291ef0d8d91a50204e4fe1bf80e000f51019598af0a858be502029efb138e0d000e51015bcaa18b1ec3b5d9021da306a5050300891100081c0115e298d11d8ef49b0204c0a31bb50e000c1c01030507dfca910a9df1db02028de412e105030089000004051800062101019dafc0eb028fc19e990204a5bc1ba005030089040507000405071b00160101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block5 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨137,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 181 0x1afcb808b0184ab81c90207b3fc219c0503008956c3b79566d393f70206e8d1208a0503008936cb90bf01a5e7ddf50206bc961fef050300896bc0bded01b7b9c2af0205ff9a1fa005030089019cc397e301c7e58b810205d1a11ed6050300891ae8caff019cc6f1b50205a7c91ea705030089040503050305040502cdc6a0bdcd01df8686bfcf0227dc07e80503008903056b89eda88b028aabc9a0d90223fb07d90503008901a6002b0101050401040506000400
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block6 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨127,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 117 0x305030507050007220103051482b9d91ad4bdf3020398f219fb1000062001040502000a1c011785eab5189df2e70202ecf1199b0503008912000608010405000004000619012fd6b09d01f5defadf0201dc95148205030089001400110c01040100070401030507000102008108002d0101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block7 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨127,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block6 (.nil))
      17 200 0x601950105019301ab91851be285d70204f6dd1cd70d000c01930104050e82c7970102a7a213d0050400890000031300077b0101b6cbbfa701aab1eedd0204d9b11cc110000c01870153bdc6f7eb0191abc6d7f90229d407d11000086b0140f6f6beab15d2a7bfb90226be07b0050300890314000554010301000706010700030504050000030517cbf2ef11ede6a50203c3c81aae050300890000040500000023000f2a0105ccc9fcef1bc99dcee502049dce1bc205030089040507000405071b000e0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_69Block8 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨127,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block7 (.nil))
      15 273 0x2eeb91af538f9ff50209d29424ac0503008912000801d20139f6ef9713a7cfdd0208d89822e00e000901ae010901b8010540010508dd8289ed0debb6d8cf020692df1f881100086a010601b0010601ae011497b2ad0ddcc68f0203848a15a00e000a01ae010305039ef3b68b018aa6bcd90208cf9123ea1200062c0144dcc5ff02aedcecd50207eff322a00503008901e4dfd380f54c9ff180a70208c6c2d50393eb050300892a00086a0101f38edaef01ffc5ad850206e1c41ffa050300891400060401070004050400060401070003050400061c0103050f8885bb198181e902059ef31d9d1000061c01040100051c01040512c4e0fb1495e0a90202ba8a13ff05030089000003051800190101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block9 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨17,4,true⟩,⟨19,1,false⟩],133,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 251 0x79be2aa94c38905a0c3d7b3a4830203a301fa01cd050300890405061c00055a010305070003ffa1d99bc302edb68e95c1021bc905f6050300892996b5a70ddce78d0202e6ba1526000701920101ddeea0b2fd03dee29c94ff0219f605e80503008922dbddf92b95b7930202d0ff14fb23000a4e01299980db973f8cdae7dd0216e405d203c00503130010018c010c65010305060060d5fdeabdab209cd4ce94b90216f905bc0503008919000625011da3ab9be141bccd80cb02149605a703ae11000825010a210107002bfddc8fdf0ed4c9aff50213b7059b03a9050315000a1901040506000011bf04fc03a102ce0504008911001b0101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block10 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩],127,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block8 (.cons fangRankNineRaisedNeitherAt11At13component_69Block5 (.cons fangRankNineRaisedNeitherAt11At13component_69Block4 (.cons fangRankNineRaisedNeitherAt11At13component_69Block2 (.nil)))))
      29 301 0x1a39485b901bdb38bb30208e7ce22ff050300896294a9f301a7ddecf102088ce62222000501c4010a82b9ad46ecad9f0207bab321c6050300897597a5f72787e1fd020789e321aa200005130187f68c852da7aed70206c78b20d80e0005018d01bda8a5ab0182cea6c9020694ec208a0f000601a101070001a1c8fc8501bcefb2f70235ab08d104d305030089089abfd1f502de959ba70205b5b51f91050300892b001d0101050401030506000198bc90f701e1a9e9dd0205bc921da7050300893aa3e6956ad6e9b7020588cd1cde2600051401aefbf58b01e8e9e0b90204e1e11c9a0503008901fadbb9e701aae9affd0204bec21bee05030089040503050305040501f3a9deef8502d9cbcbfd970221ca079805030089030546002301010504010405060300100101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block11 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩],213,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 116 0x305070006fea9caab0da9f8bbb904b8d2e9930301949710b619000a1a0105969197f903d1c6d2d3020189a2108910000f3e011a3801051a010196a881db04a8f3b4c9020185d60fee05030089000003050719000b26010714010508010305060001040081040504000405040f00120101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block12 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨199,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 128 0x89bf9d0d507a1faf3c70bbccdd7ed0301bca6128e1500061b0107bbe4ebd10c86e6999b08e6af83890301af8311cf15000a1f010bb3d0ace308db8585a10cdcd6998b0301a68611b115000a18012e8bebe10faececb020199e91182050300890000030507000405071b000706010104008104001f0101050401040504000400
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block13 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨193,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 227 0x305030503050700098ac688cf0795d1e8c506c480b3970301d9c912f80503008940afc6948515bac286d701ace8b8ba9d03229407c0050300890389e8dcb7038dfcd5bd0202f7e6184900053a0106019a0105d6e6d0d301f2a29af10582d7f0bb0301c29312b21500061b01098caff8b703848ffdbd0aa4ecfcbf0301b4bc11f115000a1f010da5faa6b50998faf7870ccbcda6ed0301ab9b11d315000b1a01a7b5fba701b7e7a98d02019ecd11a30f000a1d0104050700669b9f8902868389a30201879410d505030089000003050700010500812100290101050401040504000400
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block14 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨191,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 237 0x30501a5e19ad7038ac48e9d0201f2e513aa0503008945f783cbdd4ca9a0d99f02268f07d425000549019cd29cff01e49dcfd50203a3af19b30f000877010000000003050600056f0190f1f7b101df97b2bb0201dbec13840503008944dac288fb16f3c0d8a90222c207c50503008902eec38cc901ffc39fc30202fbde1982050300893a00066601259ec1ad0cb4eb8f0201c49812be0e00071601b8f292c9049adadbc30201b6ae11fd050300891300072e01bac183cb03d0b491990201ad8111df050300890000031600080c0105040107000405000003050700010400810e002b0101050401040504000400
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block15 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨173,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 236 0x3050305070002b9cbd1ab68c3f0b90201f2dc14800503008920fabad8f93cc1e2f5d302268e07f6050300890289f4f4b301ddfec2910203a39f1aa43c00087c01052e01d1acd0ff02c38eef950201d8cc13b6050300895b9de4a71eb4cc8d7dffefaf0302f69019c32500092f01f9e1f2b301a8cba6910201c9aa12f205030089019a8cadfb70c9d7a962de8fe30302dbe018ea2600061b0106190156d791a901d39497830201bf8112d20f00063601030100060c01061001050c01000100050401030507000405070004a598c2b901b7889693020182f710fa050300890000010400812200330101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_69Block16 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩],175,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block14 (.cons fangRankNineRaisedNeitherAt11At13component_69Block13 (.cons fangRankNineRaisedNeitherAt11At13component_69Block12 (.cons fangRankNineRaisedNeitherAt11At13component_69Block11 (.nil)))))
      27 176 0x7bebfa4a309affbebd106c89cd3d3031e9f06db03ff050300891a00072501051d010e939f81c333cd899e81021bde06bb03fb0503008903050418000701860106000305040504000305060002cdd3f4cd05f885eeef078696c2a50301a589118e21000a1f0109f3b5c2d70ddaf1b39d09e395ca9f03019cce10f115000a1a010584d3c09d05a6aac2df0201918910c3050300890000030507000405071d001801010504010405040300160101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block17 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,2,false⟩,⟨17,1,false⟩,⟨19,1,false⟩],285,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 126 0xc7701030551df8efb1b9fdaa9024ebb0e9f050300897fc3838d01909fc38f308ac1850349e70df80503008903052d84befd32c7c49f0243fd0dce050300893effac9b14ffe48972a0bdf30342e90dc9050300895100123201051801050a01040502000305040003050a00080c0104050400010400810800170101000100
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block18 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,2,false⟩,⟨17,1,false⟩,⟨19,1,false⟩],279,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block17 (.nil))
      26 174 0x305040502000307000701bf0111e3d5f13ca083bb02659d0fca0d00064201030506cfd3bd029ac6bf01aee5d5d5035be20f89050300891ecddeb944fb81d30256e40efd05030089748cd8df01dede9bf501a6a1dde70351d00ed405030089030540c0bec5014b980ea8050400897caec0b901ebbbfed34ebed4f10349f40ea305030089029ca2d521b983e70247ed0e99050300890405010400817c002701010504010405040300060101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block19 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,2,false⟩,⟨17,1,false⟩,⟨19,1,false⟩],241,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block18 (.nil))
      40 225 0x61c01060e01040502000305000601f801050401030506000405060049d6c8a318c7c2e10274fe108a050300891b92bfe1568cdeeb01b6e6ddb90370981083050300890e95b9cf39f386a50267b60fdf3c00051b0105030501f6c49ed301a7af92a137e5868b035de10f9e0503008903e2bfc73ae384cd0258d40f92050300895aadb0fb1e8f90a90253b30ee805040089030508f1f7a122b7d7eb024ce80ebc0503008925d887870cc882ad6392cb9f034bc10eb7050300895fa5f3bb1fe1fbe90249b40eac050300890405030579003101010504010405040300180101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block20 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,2,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨229,1,false⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      44 263 0x30531e4d38510cc9bd70201c3af1396100006160104052d85aaab0f81e3b90201a6be12bf1000085601040501aa9fee8f38dffa8512f5a8d7030190c911e80503008930cbc2933ab2d3d102018dc011d8050300890f8cf09144e3fcfb16f6d4a9030187da11d00503008908c6feaf18ecd4d5027d8c11a94e00064001030551e0be9301a89bb4917ec6e18b0371b410e10503008920d890b722d89ced026b9f10d30503008974ea84c126f8d6eb57c0ac990364f010a60503008903050c85cdb11e86d99b025cf50ff50503008901eac697b74e97b2bd68cfdfcf035bab0fef0503008937fdceeb12d4c4f90258e60fe305030089040503057c00510101050401040504000400
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block21 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,2,false⟩,⟨17,2,false⟩,⟨19,1,false⟩,⟨223,1,false⟩],225,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 288 0x30558e2fdb54fefbbe74cf3d0cd0301d8c913ed14000614010fa3cfa716cab58d0201c8cf13b70e00066b01040525e6c5a30101aafb12df05040e0006590104050197a8cb8501abfe87d701b2eff19d030194ba12860503008913b79ed106bd8a9b020191a811f60503008902d884cb3efdc09914ff95b303018bae11ee0503008908efd2f502fac6a7020180bb11c651000643010305019ff0f4b135a5d1bb56b493e90374bb10fd050300893f9e989d2ca090df026e9010f00503008901d8d8f49b01d9b1c48901918590830367cc10c10503008903053999ac8b2cb6aad9025fb510900503008906b68bfd029283ff0199decad5035de6108a050300891bdfe9892385e583025b970ffe05030089040503057f0057010100040504000500
      (by decide) ⟨112, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block22 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨211,1,true⟩],229,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      43 254 0x7c08889328b86e310d982a10301e4f214b4120006140111eae88305f8f8810201d48413fd0e0008350128a4978d1f9c9f8f0201b4d813a20e00061f0103050405018481a7f9019f84ec9301a88682f103019cf312c719000a1e0162cee6b70196b1e6bd01a7d2e6bf030193a412ae1400064601040502000305030558d0f5f55ec19cc701a1b7c9ad037b8b11ba050300891ac7e6b134dbcdfb0274b211ac0503008957c2a2871d968bad09dcd98f036dbe10fd0503008903050ffbfbb71da9a8fd0264ec10ca0503008914bded9106e9f9db02a3a8c903639110c4050300890cecceed358e918f0260af10b80503008904050305018100530101000100
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block23 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨199,1,true⟩],223,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 304 0x22e9f1cf37aaa8c53e9590970301ffe715a612000618015cb580bd4bd9a0ff469081950301f2d8158212000614012ddfb5bf0f9fe7950201e0e814c90e0006160104052695aed10cdcba9b0201bfca13eb1000085601040560c8c88d56b9d4ef538a83e50301a6ae138e0503008905c4a3f91498c8930201a2eb12fc050300894df5f58351b482811b91abab03019c9512f40503008918bbb6fd1ba49bbf02018ffa12ca4e00064201030541d5b4990190bbcab33093ee91030182c111fd050300891cff81a509d580b7027bb411ee26000529019488e3d331adcbf151a0bafb03748b11bd0503008903050a80a7c303aae2c1026af61189050300890181fff2c56fd2f7d701adeca09d03698e11830503008916b8d3b107bdc6bb02669710f605030089040503055400590101000100
      (by decide) ⟨111, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_69Block24 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨193,1,true⟩],225,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      45 298 0x30503050797e9a8ab0999c392f910d6abe6d30301fa9e1518000501da01000003052bf8efb92cf8b7930201e7e714f21200061601040519b28f872983d48d0201c5c51492100008580104055ab29bdb1e90dec93ed6d8b30301abc413b30503008926a0f9af30acacc50201a7f313a205030089019fd9e2d56b80b8a7018f9ac1cd0301a1831399050300890ce4b6eb04a1bcf9020194b712ef5000064301030552d3fcdf0192b9df9501a7dbd5a7030186c812a0050300890bcc8ca32c80ad81027fa01291050300895fcfa6c51fefe2970188abb89d0377d911e005030089030509cef595039aa787026ea011ab0503008934fcf6c311d4a7c105f1b7eb036cb011a4050300890faafc9731e5ccbd0269ae1198050300890405030501020081018200570101000100
      (by decide) ⟨112, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block25 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,2,false⟩,⟨17,1,false⟩,⟨19,1,false⟩],193,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block20 (.cons fangRankNineRaisedNeitherAt11At13component_69Block19 (.cons fangRankNineRaisedNeitherAt11At13component_69Block21 (.cons fangRankNineRaisedNeitherAt11At13component_69Block22 (.cons fangRankNineRaisedNeitherAt11At13component_69Block23 (.cons fangRankNineRaisedNeitherAt11At13component_69Block24 (.nil)))))))
      19 172 0x3050305070049e4b39164a9e8db21b8cdc90302bdfe161700055e0118eba38d30b5b4cf60b58e8503029be1169e050300896ac1eea94df58ae319fcaea1030287e115d0050300892c000d01010b56010305060026a1c6cb0ce0c2992dd0dcb30302939a15f2050300891a000e280106b0a7d35ee8aff14df9cbfb0301f1a114d705030089030518000701010604010616010704010600030504050200030504000405040f001e0101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block26 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,2,false⟩,⟨17,1,false⟩,⟨19,1,false⟩],173,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block25 (.nil))
      16 146 0x3050200060601030504030005018e0100000200063801087c011df0b6b520ccf5e70201ffbb18970e0006140109fcaca10fa9b9ab020286b717be0e00054e010854011001010a4401070a010405060300053601030503030005300106001893fa891495d283020289e617af05030089000003050305070004050305040502230006010105040104050403000c0101000100
      (by decide) ⟨86, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block27 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨167,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      27 193 0x28c18db501afdaebe70201e0b013e20503008911cebbe4a705efbecc8d02239d07ea0503008971fc87ad02b0d8b98f020383c819fe05030089390006018b0101f6f9ddb101fddaa4bb0201d0c8139d0503008952d4e0c91bc6f5c346b2c4c10302e8a019a32600061b0106190157e1d18302fd9b99810201c5ef12fd0f00063601030100060c01061001050c01000100050401030507000405070004bed3e4b301bfc6cc91020187d211a005030089000004050000010500812600310101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block28 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨167,1,false⟩],173,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block27 (.nil))
      14 206 0x4050200085e0137e0d3d30197f7e1f10204ccf21cd90f000c410102b7a8a5fcf502a8aff49ce70222cb06ff050300890405070004050405070003050405060004054fe9baa91acde8e30203eeda1ba735000c340104050305000014baeec4e506e8fa96f7022bcd0898050300895fca90d701a59af69d0203dfd11b9528000c4801030503050700039d8f9ad903bbe0f0f30201fbb814ad0503008937e8c0bbb32ac280f9910227bd08880503008901fbc1c3b153eb96bb0203b2a71ae005030089000003054400170101000100
      (by decide) ⟨86, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block29 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨167,1,false⟩],169,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block28 (.nil))
      21 125 0x3b6a9badd03ce87d79f0216b505cc03be050300890405001800070601030504050700040500000bede0fb0101f1c518ff05040089000003050305070010898ac705add8ed0201fcc918ce2e0006140110b6b4eb05bce6f9020282b517f3050300891200090a0105280103050405020500200101050401040504000400
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block30 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨163,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      27 275 0x4f1c9d0d10986cbfe9b038299aa890301e5f114811500054e01ca808ab5db018dc7b0c8c901c3d19585c303248c07f7050300892dcbd4e90f999ca302038d8a1aa62800087701000000000bb1c4d29d0bd1d8c0df0bdcb4baf50301d5d713bb1900053901b4b9b9d501b6c8f8c73cedd2ed0302f18b19ca1300063e01075901badcc4c7099aa7c7ed0388e2c2cf0301cadd139a05030089010100811c0006190102a394d7ed6186f2cf0201bbe612e60f00051d0109210101cae8a58343cdb7810201a08412910f0005270105040103050700040507000d98a1bbf70e90ccccfd04daeeeeff03018afc11bb1d000616010490ddc0fb04d5c085a90201888211ab050300890000010100811a00310101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block31 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨163,1,true⟩],257,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      45 306 0x3050405020003050305040569eaa7a923a3b7e364dfdce10301cb8d158e050300890ff1bca505a5e9b70201c6e614fb30000501f50187a9fda72d8dff8d3cbeefef0301bed414f2050300891d98c1d919b599930201afe014c4240008019b0120f48de53d9cec9778f5f39d03019faa131100053c0110f2e2c116ccc18b020196d513de050300892699c4f77780fdfd5ce79dbf03018ddd13a824000659012fdac4a73584b58d020182c512ee050300894ba6aaa1018991b7cb019ddfe6d9030180a912e7050300892ae1b9fd0ea0bdff027ce012da050300890405030514d5e0a7b319a5f0fd911aeba199db0373be12ac53000617010305079da7e5e302b4b7f7a1026a8e11fa05030089030519e59feed11cc0b8e89b09c092f8890363a711d105030089010200813300570101000100
      (by decide) ⟨128, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_69Block32 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨163,1,false⟩],173,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block31 (.nil))
      26 199 0x1bccb5d112bdd9bb0201d4831adc0e000520010706010305040507000f9ac1a30fa7fde10201eec419b61400061801288cb99d2cb59cff0ee789d50301ec8819a61200084e010305070021bf8ffb0b9585a923ddd6e30301f08118f416000618011dbe958f09ea87854791d8d70301f4871898120006180135cde68311efa28129e7b7ab0301fff717c4050300890000030567afd4996c8ab4f348ebb3b10302a8a5179c2c0006140114de92b320c2ca91020292bc16dd05030089030504051600310101000100
      (by decide) ⟨86, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block33 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,2,false⟩,⟨19,1,false⟩,⟨163,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block32 (.cons fangRankNineRaisedNeitherAt11At13component_69Block30 (.nil)))
      19 399 0xcc6a3d9d90bb4dbb9b312a1bdca910318ce05e203c116000601a601040002000501bf010503a101062d012186e7cd971ecff1a1dd023ae508f4050300895dc4ccfd1f96eeff020586d91dc821000e02d00102b1b287ad02e9dcac8f021db906d4050300891300062f0139c89dd5a527bfa992b70236ec08e1050300890386f4ac970287d3d4dd0204dbac1d8623000c6b010ba3b6cda8f103e19299e2fb01a0b0ddf6a90323b8078a170008170149b7d7fea118bd9daa8b0220ec0780050300890405070004050305040502002db2efadbf3bf99c8f95022e8908aa0503008951e498b51ba1b2e70203faec1bd240000c460106b589d107b89ffb02029cbf14f605040089788eefa7c12884fab7eb0daca8e7f9032cd608a5050300890299ffd8cb02e8d9d4990203ebb41bc03a000c550103050305070004819793a504eb9aacb701ceb3b9bd030281ce14cd0503008901c084b8a8f701cc87a6d2fd01d088a0e0ff0328b908950503008964cdf09d01a6f1c0df0203bcfc1b8a050300890000030551001f010100040504000500
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block34 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨157,1,false⟩],211,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      27 316 0x2daebb4ef73cebca526c4e9b70301eed614b2050300891ffdf6fbe50199d6ebe7f77ade8681fd0325bd088a0503008902d9bb85d77393d79d02039ca01ae63f0008018d010000000005f2a2e4a309c2c5cee10adda6c7cb0301ddec13ea0503008916b6eceb0181f2def92ba69fd30302ff991a8830000c390106848196d909e2aea0b303a0e4e0910301d2bc13c9050300890183f3869101a9d599db38c788c90302ebc619dc2d00061c01061a0102b1aba4d303bf96faf10201c2fc13941000051e01092201048e88e3fd01afadcbff0201a69312bd10000527010504010305070004050700078ceab1890bdf9adac303f588f3c1030190a311e61d0006150157f48be503b392edb702018d9c11d50f00061b0107b9e996870c888e92ad0482da868f030187b711cd050300890000010400811f00310101000100
      (by decide) ⟨105, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block35 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨157,1,true⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 298 0x305030504052aa5c8b763eaafdd7781a7bf0301d2ef15c2050300891c91859b17efd1d90201ceb315ae0503008950a5c99972acc6f37dd9c6910301c5f915a40503008921e6c9a729bed5ed0201b6bc14f5520008018801030530decacf109fc3c502019cb6148e050300896bbee489018a9bdcc30194bada810301939213d7280006580110d3979905c6b2b3020187c4139c050300896f96d69f2587c7b50cad97e70301859d1395050300890a8bbf9315c7bdc1020181c21387050300890405030515b5afee8d1080d6d3af05aaf29be50377f312d85200061701030507b1cb97dd08d0d79d9f026e9512a605030089030511b6fddeef05e7d4caa501f7f1c3b703678d11fc050300890590a388f304f880c89102648911f005030089010200814600590101000100
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block36 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨157,1,false⟩],173,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block35 (.nil))
      27 221 0x16ece68f10c7d7f50201c6891b9c0e000520010706010305040507001db5989d13d69edf0201e2de19f414000618014b8cfa8336f9a9b112a8b8bb0301e7dd19e312000a4e0107004184c78553addad73acfffdd0301edd819b114000618013deb8d9155fef59b5e85c2c90301f5b218d31200061801628aa3bd439df0bf16b4d0950301fb9a17fd1200061f01030503050dc5fac3a70a87a583cd03ad8cabef0301fda217d41900082e0103050adbf28d0ff4a2af02029cfb1794050300890305040509f88fa31deaea810201f2eb16ab050300892a00330101000100
      (by decide) ⟨86, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block37 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨157,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block36 (.cons fangRankNineRaisedNeitherAt11At13component_69Block34 (.nil)))
      18 367 0x8ca9ee51490d1f70201bcd21bda0503008912000a390116b0b1cea91aaccca0e3023d84098a0f00053901c3f28fc301f1a8a0c102059fb51e8f0f000e02c50104050200062f0135f3aeb69b25c3f7ff890238f908f60f000501ba0191acb3a902e5e8c7e30204f2b31d0e000d028c010b8beddba7df0c988eddda9508a7b9feef970324e5079b170008190101a7ecb6f9ef01f192dae1b502228c0791050300890405070004050305000004edf8ee81179ac1efab022feb08bf0503008921f98e8b02968290d902048e9b1c9541000c4d0106dba6fbd39705bdfaf7dcbd021aed06b605030089030500000bf5c3e6ff45b4bae8d5019a81b1afc7032eb008b90503008902e7839cf577d6b4a70203fe981c8241000c530103050305070009aec4d69b06bfa1c78908f4cb978303028bba14ff050300892998edf6c90dddcfa7c304c9efe2c10329ff08a90503008901f9d8fca301d8cac4e10203cdfc1bcc05030089000003054f00210101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block38 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨149,1,false⟩],223,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      27 214 0x2c4bda1db028597d4c90201e9e114ae0503008911f59bbc8935e5b5b4830224da08880503008901ba8690e301c3aef6a1020393e21ae13700063701030502000633010305070001fde19fe154cb8acb0201dde3148b050300892c89b2b94dc59cd358d995b10302ff881ab429000e1c01249d83930c89d6b10202e2ed19ec0e00063001000100061001050c01000100050401030507000405070003aeb3bb9102cdb0fdfb0201988312a218000a1a0102c9c6cc9f02afeed7f502018eda128905030089000004050000010100811e00310101000100
      (by decide) ⟨111, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block39 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨149,1,false⟩],173,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block38 (.nil))
      16 270 0x3050405060500055f0102f5f8afd17cd2e59b020594841eb00f000d7601d591dbdf8703f4a8859e8d0226e207b30503008904050700040504050700031f00052301040501c296ee8340dcfa810204aabb1cf511000c34010405030500002bb8f9af970ebdd38fdd0230ef08d60503008922d182fd0190f2c6ff020499ca1ce128000c4a0103050305070005daf89307af98b107f5f8bb030299e815c60503008917dc8e80f11da0d0e6fb022ca008c5050300893dddebdb029fa3dac90203e6e31ca93e000c420102f4d8db87039df1b5ad0201fbbe14f7050300892efc81aced0fd480b9cf0227be08a50503008974ffd9af01acace3e50203b2b11bc105030089000003053e001d0101000100
      (by decide) ⟨86, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_69Block40 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨149,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block39 (.nil))
      27 161 0x405020006500106200102dad3b2fb01f8f3aca90205c3bb1ef61000083001060189010405000300070601030504050700040500001ad885eb1bea8d990201d5ef1aba18000a420107001ccee18d1d87a5af0201daf41a87100006140107c8fdf90cef90f30201e4a819a70e0006140111d7ce8505f2c4d70201eaa718ce0503008900000315000912010301000508010600040503050405020900320101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block41 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩],151,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block29 (.cons fangRankNineRaisedNeitherAt11At13component_69Block26 (.cons fangRankNineRaisedNeitherAt11At13component_69Block16 (.cons fangRankNineRaisedNeitherAt11At13component_69Block15 (.cons fangRankNineRaisedNeitherAt11At13component_69Block33 (.cons fangRankNineRaisedNeitherAt11At13component_69Block37 (.nil)))))))
      22 333 0x305040502000307000701b201030506005cc0aecccd1eeae4eeef43b1afd3c5031b8f05f90503008909f49087c703a6dad7ed0f83e39b8f0319c705f003c705030089360008700118ada7e121b3ffab0b91aab90301b2ed1c861200064801269e9ed5bd02ec81edc9ff021c8b06ff0503008914000634014dae81bcb5518dafb0e70189d5edc9cd0340e409980503008902d88ea0c772da8aed0205c8cd1ebe28000869010d01b0010901ac012a95ffcdb70e87aac4bd0214d705b403b80503008901c1d1f5c5ff028883caea850221b106ef0503008904050700040504050700030504050600040502e2c6939b7697b1890203ddc61aea4b000c410101a6badead02eafacdcf02028c8614a7050300891a95f0d8cf08dcd09dc5022a8b0886050300891bc285e5099681f70203cf801ad805030089000003053d000f01010504010405040300140101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block42 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨139,1,false⟩],229,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      29 245 0x5b9f997ff05a0ccb09508d08c8b870301eddd14e60503008916e9f9a70185a7c08d6ba4cbef03039ad01bab05030089030532000630010558018dbda79502e19af5870201dc9c14ae0503008929d4fd8d0df1d4af0202fcb11ae1210006200100010009220102f7beb39b02a1d58ac90201bbd513d11000074101070801040507000305070001f7bd889303ba8d84b102019fc112e31800061b0106e3bbf08106c0b2d4ab06b4daa0b9030198fc12db150007160184e386ff0181cbd7d502018d8212b20f000620010305030507000cd2cf83b3049bc58191068cbca09b037feb11e5050300890000010100812400350101000100
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block43 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨139,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block42 (.nil))
      17 426 0x588b0dbedd9099b91f9e4b306eac6ebc1b10329c707160005028101040507000305040507000405030504050200000026c0b7e2f71ffb9be0fd0236840983050300896bb59c9d02aec0eadf0204d2ad1df736000c4c0104a1a7cb06dca9f904f287830302b7be16d41200062e0169f6978c895da58fbe831f8cafea810334b108fd05030089018fcebee301b59cb0a10204c0a01de328000801a70106570103050700068bc798fac70283ed88a8ed021bbb06dd050300891900063c01019fd8b2adef7180ddb7a5019d9c8de2b7032fb708eb16000601810102c1fdfab8c501fd9789b097020489e61daa1200064c01084a0107dca4f908aef99308cabff103028dca15d5050300895fa3fa82f35f8fd4afd11fdac6e59b032aaa08cb2a0005310183a8edf10286babffb0203d1d21cbd0f000c4d0109a99cd2b5ef038ddef0e7a50216e306ad110006550100003befa0e8d70199eda0b89d769deaf2df0327ac08ad0503008909bdb7bd028dee9ebf0203b0e91bda05030089000003050000000002cfefe0b5f901f2c9fc86aed301c9daffb59df10314b606850503008903050756001e0101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block44 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨139,1,true⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 348 0x8eedac91ff5e9830201b0d715b00503008950b085ef75c1e4a50181f2aeb70301a69914f5250006590121918d9f2adf87b50201998a14b7050300895e8e8ac94f98afe31ab2e5a1030196bd14af0503008918bce3e518a3f597020192a514a036000601d301030512d68a868b15f7f0fcd907a7fafef3030187b613ee17000701a1010502f0ffc7bb03d8e2d7e9027cb713b910000670010beff9849903fad381b309e8baa8910374ba138c140005018501eebed8f501cfbfc8a70271841380050300890cd0f8848d15dbdabfaf18dfa5fde5036c9712e80503008906a6a7b2f70889f2d4fd02698c12cb0503008908bb988ba114ebafdb8b06f98ff3d903669512c65100061a0111c38a85d518afcaf2c711b1e7b3ed0361c312a51400062f0103c2e3aeff0196a18fd5025d9a128a0503008904051a8591a09d12bac9b1df19dacab3f50357ff11e60503008903050102008133005b0101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block45 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨139,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block44 (.nil))
      39 259 0xbddd2e538f690b747fea4fd0301b1c71bb212000a4e0107002db0919345e3beb14df4cdbb0301bfa51afd14000618014c8fdac736abbead4c85d58f0301cbed1a99120006180124a2eddb2ad988c92ceb91c30301d5db19be1200061f0103050305059ffe92e106d4befccb0c859496990301d98519931900080185010305040300051e010200030504050ecdfce510cfac97020292a417de1400084201040503050ef794ed11e8fdef0201e99016da05030089208eee9f58a7e8b56b85bbe70301dfca16cf050300891bbc8c8116c5f58b0201ce8d169d050300890305030503050f9dedb3ed0589f9e6cf0f8cdc95c50301baec15c1050300895d004b0101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block46 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨139,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block43 (.cons fangRankNineRaisedNeitherAt11At13component_69Block45 (.nil)))
      15 241 0x2c0ec94f707eb9ed2fd02ceb4f0ff036cb61de7140008018f0115af04fe0082060006370128fdc6d1a36fd8cbede10187a1cdcccb0344a209e215000552018ed5fc8102e4f6b5ab0205eef620b30f00061f010a5001038fe0a5b3029ea3ab91027ab21db90503008913000c6b012ce296ec8f1fd4b4fc850244f809d30503008902aec293a502efc592b70205f6ae208123000e6b0109f09d9301018bad1cf705040089000f000b0601070002000516010f4401040503050405020000000ba8ed908d158de8d7af0240a809bd0503008901a4ebcf8f01bca68b850205c3c21fba05030089000003053500110101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block47 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨139,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block46 (.nil))
      15 309 0x2b96b3fefd2d9fc4cdbf02258806ce0f000648017dca9ba595018bae96d2c7018ffa958cad0320cb06b8050300896eb2c2d7eb018a809ac8f92e8088edd3031ed106a905030089319998b8b732fab29bbd021cee069f4200060199010ceb9fe6c108ccd598cb0bc0dc9fd9031af7069103da1600085c011601d101030530821f9500820d988faf01c3d6e0e5020291de19e5170006270146eb98e517ceb2f70245a10a9c05030089018f8896d701b584f89d0205f9f221f221001273010888babcf102d893befb0243a9098b0503008903050700030555c015c0008203f5daf1d70683d7f29d04afba8c9f03029fc2198f3400062d013fe3f69e9d15a1a7b4df36a7cd8cf503468b09fa0503008970ebd4bf02b0a8a895020683812182050300890000000003053100110101050401040504000400
      (by decide) ⟨70, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_69Block48 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨137,1,false⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      30 127 0x3050200061c0116d2ccd71db4b09d020381f81afa0e00062f01000100061001050c01000100050401030507000405070001e3f2aafd4bfbb8ff0201a5ab138617000a1a0102fec69ef302b281999102019b9a12ec10000a1f0103050305070002d7c5e8e972c1f8a3020181da11f605030089000004051d00390101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block49 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨137,1,false⟩],183,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block48 (.nil))
      17 308 0x3050405060500051d0102c58980876cadd5ad0204db841e930f000b3701093d0130ea83bd8b10a3abe9d902359309850503008901b4e08cf902c6f9e5d30204c8d51dff23000c3d0103050305070004050800062f0135e591b4dd399b82c49f02309008f40f00053501e49da7ff0381b8eed5020491b51dc50f001235010193cbf9a92a82ecf1e3022af908d30f00053501978bc4c302e7ddcdc10203d8b81cd80f000c350104050305000005da9480952df2dbe0870227f508b50503008902f3dae1e70386cdaccd0203b7911bf429000c5c014ed3b0a7dedb69d191e6f4c90214dc068b050300890305070034f2aead01a297ddef0201f19914fa050300890ef09e9fef04fadfb5a50225ef08a60503008913a4e5c7c501f685c9d1970203a0cf1bc4050300890000030558001d0101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block50 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨137,1,false⟩],173,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 113 0x40500030006060105380107000405000019c6c6ff08c297d50201aefc1bcb14000a3601070015c8a5c907988cc30201b5b61b961000061c01081e0111cb8ce10ff5c3cb0201d2ac19d5050300890000031500091601030100050c01060003050405040503050405020d00300101000100
      (by decide) ⟨86, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block51 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨137,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block50 (.cons fangRankNineRaisedNeitherAt11At13component_69Block49 (.nil)))
      15 248 0x4050305070003054ac6198d008232fc8eb501d7cc92a7020297e219a71d0006280123df8cbf872af990f8ad0243b20a830503008963f1d4cd02abffd2ef0205e5a721a122000c5201087c0162c512a200827bebe5eb01f7b6def90202a3ac18eb15000629011384feb8b926c7a2ac930245a109eb0503008901bb82cef301c3d8b5d10205f9f120d223000d2c01050c010c2801299aa29f0dde8bb5020681b7209f0503008912000608010648010305040506000000040502b6aab6bd67b8e7bf0205cdec1fd705030089000003050000000001e2ccd2c0cb4bc49bc099022a9407dc0503008904050700040504050742001a0101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block52 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩],139,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block47 (.cons fangRankNineRaisedNeitherAt11At13component_69Block41 (.cons fangRankNineRaisedNeitherAt11At13component_69Block40 (.nil))))
      15 152 0x65e010305040300051a0107000eeac49714aec7bd020184f01dab0503008914000a42011f9fdeee832c92dfcc810246ef09ce0503008901af89d6a13aadf28b02068bc81ff222000642010a400103050405020500054201062e0109b388d8bd2692bd99bf0244a109b70503008912f5c79f018bd488b50205eeee1fa605030089000003052a000f01010504010405040300060101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block53 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨131,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 354 0xe91f394a30ae3d0b3990266c10ac60f00054501cda790f92a8f9faab332fac7b2f1035ea00abc0503008912e3c5848f0ced81f2cd0256e10a8e26000645011aacadacd732b993f48d25d2f3d9a7034ca309ed050300890ffab587c130c8aeb68b10988fbcd90347db09d60503008914939d88d50e8ceb9ba70243c809c73f00074801cb8fd9deef43dac8caa5023f8409b1050300890405040515e5c4bfcd7db3af9bef0234fa08f70503008901e3d1ccdfe303b1fdd3c09106dceee580bb0333ab08f1410006510101e8b3faf3f506afe9c1b0a705818fa1ffcd032ebe08e00503008905f4ca85f08101fc98d7a5ab54889d8cb90329be08c00503008906c9f59f92ed0298d1dfdbcf5dc5f59ec50326c808a205030089030508f9c588c5d706a6b3aabded08ddf4b2e1ef0324ca08940503008940d1ad84d35fb0dea0b169d0c3fefb032387088b04f5050300890186003d010105040104050400030506000800
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block54 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨127,1,false⟩],243,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 249 0x501eb01f98be3d701e9b7b19d0201cdb314c50503008928c999ff0dc388d50202e2e41aff210006280100010005040103050703000501b50104cbd7dabb01c3f2c8e941a698a30301b2ae13e4140006160101ea8bceef0396e8baa50201aeca13d21000061b010a9989cdf50b94b0afa70bbdbda58d0301a7b713c9150006150158cbfecb01c8f5da9902019aab139e0f0006210103050305070002d580c58f09bbf9f78507b99097d703018bf512ce1b0007300185c4b7a3049fa2c7e1020184a812bf0f00061a0102dbc0c6a505b8bab7b70af1b2d2bd037cba128d05030089000004050700010400810000010100812800390101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block55 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨127,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block54 (.nil))
      17 307 0x502a001093c0157ebb88bbb1da3e883e977889481a30333f509a00503008901fbfd968901d9abf8830204bb8d1ed728000e3c01063401019de485f08f6ec397d08524ebdd9ad7032eaa08fd15000501a101f2aeeda57bbaa4b70203fdd11de60e001001a20100000182ffea8cc301a68b88d9c174c9a09deb032b8808de0503008929f08de10193a7cacb0203d9db1cfe2b000c67011397d4fcfacd74f1d2d188ef26fb9bc5d8a50316ad06a91700067701070003f6bd9904b9ddc30202849815e105040089018eb9e1cc9901ad97b899b378c9f3f3910328ed08cf0503008902c983a49301f383a7b10203c1b61ccd05030089000044000c310165e1bd9901adea94b30201f18415a6050300893097aff125f5fbfb0203a0a91bff05030089030500000000030503050730001e0101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_69Block56 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,2,false⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨127,1,true⟩],367,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 358 0x8cbdbc98702eec998ad0fa8ff888f0301949c14e415000618010305028795a9f705d7a78dfd0201889814ac12000670010efc88aded14c3b2a4cf16b0c0a1c5037fba13fd1400052b0189f680f906f69a95d3027bdb13f00503008911a6ab82f115e2e3c0fb07a0f6c0a90376b313d70503008905d5a09de307ada5dfa102738313b9050300890cabacbe950cace1ca8714cbc683ad036fe913b35100061901609a8ed908dcaea4f30bb0b581d1036adf13911300062f0102f8c5ef8b03efa38fd902668112f50f0006018c010de4b9bbc104cc9393eb0abca6fbf90360a712cf1400061a010ae09ff2a70cd1ffa68d049baab7af035deb12c0050300890305098de5bb970694ab93dd0256fd1298050300890d8f83ae8f04afd6ba850afde1e8d70354ed12850503008907cec9dadb02c4edf3c90252e811fb0503008909ccdbcb9316dbf8eeb111aac08fbb0350eb11e905030089040503050102008178005b0101000100
      (by decide) ⟨183, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block57 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨127,1,false⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block56 (.nil))
      42 243 0x301000b0c010405040300050801020003050305040541c4e7a515eca2b707a48bbd030284d717f605030089219bfbf116e8abfb0201ff9417e02c0006310108c0dc94ab08b0b8f1b908ab82bb930301cdb817d5050300890000000024a0d79524c8ed870201e1c917a12b00063e01030548fab5d118a8e79b088dcd890301ccc016c0050300891b83d9bf0101c1b016ae0504008973bf87fb4ffc9da91ad489e30301b5f315f105030089030515c4bbeb2494b3f90201a7c615af050300895d90949d4ae1dedf18f5f4f50301a4d915a7050300892392baa91abaa0e30201a08e159805030089040503057c00510101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block58 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨127,1,false⟩],173,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block55 (.nil))
      11 225 0x1998a88933383adb1020291f119840f0006270117dcf090f117e0fc9afb0241fc09f60503008946959bdb17b1dec90205d5dc20f421000672010870016f84f593ed0795bddbf6cf09a2a5fe97c5032dbd0882160009190182dff6c5dd0296f9c68f9f022a9307f70503008904050717000539010405020000002fcd8debe321adc9f9a1023b9109b805030089029fd5a1c102eacbc1eb02058ac21fa829000c3c010305020006340106ef89bd9d37a6cda9df47b98ecdf50339ab09b20503008901ef8ad5bf02dab2d3950204f6da1f9305030089000003053000110101000100
      (by decide) ⟨86, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block59 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨127,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block58 (.cons fangRankNineRaisedNeitherAt11At13component_69Block57 (.nil)))
      25 321 0x30523ba1f9600820387a19cbd03a19de9bf03a9f28395030281a819e51d0006510117e88b8dff61c8c784d520c2ed81c70343f10a13000501ca01028be6afa70105eae421f305040d000a5001084e01348a1ee6008246fec8d179ccd89b02028ee519be140006280127d6debedb1cc3d1bfc90244ac0a8c0503008901fcacf1e9548efba30205efe521bf0503008926000608010601af0103054ad418c1008203055db912e9008203050405070002a692d7b70281f8f2bd027cc51ce7250006180132d1fdc910f0d4c31dee99c1030181d11c1100094e010305070023f69eaf24fad4e525a6e6f703018ca01c9c16000618014193ddb34ad7bf9118f2bfdb0301a0c51bb412000618013699cd972e8699dd2baab39f0301aed21ad41200061a0103050be9cfd520d692c744ada0ed0301b4ba1aa70503008918002f0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block60 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨127,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block59 (.nil))
      19 362 0x51efdcd53fb395c7399efded0332ed07b003e8050300890405040010b78dc58d16ada0b0af18a9fbfee50370990afa2f000a02840101a1b8bcdf01d6dadef50201c78b1c91100006280106f381f0b51bb89efae7023df50b930503008955d7bcc702a7a1caed0205a98924fd22001454014ceadce519ce9ef703f29bf4fd0301cd8b1bf71300062d0131a995a7b710b8b1e2bd51ff8acbbf033ebd0b8805030089028cd2e9dd59c6a39f0205afa924db27001401bd0101d6fed9bb019f8dcde90201ead91afd100006290103d9eed5a90ef2e8b1e30241cd0ad80503008901f7f7a8c302ddac99c10205d1d923ba23000a700109018401e8b1e5a509899bc8b70249d709c00503008903050715000652018201a7bcf68337e9d28102a6f6ebab0301feea1aa41500062d0144c087adc142818af9eb4196e1bdf90341e70ab5050300895f93cccb02aab5d0990205d3f022c50503008900000000030531001b0101050401040504000400
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block61 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩],127,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block10 (.cons fangRankNineRaisedNeitherAt11At13component_69Block9 (.nil)))
      23 262 0xb85bbfa8fb903d793fe85930201f701b801a4019a15000601f90101e801ac008203070005400101d201a7040006340108cda9f3e901a0ec8591a30225a506cb100005018e01d0b59511abc8a70203e4e217e00d00063901030501a9019f0082040507000305070002d79aa3e19f02a4d898c0b5021e960699050300891189faf305d8d3d1020388aa16ad330006280113f0e5b3a102f8df82918b021caf068a0503008908f1ef8d22c7bcef0202f0ea15f7050300890000040507002d80caa3830f8098e1810218f805f303ce0503008904050744001c0101072301049eaeeed3bad10482a2c8fb839b0203f3028701d3050300890305061c00060101090401030504000400
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block62 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩],105,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block61 (.cons fangRankNineRaisedNeitherAt11At13component_69Block60 (.cons fangRankNineRaisedNeitherAt11At13component_69Block53 (.cons fangRankNineRaisedNeitherAt11At13component_69Block52 (.cons fangRankNineRaisedNeitherAt11At13component_69Block51 (.nil))))))
      24 193 0xe41010ceefab391dbab15889ccbbebbf90201cf01a2018f0503008919000728010501ae0102000200080e0106060103050603000501940103050600030504050200030b0005018a0101d4f1adc3019ef9e4810201f4a61af210000629011591eba6c10785f98ceb0241990ad40503008902ffaea7cb028591d3990205cd9323ac23000e2f0106250123d31fb2008204050000040501b78ec4953d84ec870205f5a922910503008900000000030525000d01010504010405040300180101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block63 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨101,2,true⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 330 0x2480f9b5349cbb97020b83cb2ab20e00056d0188f686cb9761968a959d02668a0bc50f0005028f01d7e696cb07d0ac8db9020aaf8829ce0f000602b60163cce5e72199cccd0209e2ad298d050300891200086f0173cce5c5e501a0b9cac7b702498a0acd1000063c015ed9e589f35eb4c9cbd10242960a0e000501ca0101c0efe7b1a740a5a2bb8d023b870a9205030089599af0aabb1ddea5b8e90236f209ee23000615011f80d0e8c10aaaf0a2eb02348a09de05030089030504050305030504051d001201012201990107c38abe850ba797cb9702098ec428b1050300890bfee2ed9b03ffcbcf890208dafc27da050300890a84bf989d07df9f8dff020894f627be05030089099582e69f038780f7b50207d3fa26b805030089028c8e84a159afac8b0207b68d269e0503008905e6edb0ed0adde39c8f020799ba25ec050300897700210101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_69Block64 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨101,2,true⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      45 380 0x8dfd784ef06ebfcebbd020191fb0d8f1000064601098dff9c9f0384d589b50db69ee68f030180a90ce40503008923aaa2e2a125c5ba9eeb26a3ecddd90378d20cc52d00054001dd8c9be509dac2eab70271d50cb20e0006480140a2ccaccf15b699b9c5026a860c960f0005500105040501a3ffddcdbd7d86bff8bf02598b0bcb0503008902d08f8c8a83049adfd2c1a10388f7edb4db0356af0bc32e0006530101dfa9c480a50482acadfab70387b3b0a5fd034e9b0bad0503008904c69acce4f101c288eef6fb02a9ebb9b6c90345e50b833200051b01a694d88add018cdc9dae9f049bcceefbb50340ef0adc1600071d01c2b882d0d704e5afaeedfd03c9b3bbf8ef033dc60aca1600061601028089ceccad55adefc48f0239810aae1000061801040501a885f2dda33881fbc9e10230cb09fe0503008903050305040503c4ddb1c89705fab0afcebd01fe908fefbf032a9809cf050300892193b3e8e30b86bbf8a119d6f0f0ab0329a509c705ed050300895100570101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block65 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨97,1,false⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      33 128 0x301000706010579010a040105690101a4efd3b3028bd4e8910201c5cc14e910000a19017d96e2bd0196afeebf0201b9be14cd0f000a1e010305030507000dedbde704cf94cd02019b8113cb1400051801051c015de3eaed1fa1a3cf020189f11386050300890000030507000405071b000706010104008104003d0101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block66 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨97,1,false⟩],179,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block65 (.nil))
      21 182 0x1a69be3fef501f88188f2e70232b108b81100070195010c01b3010901a70103050703000b20010ff489ad010497ad1dda0a0006200107080109200108d8d3b90103ddde1cec0504008900001000085b01061c010305138eefaf06afcfe50203bc881c8805030089000016000637010bc2c0f3fcd51c81a6eccec70218e106d4050300891500082401000023a2f49d2fd5fcdf0203a5a61bd80503008904050000000004050305070003050405072500260101000100
      (by decide) ⟨89, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block67 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨97,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block66 (.nil))
      17 148 0x2a5a19af961e0b3d3020693b120cf0f000c390101aebf82c2b501ee8dce9aa70236c608dd1100071c010579011ffcf1bdf10ad4a5e9fb0205c58f1fbe0503008914000830010ed6db80f104f29eaafb02058f871eb7050300891400050a010f14010604010700040300050a01060601030507000305070017869bc707d7b3ed0201facf14a90503008904051c001f0101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block68 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨97,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block67 (.nil))
      16 286 0x1ab96efbb3987cfe90201f6e11bd50f000a01a501179a9ae1e507de88f5f70205a6c921b910001101a5010501cd0112de9089a513bbeaf2b702039b9b16f110000e01a50102cfded8cd6ff4f2ef020bfab42c920f00062d0120c485d101e18a939b0207b1c522d90503008901ee9eadfaad02d7edfe868f020987e1ee03b2e527000c01b00101afcc85c579a2e497020286eb1b930f00061a0103050305149bd7c3db10c5af9ac902058dcc20e9050300891800080801050101052e01118ec9d99b0cc8c7a989020382cc16ba1000085501040500000305060008060104050800040503050809000f3a01028b81e0d102af9edc9b0206d89921b605030089028dddacaf9359f4b9bab10208c2a8d203aadb050300892b000f0101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block69 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨97,2,false⟩,⟨127,1,false⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      30 161 0x30504050305000959014201ab215f3c3b294501b42424010c0f00070101062b01048f0200052b010d4301090100057c0102f1020300050a01f0040200000000030502d30401000e0008060105120104050303000b0c0104010009060103050305080001f7020101476c5352046b080501f10203000001e702112c01ec242b493619181008010c0501e5027a5706373e7b171a080501e302053c00390101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block70 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨97,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block68 (.nil))
      12 229 0x1ae88b9917dc3d7eb020ccfee29cb0503008913000801da0149c7f8b962a9ff83020bb09527e20e000c01b601019aa5a3ad68fed08f0201bfe21db30f00063601030511bec7d10104f5a123c505040e000824010501010501850108f1a3f2b308e8f5b8910203fc8e18a810000849010405000003053cd2efcb02c6a28d99020ee3812ef51500062c015bc496a11ec1b28b020aa7d027980503008902b3e3ac83eb02d0f4defbf9020b99849203ce8a050300892a00082d010186e79ef1018497fcab0208ed9d24c805030089140006040107000405030507000305070b00100101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block71 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨97,1,false⟩],351,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      43 294 0x3050405020000000405070002c88583c76dacabed07fdf7a2cf030184e413d520000701ce010501da9796b748dd87bd027a8013a00f00066f010a90f7e5ad03b0a7f78f09b9f6b7c503729612f405030089029b8eecf90291e5d3f3026eea12e8050300890acccdc8910c8e94a69b0cced6c5c9036a8812d1050300894f96d4a301d5eccba102678512b40503008905d7a7bbd50adcc3cb870cb3ccfaed03649612ae6900061a010687adc99906c7c8b39306dcfc8191035fcf128e1400074901cce7a6cb03d0cdb199025bb111f305030089040504ec84d4a106b3f6dfeb0bdbe7a7b90356a311d02800061a0103a7b3fae705fab5c1cd06ebb683ef03548811c1050300890305019b90f7d733dafd9d024df5119b05030089010400813000530101000100
      (by decide) ⟨175, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_69Block72 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨97,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block71 (.nil))
      23 366 0x28baeae8503cdadb4f7048e82b79d0301d2ff16d21500060280017c8d9e9d75aadf9f7389f4f5030393ae1de012000c7f01040502004bb8dcc932eae28302038ae71dc512000a350107d1ceb9eb02c5efbdf903e8f28f930301db9b16b30503008914e4e1f354c4b9d169e4ac9b0302fad21db82b000a2c010190a8ee9501b3a9d6e70201ca8916810503008939f6dbcd2e8babaf0202dd851cf722000a3f010305030503050700038990cdf107cbf5b5bb098cecada90301b79915a61d00055f01f1b8f3e950bdd1a301c6b7c8e10302bcb71bff050300890305000000007ea5fdbd2a8cd4bf0201ad9d152a00057c0129998af52ad9a3e70202ab9c1be80e000834010587deecfb0594b9f0e90598d89ce30301a2fa14db0503008901f5b5c9c351e798c11ba2b2eb030299bb1b9c2c000836010405070002e8eb9eab78a3dfb90201968c149d1300061b010a96e3e0fd0786f3969f0681cdd2d5030193c514950503008919002b0101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block73 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨97,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block72 (.nil))
      21 295 0x4b0aaa1d70692d1b39d04b2928fdf0301bd8f199e1500085e01189deeff3dd1bed54a8daec70304dca0219512000e01b70138bb88a7fdd301bc81d0ccacf101e7eebe8391fb031da2079e1900095a019c9fc4d501b48ac1c705a3fa92ad0301c28918f31400061a01040522e9c88d0bcdedaf39b6e8e50304ccb620dd050300891800085b0109c2eeb5b8bb0396a4e792e95a96b5dff0e3031acf078617000555010b5b01030518afd8f2ad29cccdd68f0231c609d405030089168883f5ef01d3c688bfa50204a18b208405030089000000002e00063f0111fe8fdbe3cb25e2dae4e0d90217d806e80503008915000a3201040503050405020030848fe127c1b58b0203d0c01ef20503008903050000001f000906010305070003050405070900260101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block74 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,2,false⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨97,1,true⟩],469,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 354 0x3a8beb58905f1ccb7830271f114e80f00054201c699a29108e7c2cadb02f7ebc3c9036f8d14d20503008931c896c50583f6b497026cb714c70503008910aff1e78d14b3b98caf15dfa698e50369eb14b23d00064d01030504051488bfe507f180caf70abad3a3fd035df213f50503008901ac81e48308c68ae7c102ecd8f7eb0359e213cb0503008908ccf9eabd0b879ac4bf148897ae9503579813bd05030089040501bfeaddcd068f94f7ef0252f713995c000619010305030508dff7cfa508e391acb7024ca812e61300062d01088a98e28102d8ddcbab0249e512ce0503008915f5c5f6ef10a6d9a4e505b7c8b6f70348e912ca2700065c0106fef1cfcb14d79e809906f2b4d5b303469e12b30503008902aaeaf0ff63cea5d50245c712ab050300890c8cbdc1c50da68dce970dd9a8a7dd03448212a7050300890b80fab0a116c7b9ec8b1ab4a4aad90341d712910503008903050405025f00580101000100
      (by decide) ⟨234, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block75 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨97,1,true⟩],331,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block74 (.nil))
      47 337 0x3054dec108a008203050bf887e70101dbaf18ba050400891399f2e306b3a6a123cde7bb0301d7d218b105030089179a9c971ea798bd0201d1d1189f3c000601db01030510a7cfb39905b7efe6b30ce7e59a910301c28817e317000701a8010503d7b7cea9019d92c4e30201b2a817a311000675010ee7c2e2f304f7ebcbd10dc59bc89b0301a6f016ee050300890181eecea702abcdbfcd0201a1fd16e02900054601e0cac5ef07b0b9b9e502bae8bdf703019b8216c31400055e01faea91bd03dfb3dbbf020196cd16a0050300891299d7dfcb0688c7f5990ed1a2d7b3030192b4169a2800061b0111ead5c3870cb786ceed0492acefcf03018be115f21500062d010386e5e8950182a1f887020185c715d20503008904054da7d99f19e2c8b508cbc2e7037e8c15a72700061a010789c8f9f9109cf9d0d313a3b4c2f1037aee15960503008903051a005b0101000100
      (by decide) ⟨165, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block76 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨97,1,false⟩],173,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block73 (.nil))
      17 267 0x4050000030543bae1c531a282d745fdc59d0304a4a425d3180010710104f5e5d6bc8306f4859cd1e107c8e589aeab033bc60996170008180135a59aa0b30184d0fdc2810237980989050300890405070001a9d3dbf701e3f8a3fd020199df1ba22800061a0103052fd2949f45b8a0b531f6c2a70304c8fd23eb1400100196011a99f691fb08ddfcdba9022f8808c1050300890305070003050305070005d5b8eaef03fdcdf9a501a9efa8b70301a6fe1adb3200083a0136f8aedd2d8bf1df0204cac1238d050410000e3e0106cbc8e3b3029998a1915dddb5db0301b3ec19f81400061a01040533f187fb46ed9ca94d96cde30304d0e9228c050300890000000003051e001b0101000100
      (by decide) ⟨86, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block77 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨97,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block76 (.cons fangRankNineRaisedNeitherAt11At13component_69Block75 (.nil)))
      31 152 0x3054fda15ce008204052cfde1eb44c6e4f931d0d9930303fc9c26e51e001030010624015ec811fd008203052595e3f741f9bafd15fde8ff03048bd726a9050300890000000003052400084a0104050000000006000626010405030524e11bae0082030529941b95008203052b8a1b890082030534cf1acd008203050305030543b513ca00820305469f12d1008236003b0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block78 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨97,1,false⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block77 (.nil))
      17 183 0x15b2d0b8df0790f092f51d9487c6a7030390d62bf9050300891d00073001056f01249008d300820305070900051d0104c48ef1d914e18a97f30202d4c22aa810001429014e88ddf9831a82f4d38125fbb6a0ab0302ecf32a80150017630182030526b107d70082040502000d000c43010deabce4ab04ce94a1b90260bc0af005030089030507000000030538b21e8800823bab9cd53efa92876baaecad0303dda327c305030089000003053b001d0101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block79 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨17,4,true⟩,⟨19,1,false⟩,⟨97,1,false⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 381 0x3051b9604bc00821dcca0e729baf88d0206968f1cb716000657010305049401da008203050700030503af01d212000701b701ba84c7a5f701e1d0c0aafd0230e907c405030089018abd82f9a90dcbbbb8fbe30221b3069e05030089029ec1808b5fc0aad90204fad91b9738000a6a01029f01c50400066a0104050305070001dfcfb3eb8102dbc5b79bab0227c1078b0503008917ab8ded17c9e5ef020481d519c92900062d0101ef86a2ccbf02eb86dbfa9502259206fb05030089040503b49c92b30191b486910203e2f4198c27000801a501030501c501b800820405070002c5cadbfd01db8e9cdf0220d306e003f91d00051201cda3dd24bba3df0203a8bf18ae050300890ef4a5a324c8a4a1020395dd17f90503008922b0edd51ba185e70202fc9e17e80503008911b9868715ceb8cd0202e4cc1798050300892e9ee9b91f9b84b30202d9de1788050300891c9ca98509b48dd70202cfa816ea05030089219dc2adbf23e1ae89950202b98816db050300897f00350101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_69Block80 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨97,1,false⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block78 (.cons fangRankNineRaisedNeitherAt11At13component_69Block70 (.cons fangRankNineRaisedNeitherAt11At13component_69Block69 (.nil))))
      19 185 0x3052db309ec008203acfbdac1018efec8eb0213c3b435f81a00095e01082a010554010201000604010c1c0106390182040502000500080a01040502000604010701000548010305030505f99c8e8f01fddeda850204c0c62597050300891800080801061e01040504050a9f84bbcf03b581bec502048fe419b814000a360103050000000002b5959999678788b3020e85ff2af20503008901b2db82d1e73bc980f0cd020df7f9a303e3b60503008930001d0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block81 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩],99,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block62 (.cons fangRankNineRaisedNeitherAt11At13component_69Block63 (.cons fangRankNineRaisedNeitherAt11At13component_69Block64 (.nil))))
      24 368 0x1d680a6b0b107d3cdeafddb068cd692e0d9030bab038a01fb1900051501f3fee6afa901d1aaa28fe3021fe905941000053f01091f0106a98686f5ad0781d2e78987021af404ef110008019a010405030507001cb6aef109bce4fb17a2ab810301c5b20e9b0503008904fee7ad0bdbfcbb03f3fee90301b6fd0dff0503008901bc8ab30ac5ddbd03c1f4bf0301acb90dd70503008919b381d4a91ebb888f830a93d8858103019ec80dca5d001001810165c2a1bf4a87c8c50210fba72f91050300890ecac2a596d7d90bbf99c098ddb3020fae048725000601990107004cbf8eb919bfda93020ee8fc2db1050300892df0bac337c1d0f1020dd0982d870503008945c2f4ed67ceccaf020cc5ca2bc20503008960c8f18770d0cb8d020bf3e22b9d050300894a002101010608010735010305060003050782ea81c7a9f302abce80c2b8d102029e01b0019505030089030504050200032600050c01020100050801040504000405060700060101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block82 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨89,2,true⟩],173,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      36 164 0x86e0179d8ae8ccd28c88faeef025e8f0c840f00063c0124bdeca3ab6df1d3d4b902559d0bed050300892896adb4ff0db28f91d5024c870bc10503008973bb989cb30193f8c2bc910246d80b9936000615013dfdd8d3a914d4c89be30243880b8605030089130008060104010005020103050d8fd9b8d904aff392f3022dfc0a8505030089040503f79f84ad0b8ad3af8f022b9409f80682050300892c00450101000100
      (by decide) ⟨86, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block83 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨89,2,true⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      45 400 0x5a2d499c915e59ec8a307a1dfc2e103019baf0e9e1500057901d2a48bad04a6c9edaf020192b10e880f0006490167cbecb1b70185dccfdbdd020188c90de811000568010504055ee2c8f9851fcbc2fdd70272dd0d931200051b01bfcbd192eb03e0fdb2dd9902c69bf28ac3036f9e0d8a160006500101f9d6bbe3ad539ce9a18f01c6e1e0ffc50364dc0cf1050300890298c7b19f995dc2bb8ab301d4bab5dfb10359f10cc10503008904b9a5fddea501bde1ff9fb73fa0d58abd0353c60c964a00074b018b8adc8dff0183d8f484d52bf2fc81c7034fa10c81150006160142d19eabf5019f83dde3a70249b60be11000061901040501cbce87808b01d6f9ba91b9023ec90bab130005340105030504050597eb99878f03cafffbecb50198fffecee70336aa0af5050300891dfb9dbca309feb4bee10235970aeb0503008903e38aa1c0c101a183b5eaeb049bb0b2b4b90333800ae705030089019fd9b8bedf359de894f5022f820acf0503008914d1d6acfb298adcaee92ff38984e3032ca50aaf06af050300897c00570101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block84 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨89,2,true⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block82 (.cons fangRankNineRaisedNeitherAt11At13component_69Block83 (.nil)))
      34 442 0x30513ac108f008203051ab20fef0082030523990dc60082030526960cb600820305319808ff00820305188df689f711d7f4a2c505f2d1b6970301a5a10ec03f001a0382014bf283e738c8f3bd0215eca635bf0503008957f2e6f33cc994c10214a09834d60503008935f5a29150c29abb02138aff3331000502a20136bee0cb50dad9f90211c69f33910503008949c089d537e2f5b7021093de31b105030089519ced8f1b89cf85020faab03131000575014cf6c5cd5897fbcf020e99f4308e0503008932d8cd81af6184a3d4e5020183bb0d8c2200054f01a38ae1e36183cba1020dad862f9c0e000601c7013e9acabf34818b85020ccaa12ed30503008905d299a6ed08dcaee08f020bdea72dea2200053c01ddedf6f3088af5d091020b9bf42d870f00053c0194d395c50492849bb7020ac1d92ce70f00053b0189f5bbd708eef891dd0209ee832bcf05030089039995c5c90188b1ecc30209c7cb2bb22300053b01fcedf2d57ef9fbc70209a2d92af90503008906d49fe8cf029c8acdc50208d3fa2ade0503008907dec3a69302ca96b7b10207dcdb29c00503008902edf3cbd704afe4adbd0207978328af050300894e00410101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block85 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩],91,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block81 (.cons fangRankNineRaisedNeitherAt11At13component_69Block80 (.cons fangRankNineRaisedNeitherAt11At13component_69Block79 (.nil))))
      33 164 0x1d5ecaad2e4d904e9b9beaebcf30204af01f001b305030089030508d302a20082210006180108a8029a00820407000906010401000706010305070003050da208c80a00061a0111ab07eb0082030511f907b90082030514cf068800820305030515f705ad00820305169304fa0082030517a704de008203050898a3eceb02ddb6cef974bcefd30326cb07ac0496050300894b0035010109040104050400000000000800
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block86 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨83,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 207 0x40546d0c68156f89dab0202aefe1cde10000a310101aed797af3a9d87e50201acb715e70503008901fee2d7d754f69d9d01dbcbbadf0302a9ea1cd427000a1a0104051cebb6fb29ede4e90202a1c41cbf1000082a010000030504050005280104050200029f97f3d55fdda6c701e983d4ed03028c851bf9050300890305001f00070601030503050700040503050000030507000e85c291871cbcb08ead0201e6bd1aef20000a1a0148efbffe9349a79a93b10201d68e1abc05030089000004050000010100811e00330101000100
      (by decide) ⟨169, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block87 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨83,1,false⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block86 (.nil))
      25 229 0x506010d01fb0172bed9c701faef94ed02748218bd0e00064a016acca1ef23c48ba557e7d8f70303d7b320951200104c0134f4b6b10103cdb31ff805040c0008320113b0c8e901dfe0dea30276fa189b050300890000018ba6abc17c84fceb01c4c7b0f90303bac11fe92800091e01057901060043d9b1ff4c8fffd5020397f51fa310000c5501065301029bcc9aab02cee484b90201d68c17830503008901fb9489f301ffa9dbd10280dbcc9b0302f1e61ea129000a1a01040527e2b9b70da0e8bd0202ddd81e8905030089030500000000030503050700030504050725002e0101000100
      (by decide) ⟨129, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_69Block88 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨83,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block87 (.nil))
      23 241 0x3050305070500061f01825eb1c5cd568ecfef53add3a50303f6b425fa13000e260127af1c84008218df80d97c8e80f363a6c0d103048daf2417000f26013dab189b00822eece4850fcef6d742b59a9d030497fa23ed18000f3501c104d7030008350146aa14bf008201818cadff01a8ddd1d501b5f8ddc7030489f523b0050300891f00083001030519af04c3008203090005430153e210c600821aa8bed534bf97c70203bab722d014000e410104050305070028d1efa4d3d10dc5fab6f19b0218f60789050300890405070003050405060044f082db45fae0c90203c2b121b205030089000003053b00290101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block89 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨83,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block88 (.nil))
      21 177 0x30513c20be000820305070b00051b01148cbaaed71092b1a89d0202c5862add10001222011696ea8de907b2a3afa30202ef9c29f70503008914000d01880105400102010005740108240104050203000519011dc494a719d8ddcd0203a0d828da0e000c2e0103051afc07a3008204050700040504050700000023cdeae51dade8f70203e3f226de0503008926000a20011ea9e9e49b0a8df8cc890202dfb526c505030089000003051800250101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block90 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨83,1,false⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block89 (.nil))
      23 102 0x5bafafdb1ebabac90211e6d73aa7050300890000000018000d18010604010c1801053b0102000200080a01040502000604010700030503b88a6dab008203050d000c3c010e1001040503050000000700151e010305040506000405060900140101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block91 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨83,1,false⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block90 (.nil))
      19 119 0x532019a03f100820500057c0108340105720107d2038400820600060c01040100090c010401000706010305070300050601020100064801100101113c0100004aa6afb3388582810211b98c42960503008900000017000504010405070000000305040506000405060f000c0101050401040504000400
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block92 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 268 0x40504050487c4ccdf01ad96eef50202d3ec16ef1400061e0104050200064901019fd29dd903dda885f3020c90fb30f11000062d0101e2b0c5b74bbaecbd0204fbd51f0e00057a0101e8dbe087f701d28d99b7fd0207bebc8803b2c40503008918000628010301000501b601067201138c86d8e906aed7c8a30202b3dd16c210000e1e0114d4fba18515afb995d7020292ce15ef10000c1e01040509fb9bc6c112cfe5eceb0201ffa015a312000c36012ce2c3b19f3b8fb4dbf502038ba61acb1000053401053a0115c6c090b30f858c98910201f29514ff050300890405160006270160d39aa7209bde8d0202e7c019f4050300890305070003050405070004050305072100200101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block93 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],349,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      44 187 0x2198efb501e5d687e7020199a514c705030089000004050700030507000192c4c7cf0296d982c5020189fa14862d000643010655014bb3c0850195b6e6d70276d013a30e000614014fd1b4e9019acb90a3026e9912ff050300890405019bc589ed02bbb6b0cf02688912dc230006140136cbf6910199de80db0263ac12ba0e00082d01030520ddb8b902a8fcd0930259d111fb100006150102e1c4c6ef0397d482a50257ab11ec0503008903050405010400811b00550101000100
      (by decide) ⟨174, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block94 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],253,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block93 (.nil))
      29 201 0x4050403000f0601066a0116c19dfd5ea995ff0201caa6178a0e0006340134f7c2a311d2c0e10202e2cc1bf3050310000e300101e1d8c4d301a3f68ef10201c9cd16ea0503008900002d91e2af0102ccee1bcd050422000a3a0104050700030503050305070001bad185c90282aad4c30201beaa15db0503008906f080d71ae7a59d020296961a9f0503008904050000003700052c0152d58ba31bc783e10201a9a6158e05030089349e99bf0101f7b819c30504008900000000030507000405072b00360101000100
      (by decide) ⟨126, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block95 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block94 (.nil))
      19 260 0x30502000501c001b8ee8ab77c8a93bd020194861b9d0e000836010f87b2a90ba1f8e3020483cd20f50503008912000c3b010189e1959b01b2aad7890201a5b81ab8100008390106e9b7d29916fbb5dbb302288b08ee0f000d390107310178a5fadf6e86e8f50201b0e519dc0e0008520107db8bd9c502c983f3970228ee08cf0f00052301050801084b010be6e1b7fbbb03f7cb92d3e9021eb407b01100084b0101cad4b3ad01d39ae98f0201b7d519b01000061601030512ddc8f30cbed5d1020485a51ed7050300890000040500000000148daca98ea330a2e9f2f4e1021bd30797050300890332000506010405070003050005060104050305070500220101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_69Block96 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block92 (.cons fangRankNineRaisedNeitherAt11At13component_69Block95 (.nil)))
      18 194 0x6aaee0870190fdcefd0207c6e524920f000c01a0010191f5b9fbdb7a8af0dcc90242fd09d610000801840149aac69c9b01b5d5eec889023def09ad10000a0188010a0190013ca18281018da0f3ab02018a811bd3050300890000030517eed8d6db07fa9dc7c90227db09a22600054e0107080104050200145f0107c4c59cbf1c9bf1aed50206e6d922f205030089140008300127b8bea2bf1af3e29ff50206a4a821dc0503008914000a0a0106040107000305040507000405070b00140101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block97 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block96 (.nil))
      16 279 0x1480f6fd1cc3e8ff020394b527b10503008914000c01c10103e6fcbbbd01a2a9bebf0203b8c71af910001301c101ff94ffeb03b1e2e7f90216a2f439cd0f00062d0101d7b4c4af019f9fc6e5020cd4a62bb60503008901feb5abbf8554e78ebfd7020ddfc5f3048083050329000a01b5014faffaff1abad3d5020aefb728c10503008912000504010d0a010405020006040107000305369b1e89008210e1cd9512b291870203bee424af050300891c00062401061c0103050bd9dee5d503f39fccc70203ca9b18f10503140006430104050200063d01030502938b839303c29b8eb10210f98d359905030089000057f5f8d501089ba42584050400897281c2e49f010abadfa303d8ea050400893700170101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block98 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨79,1,false⟩],369,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 254 0x50601071c0147e2f4d15df0bc9b020282df1c850e000a0192010501e801b8ddbef5ab0181c6b4e4b901b390d19c930301f2931bc517000818013dbabba9bf14be93e3950201eb861bb31000081e0109f9d5b887018faeb0adad75e7da878f0301e0f91b91160008180115f8bdaa8507a894b8d70201dac51ae71000081e014aa1dbc2c360e9e7f3c101b0b5e08beb0301d4ba1adf0503008903051c00061f0174f18eaddf718acdd1f525d8ef9ba70301cae61aaf15000a39012ef2d3ae9d4297d5c4df0201c1e71a891000061f01040507006ee4eea2b724f6fa8bbd0ca7d3aebf0301b6fd19d5050300890000030507000105008127003b0101000100
      (by decide) ⟨184, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block99 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,2,false⟩,⟨79,1,true⟩],375,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 332 0x305038b80ebf90183d5ced3020195e615ab1200067101598ea8e303d0ddeaa1019af4ce8b03018c9814fa14000557019ed2d99703af9391dd0201888a14ed0503008907b5d59e9f09bcecabb50a94c9afe70301829e14d20503008901b09fe1cd3adff5ef027ec2143900057a010ac7f9d7bb078ff4e1e905fd9de5a3037b8014ac1400061a010aa9a899b703b8b888bd04ed98bbbf0375b414881400062f0102cdbde9a503b2d9d0b702709a13eb0f0006018801068beca1cf05f8c7d6c505f290e8970369f713c41400061901078fe7e9c902aff7f8c365a7fdc103679c13b30503008903053182ced910abc4f3025fd6138a2600054201a69292e101b7b0dbcb04d2c3e199035dab12f5050300892eeadfd501c2efa6c7025b8b12ec05030089058dfeb29d0a9f84a8df07d7c3eef50358f512d8050300894100060401030504050205005a0101000100
      (by decide) ⟨187, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block100 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],295,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block98 (.cons fangRankNineRaisedNeitherAt11At13component_69Block99 (.nil)))
      24 316 0x30503050305070006dfe688c1bf04f4bbc2e595025e9817cd0503008900001a81dba701b4a3cc8d0191f2daef030384c31f8233000e540102001ab1899b42dcee890202efb31ee910000b3601c39496b50481a390e70495fdb9cd0301c88a16f9050300890187fc90ad2da9b08f69ea9d850302d9cc1e952b001001930150fcccc50298c9dc970201b8a516b50503008912eae1bd45d6a6bf0202bea91dba21000a36010796d0b6b305b0e2f49107e2dbeadb0301b59416ad050300897e83a1fb2a818ba901cda4b4e30302b8f51db02c000a2c0102a1a7f3e702e2b2bacd0201b08e169c050300895f999a8f1fddde850202b0991d9a22000a240103050405070008ba90eee902e8dafaa3789ea8e10301a38415e61a000c1f01018dabe0c12f8ecaeb0fda98f9030299ce1cd205030089030519002b0101000100
      (by decide) ⟨147, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block101 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block100 (.nil))
      24 237 0x305169005be0600082a011fe31b80008218b7e3eb0103ded023bf050412000c3a0115d5059d00820600063401159d04f90082060006340136ff18d500820f9fdcaf348ad3e50203e8cc229d14000b3b010906010305070300057d010700030549b9118d0082019e9394f301ccd386d1019097acdb0303ebe220fc1f000822010620014cb8109900823bbbf487479982ad0203e4e220de050300891800082e014ded0fe4008204053fd6c5defd769de194ff0188b5bfd1d5030388c820cf05030089000000002600061e010305040502001fbbca8325a2a5c10203acc820870503008903051a002d0101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block102 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],173,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block101 (.nil))
      21 214 0x1890beddcb1bedac8f990202b2c129dc12000e4f0114a20a8f0082040507000305040d0005430123b5cb912ee4a3db020383b227da0e000e4901019ce6edef69a3eee5588dc4b7030388b527c013000e6e01067401018edff4d9019cf1c2f334a5ebd1030394b626f314000e21013aff98b54dcc9de7018ddd8acd0303b48525e313000b2501083101a0e5dfb135cccabb4f89e0e90303c88f24df12000c3301030516b605dc00820305070b000622018201a985ffc301b68697c101bab0f4eb0303d4f524a10503008903051c00270101000100
      (by decide) ⟨86, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block103 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block102 (.nil))
      36 78 0x400060c0103050cfb0bca00820305070b0007160151d12afd04001016010305719b1fe5008203050a000801011c2a010e1c010814010c0601050b018203050405020600440101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_69Block104 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],103,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block97 (.cons fangRankNineRaisedNeitherAt11At13component_69Block103 (.nil)))
      16 224 0x518010604010c1801054201020100060e010501d1010305070004000601ad010405020300050101073801ecf6aba101a4a7b98b0202a8bf299a0f0005019f01071c0104050ae795e107fcd8cb0203a9d91c981000066901064901030501ffa181e7558b80cd0218b0a43ca2050300891500053401e3e2f8b701fae7ddbd020f94fb2fc40503008958d78f8ec91dc7daafc3020f85e6db0497d60503008929000a3f0101c3e4888f01c8a38ca5020fc0842e8a05030089030507000305070076acf8f727b9d2fd020dfbf92c88050300890405070004050735001a0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block105 : (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨79,1,true⟩],1103,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 208 0x401000501870121e2eedca71eba8dac8d020188a122d5050300892ab08ca3cd0e90848bef020184f922c924000601850127ccd9f59520f4a6a387020180eb229b10000615012b90b5e9b70eb091f8bd027cf621f90f000a2c0137f6bff7a53bd9bf8ab70276cb21c2050300890dbeb586b9199daf869302758321ad22000645010305040503052ce5bbcec12489c298eb026fe821840503008930edc2c1b53afdd98de7026dee20ef050300890305030501edf5abeb16bdbde3f90269a320be050300890405040547005b0101000100
      (by decide) ⟨551, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block106 : (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨79,1,true⟩],939,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block105 (.nil))
      47 171 0x56201075e0104050489cab38b239f84bbd90201aeed24f30503008918b79e92f119988ee4fb0201abde24e5050300892fe9a7cee52198afe0f70201a98324c93a000834010389fcf1f90183a9d0d30201a48f24ad0503008904050305030504051ea1aa958f0a8b8e878502019af623ea2c000818010cf7ff878916cb8cd183020194d623c41000061801030519a094e5911b8cfa95db0201908a239105030089030518005b0101000100
      (by decide) ⟨469, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block107 : (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨79,1,true⟩],757,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block106 (.nil))
      47 249 0x1aa5e393a108e1f6b18b0202abf22a9c10000632010305030521c2c798b70b9697ddbd020293b729b414000801860125afabe1bf2898d19b95020283bb28e51000062c011397d7e89314bbf1ddb10201fdea28bf1000062c011be5e7e9b925cee9ab930201f8b128ac100006720102f3c9c1c11e91d6bdeb0201ecaa27e310000616011f84abb8cf0aac8ebdc50201e98627d110000616011daca5d6c909e48cc7c30201dfcc279d1000061a010305040521dfead3df2aa1edebf50201d18a26c90503008903052aa7ecbcb30e8da494910201caad26a90503008904050c88c0978d1485afdeaf0201c3f825fa0503008944005b0101000100
      (by decide) ⟨378, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block108 : (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨79,1,false⟩],619,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block107 (.nil))
      40 214 0x2fd786bf31e3c3950203baa72ed90e000c1a0126b7acc71eb4a8ad02039fa22de80e000a5201040503050b89e3cd810effe398ab020384ad2d97140008180114c6f5fbf512aeb1e5a70202fb962ce41000081c010405030516f5a0da971fa3a3f8dd0202e4d42c9914000a1a0118d8e69091089dccdadb0202d2f32bd005030089030500000305030507b4d5ef991bc5b182b30202bef72af4050300891abdedf3a715bbd3898d0202bad12ade05030089040512a7c7b8bb1fe585d2e90202aff12ab2050300895a00101201030502003d0101000100
      (by decide) ⟨309, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block109 : (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨79,1,false⟩],499,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block108 (.nil))
      35 160 0xa91b895d70bf5c29f9d0201fad9348110000c2201065a011493cbd2df18ceefc0f502028ce332e610000c1c0105fda9ced90b9ffb88f3020295b831f905030089000016000618012890ece72ba9e4cd0204b78331d60e0005280105440106080103010005040103050405278e9dbd2df7ffff0203d9c92fb11200081801030522d6b9d12d8ed7db0203c8e32ef6050300890305000004051a00430101000100
      (by decide) ⟨249, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block110 : (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨79,1,false⟩],403,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block109 (.nil))
      29 157 0xb91d1cddd0adbc0bb9f0203f7ba39b910001001ac011f84dd9b010482f038cf05040c000e6e0108a0d0fda50a94fbf0b70201a7c937ea1000062e01114c010722010bc3bad5ed13bea1f4cf0201cb9136ac05030089000016000c1e0121e5dbdb17f8ecc90204a79435fe0e000c24010305070300071e011aec93a316a4a2e10204b29934d20503008903050000000003050405071d00380101000100
      (by decide) ⟨201, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block111 : (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],313,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block110 (.nil))
      31 118 0x65a9c5bd0105ec9f71de050400890e000850010626010ceecbfadd0fd0b5ce9f0207d2836ecd0503008900000017000c3e0107080100000200094601070e01061601060101072601071201040100070c010401000506010305070003055bcc3aa60082030500000000030504050717003a0101000100
      (by decide) ⟨156, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_69Block112 : (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block111 (.nil))
      32 138 0x80e01050192010d08010c0198017db5a28d9529e78baf87020183e20fad1000071f01097801468bc9a6ed74bdd598cf0277ea0efa05030089031400053b010405070004050305070900072501030501a5d97884008205d4d0c9ad01f1c5c38f0201d2ab77ce050300891d000713018204050700030503050305070c00191b0103050200230101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block113 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block104 (.nil))
      13 178 0x30504000524010901b7012bcfd4b72de88ead020efe9943ea0e000744010504010405070300071e0101efd99bff07a8ebced50201ef9320a10503008904050000180006690102a5fcecb901cd8e82930213f2f544fa1000082f0101d5e69ff701f693bffd021187f93e9d0503008935b385c9970197d997addd020cf782ff04e4f7050300892b000e2b0153e3c6af6caee7c50210f7913be205030089000000150005040103050703000e0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block114 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨17,4,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 292 0x405030300072e010700030515f905b200820d8bd3dd1494d2bf0204d0f81be81800063501030502ef01eb0082040507000405030510000601ed0118ba0488008203050889add7f302d8b9f2d1021dc806fd049d050300891d001201d00113ddc793269684f10204899b1aff0503008911a6b4ef0103f2961ac50504008923cef4db0befd1c90203d2f01ab205030089269bf5a90cded1e30203b5ec19d8050300892afda4b70ea9e1bd0203a8c119c70503008923ecfacb1bdfdfb902039bdb19a6050300892287f7d12af9bfdb020380b21996050300894bbcf9d6ed1994a8c7cf0202d78318b9050300894d8bf4c18919d9a6eb830202beec17e3019e000616010be798ebcb3cdad0b8990202aebf17bb050300890305040503051a003d0101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block115 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,4,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 101 0x70a0108600182030508c208a30700061e0109f8089000820407000542010d8b07de008203050dae07d90c00061a010e9307ca008203050f9b078600820305108b06a91400070a01bc068500820305030510dd05d200820305040503051500470101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block116 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,4,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block115 (.cons fangRankNineRaisedNeitherAt11At13component_69Block114 (.nil)))
      25 183 0x501bb010507000300077201c103fd03000a01b10122edcffd0105b89b24870504008900001000064e01078c03b8008206000712019a03a50300064e01040100071201078e02fa0400083001062a010bb408dd008227f891892cf49dc30206c9d31fc114000a3f0106a702a40082030700050c0105e202960400063301030510aa08ac008203051bb303a9008233ead9e502cd9db6f702068ba81e8f0503008900000000030504e80281008204050732002e0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block117 : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,4,false⟩,⟨19,1,false⟩,⟨79,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block116 (.nil))
      35 183 0xcb58be5d0f70fa4b5d6c0fd0207c702a501c0050300891700070198018204050404000571010305040542bad5cd01afb1edff02018dc00ee01300063e017faad7a5fb2ab8f2b7a9020180900ec40503008967d3cbe2cf018b9af2efc50272ab0e8e050300896cd1a5b3830192e5dff181026aa40ddd38000616010191eefcd6d930cfd49cf30264ea0dc61000061b010405030504cdf484df06bcc588f5021be607bc04e40503008903051b0041010100040504000500
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block118 : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨79,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block117 (.cons fangRankNineRaisedNeitherAt11At13component_69Block113 (.cons fangRankNineRaisedNeitherAt11At13component_69Block112 (.nil))))
      21 97 0x30503b4b902969300820c00060801064701030515c214ee06000610010405000003051ed7149100820405070009f7f88d03a7fdaf02028c8d13bc050300890305070026000606010305070003050405070900220101050401040504000400
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block119 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 209 0x40507f58191b302d1d5db910202a99716e01200063801063a010298bb929302c59b87b1020bbdcf32cc050300891400061e01040508c39ffd9709f5d4b9dd0202949e169112000b2801077c01067e010fbbfd80d513d8abefc70202868815eb100006580106700120b1d68ca10ae5f2848b020385861af90503008914000642010401000942012ffb86bff90ffeacead30202b7e219820503008903050700259babecd128dbcae2bb0202a2cc18b705030089042d00090601030100050601040503050700020400810a00290101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_69Block120 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨17,2,true⟩,⟨19,2,false⟩,⟨73,1,false⟩],367,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      45 193 0x1f3cbefd902a5e7c7f3020195a514ed100006450106560101dbf2fbf301bca2de91020180b014861000077f01b0e8c7af01dc85d2a50277a013e10e00066a014ad0a28b0192e3f6990270d013bc0e000613013cf1fe8714a5ffad026bc113990d00082d01030521aeb8df018fb6b9b502618012d8100006150102b5e5c2b902f3abbe93025ec212c80f00082b0159f4c6d102b7f4d69b0255bc128d05030089040502d098a1cd0390f7ffef0251b611f105030089030504052b00570101000100
      (by decide) ⟨183, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block121 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],285,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block120 (.nil))
      29 196 0x53c010566010501c0018acd908f0188f492c5020197bf16ca05030089000035e4ae9111f6e4db0202ad851ba723000a300104010005360154d598e51c9cb2f70201b79b15fb050300893cf7ccbb14a7eee902028be31ac620000c3801030507030007320101b0dfab83028590a0810201a5f115b1050300894a97cedd18dd9a9f0201f2ba19ed2200082401000003050405070004050305070046f5b7c717d1e7ed0201da99199b05030089040500230005040103050700010500810800350101000100
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block122 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block121 (.nil))
      27 190 0x40500001394999d0103b4a620ac050410000b260106570105180126e09b951eeff4870203bd951ff60e000660010801a1012eb0bdba8fe522d7e7d98ef7021df607bc050300891500061e010401000a0601050c0104050403000f060103050305070064e6cdbb01c29bbce902018dce188105030089000015cdc2e51cf483f70202ffdf1d8329000a2f0104050405070001a4e98be7010190dc17e00504008900003fd086eb2bb0eaf90202e89c1cdb0503008904052b00330101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block123 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],173,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block119 (.nil))
      14 255 0x6c8feaac91bf2d9de830207aea124a605030089140008300127edcc81c90da4c480c30206e6b6238a050300891400097d01057301066f0105040105690108f1ed830102efe317e505040c000b6f01be9bc5e90393ba95a3020e9ade34f40f00076f01c1e3c5b140cbecbb0205aff520c40e00056f01c2c1c7eef101e68c9690fb02088d9fd703c48413000642010626010305070003050700040509f98ca2af03a8aee0e50202cd8217b705030089040500000000030504bc8c928f04f3f4f685020ceeee348d3600062d01018c9d99812edf88ab0204dc901fc70503008902b6f3bab2c701e6828ec0ed0207ab9d8203bd95050300892b00190101000100
      (by decide) ⟨86, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block124 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block123 (.cons fangRankNineRaisedNeitherAt11At13component_69Block122 (.nil)))
      22 165 0x1fa91f68101c0f480fb020896a025cd100006460107000200060c011efb06c4008206000618011f930685008203050700040b00072e0104010005280129871ce000821a9bca89278480830203d3c822e214000e280103050700030537cd1ca800822edb94ef1f97e0a50203d9bf229f050300891e00082a0103054fec12ea0082030502eff9fdf30ac3bd98d10203abd721a0050300890000000004052400250101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block125 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block124 (.nil))
      13 257 0x67e9eef979ee9783020be1e62a92050300891200060401070004050305070003050700000019f381df0102dbe726c605041a000c0182010bcdfc9d07f4fe9f02038fb21ab00e000f018201fff4eafd55a6f8ff02158e903ad40e000701820180f7b7a901ccdfd3e30209e8b327ff050300894585ddefa501ded9c1a2b7020c8587a503f59826000e0181011bcea8a3168184e10202f8a425eb0e000c1c01040506b5c1a30a9d94e1020396c919f10503008904051600064701030501bd94a4c33f86e1c10213eca939c81100062c01018bd1a8a92ec5e2e30208f1d826c3050300891c86ecee9b01d8cf95aa89020ba8e3cc03ebf0050300892a00150101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block126 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨73,1,false⟩],433,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      34 303 0x1a7c4d993c901c0fc9e8cc340a9b4d9c10301dbbc1bb717000e430117a9ebd0db36c4e0e1c90201d1de1b8f10000a25010405070001c9928ccfb14386849abb01a787a696e90301c6821ada1b000e230130b097a4b7109087e1bd4ed6d498bf0301c0f81ac41500081e0103050305070014c3d997a739b2d7bd8d0201b2eb1a8a1600081e010192b39ea79f30e6b4e2b55dae8adce70301aebc19ef0503008903050000428a82d96fd3eef3020ed18155b92c00056d01e5c49fc101d59282eb478680f9030ea4aa54e1050300890405030504050194a0dcd68b018499bdfed901d1d0a898f3030193b918fb05030089000001bde6a7cf02e7bdb3c5028bf7b9d7030c8ede51b40503008902bbf9a4b101ff87f8bb5582d2e9030be29850fa05030089010500817000410101000100
      (by decide) ⟨216, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block127 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,2,false⟩,⟨73,1,true⟩],381,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 249 0x30536e511da0600062a013b811084008203053bd80fd1008203053d880ef41400050801c70e8f008203053fa00dfd0b00060a0141b20d99008203050305439d0cd20082040507f5d5ea9906a0faaa9309a98ef0f10372d214a8260007019001ee8197cf05a4bbf8c5098be0b497036fda1498130006760102a7a0cdbf03a5fac7950267c513ec0503008905d1b3c4f705ddeed9fd09cfb5a3ff03658113d70503008902ed87dfa3029fc08ba10262ca13cd3a00051801e5fc9f9b05c697f6c901ecdda7c303609d13b9050300890405030504050887f98e8302d7fdda810584bab1eb0355ae12ff0503008903050405023a00580101000100
      (by decide) ⟨190, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_69Block128 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],351,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block126 (.cons fangRankNineRaisedNeitherAt11At13component_69Block127 (.nil)))
      28 231 0x3052cf6178e00822bb283d90ebbabf30202c9991eb1050300891a00061601030504030005380132ca14a80082030503050a000a01d10101db8aa397029292d3dd5bb0f19f0302b0e11de614000d2201071c011fd6aa872dc4c3ad020298811d950e000e01840102a897ecdd62dda49f018dd5adf5030286871cd314000a620111e005b50082040502000305000002acfb88e101d4add78b46e4c7d90301f3b81c9d220008180136c9bdaeb33eb6b6fe910201ecc01bf11000081e0101aba5fcd4c5398cd49c9755d9c8bfdd0301e5f51be9050300890305000003050305072300340101000100
      (by decide) ⟨175, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block129 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block128 (.nil))
      22 232 0x48e6bde118a294cb0202f5fb228710000e210125989bfb5a80a2a901b99b92e30302fafb21f713000b4b010724011c9cead70102fddd21ad05040c000c2f01030503050705000622018201dac8a3c101f4bb8eeb01fd8c87f90303808e20a216000e220119f618b10082528f90ed55a6f0cf020386c22088140008260106240122c417ef008235f882cb6cd9e399249df6b30302f6801fb018000c26010405070003052ac217a700825c83d2bb3eaff3e90202d8be1ed21a000a260103052baa179f008201deeda0cd0289c8bbef58c2e9a50302d2d11ec70503008903052200290101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block130 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],211,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block129 (.nil))
      26 207 0x519ec9dc835e87fdd08140ec9cb3ab030292fe2716000f01db0132ad8ec9a710e4afc38d4caf9cb6af0302b197269d15000e2901062f0166c5d5ea856aecfcfad723cefefe9d0302c09525dc15000f280196088f00820306000534013f94d8971586f2dd0202cf8424f60e000c340103050f9507ec00820800062e010f9a07ac00820600062e011c8bc6f938aeccd30202e9c423ce0e000c330104010007060103050700030504050700000015a68795019f8482873581abad0302f7ca22a60503008903052500310101000100
      (by decide) ⟨105, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block131 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block125 (.nil))
      15 272 0x5fa81e7cb01fe80cd99020894cb019ac613000a01c00105efb1fbf706809093fd0202ccd21daa1000061f010301000a01a801d1d089d745f0839d0217e1eb419c0e00082f0101aeada0b1018b80abbb020e918c31b9050300890181b1ecc2cf2b90ceebc5020e82fbcc04ada027000e01a6013e8894f9019bd9e5f30210e38d2ff805030089130006040107000305040507000405070b000533017ef61a950082040500000a00061b010305019d9ca9bb34b48de90202f5fc1c84110008220104050200064801030501e3edec9b01e4fd98890217ec853eab1200082c016c87d4f974f3e7d3020d80902d960503008912e2a5b7b35edcd1c591020e8f91e10494d3050300892800150101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block132 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block131 (.cons fangRankNineRaisedNeitherAt11At13component_69Block130 (.nil)))
      27 106 0xc1801040502000400080a01040100055d0103010009250103050396a869d50700062a010305040502000007000a0a0106170182040200072a012eb829a6040006120108100139bc298b0400071801050801030507000000030558b52580008203051000350101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block133 : (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨73,1,true⟩],1785,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 202 0x4051498acc99f238185d8f5023a831cc911000a5a015298b79ca555a3edf5b70237a41c9f0f00061701030534dba8d0894ccbdfca830235c21bfc1100062a014a95898af353f7a1dad10235971bf60f000647014d8cf1999519d9d0b3870234d61bf00f00061d01040503050305040529c1b4faaf2cb1f5c5a50231d01bbe05030089030551a3b4cafd58e294c8ff0230c81bae05030089040503051ff188d2a10ad0adc68b022f9b1b8e050300891b88fddb8b28c38d8199022efc1b89050300895a00590101000100
      (by decide) ⟨892, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block134 : (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨73,1,true⟩],1597,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block133 (.nil))
      47 185 0x6620118c291928b21cdd49e990248841e9005030089040503053ebbabc89714e98ec2dd0246f11e822600084b0128d79cf9bb0dc7defde90243ec1dd80f000817010ac3dfcc8738a390d6ad0242951dca0f00061d01040100051b010405428bd0d4b91683f09c93023ece1d8e1100061901030503050ea2a4d89b04e0e1c889023cd01cee0503008903051bc3cdda9341ad98fab1023b811cd5050300890d8689b3b504acd8bbe7023ad61ccf050300893f005b0101000100
      (by decide) ⟨798, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block135 : (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨73,1,true⟩],1429,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block134 (.nil))
      48 218 0x66d0131c5af91a53ea1ecdcb70259851fe20f000615010ddebfdfcf32c2bef3c50258981fda0f00071501f7deae9d05a7f4e4df0255e81fc10e00062a010fc4dee1891ccfded8830254e41fb10f000656010fbfebb5b30595a3e79102548c1fa80f00066d0104050305040532c0c0a5f9419ece8ed3024f921ef10503008906bcfd87850294a9d7d7024e9c1ee2050300892dc9faabef0f98d3b9a5024ddc1eda3b00061701030521d8b2abfd3ce2ead3ff024bf91ec305030089040512aebbaee9068fbebaa3024ae61eb50503008903052c005d0101000100
      (by decide) ⟨714, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_69Block136 : (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨73,1,true⟩],1223,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block135 (.nil))
      47 208 0x3010005430123dcc6c0d70bf497c09d02798122ae050300893a8ebee5c313afbfccc10276f22299220006019f0103052ae98782dd36dbd2d69f0271f721e51100061d0104050303000543013bc1bcccd513eb9499c7026de421bd0f00082a013dfa90d3ab3eb5eeb1b9026ad321a00503008924dce593cd219ca78fef0267c221962200062c01030504052ff689d1a725e7a1c1cd0260e220c2050300891ed0cf80b520a9ebcce7025eec20a70503008904053095e1ddad26c6e0bb8f025c89208405030089030541005b0101000100
      (by decide) ⟨611, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block137 : (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨73,1,true⟩],1035,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block136 (.nil))
      48 211 0x30504052bfecdbd990ed4ef94b30201a7d425a314000818012d9f80b68f30f1d5fb850201a0f2240f0007480103051e8bd1fdc71ba88a98ad02019bf624c7120006300104050405030503d0eab2c124dcd5deeb020193bb2488050300890aa7b0b1eb2791e4b0f902018fef23fb05030089030513b6c599e306bcecb3a102018bb623cb40000616010de592dab104ccb0f3bb0201879823a81000062d010305040503c1da99d327938a84f1020180ab22ef0503008917e3bda09f2ea499d6b5027ed322d90503008904052d005d0101000100
      (by decide) ⟨517, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block138 : (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨73,1,true⟩],861,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block137 (.nil))
      48 178 0x3050e9cf8abcf12ceb3b3850201f1fd28e7050300891600064c0117e9c4b7c916a4ccafc30201e2a2289010000676012395aeefd51aa0e794c70201dafe27ee100006160114c1e591ab15d481c5f90201d48527bd0503008904050405180008460104051cd48791bd199cd0b8bf0201bd9d26b20503008929b2bed2e72daaa8a8cd0201b9ec26a30503008901f189c2d310cad9c4b10201b6f52686050300890305030503050405030548005d0101000100
      (by decide) ⟨430, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block139 : (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨73,1,false⟩],693,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block138 (.nil))
      46 254 0x30530f4e4f5378dd8e70208cca24ece100008700120b3aab6bf21fef5a3950202d9922cd1050300891caff4eac120ebb086eb0202d4c02cba2400062a010ae8a6e58d03cdb7ccaf0202c8ee2c8c0503008907c695fcb702c287a9bd0202c4c52bf624000632010305030512e0ebafb112d9daf5bb0202aa892b8a1400062e01030503cffe82e9019ad4d6a3020298e52ab81200062c011e8ef4dbf52489b6ada7020292d82a901000062c0109eb87dbdf03a3d7f3f502028ce629fc05030089040510b3cc95d720b9d2dc9d0201ffe029b00503008903051fa1b0a0d91880e8b3f30201fc99299e05030089400032010114160103050200130101000100
      (by decide) ⟨346, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block140 : (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨73,1,false⟩],595,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block139 (.nil))
      33 63 0x103601121a010c4e010930010508010a140106200135a32f800400080e0103053be02eca060008120104050305030544cf2dfb008203050e003f0101000100
      (by decide) ⟨297, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block141 : (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨73,1,false⟩],461,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block140 (.nil))
      37 138 0x61c0113ffe1d3c70dffc2a7ed0204a5f261a410000b3e01071c010a8ce58daf0b89dcdfe50205888f5eed050300891400065001070007b1bcb4b312a1a3c2910205aed05dda1200052401090601030507000305099ef0a9db038aa5b8c90205f1d25bc405030089000000001e00081a0106120103050403000502010305040503050600470101000100
      (by decide) ⟨230, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block142 : (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],225,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block141 (.nil))
      37 193 0x50184010901f4017087fac0e350b5f680a9020181d70fc70503008914000a018001040100055801000002000606010000000004000509018ce169860082030501aebb68c3008211c69ad8910ca9e78c9b0201eda667c01f00051c01073e0109d3b389f509f19199e70202c2e8668210000c1c0108949fedb902dc8acf9302038eb864cc100006280103050303000506010405070003050305070005b78effe101e7daaacb02048e8861f5050300891e0022010114160103050200130101000100
      (by decide) ⟨112, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block143 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block132 (.nil))
      13 176 0x30504001101c401820000030005550185eb85a3c17182d6a0eb020bc6d046c710000b690108018f0107120103055cbb18a80082040500000c0006630102bb94bac901d495f1c30211f49f4a0f00092d0101ce9bdaf144dec8fb020ea78840de0503008963b3aef3d121918fd19b020aebcddf04fdd00503008929000e350155ef8bc3010eafcb3e96050400890000001100050401030100050e0104050203000504010405070300100101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_69Block144 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨17,4,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 305 0x4050305070003050dfb089500821995a3851897ecf70205aac51dbd1c00081c010f9e088200822ed0aedb2f91d289020581d61cf7050300890000030503cf028b0082040507000194ddd6d501d8caa787022bb107e504ac050300892ed683952f93c3c70204b4861c8a490005360194c9cb06b1c39902049b8f1bce0503008921ace8ed2adb908f0203f99f1bba0503008924e8a5cf1c88ede50203d9ea1add05030089139fa0f106b58afb0203cbb31acb0503008928dfb79d1db0c8ff0203bdc61aa8050300890e91e5e714c1aded02039ffe1a970503008919e284f38b22e0b884d90202f39c19b7050300890cfed3bc8f3bcfc5c4850202d98618de018f000616012b8ddbddfd0eaf9ec9ff0202c7ae18b405030089140008060104010005020103050105008106004f0101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block145 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,4,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block144 (.nil))
      25 219 0x9a7a7f5eb07d5cee0990202b8d928c61000062801030504e1049206000a01d601040502d1e5c0b103acc6aebb0204bfa725c012000654010901a801ec03d3008205000712018903ca030006019c01040100071201069303b00400085001064a0105bbc7a3b301e997e19102f1fdfceb0333a308bb04cb1600095601072e0118b2b5af17f6f385020680ad20e3050300891200073a01f102d800820305070003050b0009340182030517f004a1008206b695d7d30789faf9f1020682f71faa050300891d000611010305059a02a800820405070b002e0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block146 : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block143 (.cons fangRankNineRaisedNeitherAt11At13component_69Block142 (.nil)))
      20 93 0x400085701040100075b0101eef1c7d101a0c1e39b0206e6d34fbf050300897cd89e82ff018ed5d2ebd5020499addd05c2c5050300892b000c0101081e01040100070e01061001030507030013080103050200250101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block147 : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨73,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block146 (.cons fangRankNineRaisedNeitherAt11At13component_69Block145 (.nil)))
      28 125 0xfb192d7d134a1b0acc311b5e5b9c103099b02b801c5050300893ec3addf3ecbf1e53ecedde70301c08c29c70503008930000643010305020006060105350182030511ff0ea300820305030514ad0e8a00820305040503050b9fc39d8903dfebdf83021e8b07e204f405030089030530002f0101090401040504000400
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block148 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨71,2,true⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      45 189 0x66f0118eecacead08a4ee9a8f020193f20f8b1000063c012e8bb7a9eb0faebd8df9020185f50eed050300890fe7b383bf26a9f4e9d50277c00eb60503008930f59fb3f3339e85d2d1026f8a0e8436000615011caef583a92da98399c30269b10d0e00054001050601061f01051d011ddd828ef909f4abafd302489f0ccb0f00061d01030504050305030529c6a9b1f53ee88dc1c70238d60bec05030089040502e7b487ad0796988e8f0232b40bc20780050300893200570101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block149 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨71,2,true⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block148 (.nil))
      44 470 0x2b8df3ad36a4fcaf0216a8c03ca70503008935d2bfe339e6c0c10214fdba3b98050300892c9cedc50113e29d3abd05040089040500000287e0c6cd02efad9bcf0212b8cd39ba460005028b010503f9028a00820305070004c9c8bd8505f287c7970210c2c138951b00051401bcbbb9b705edd8c5fd020fbf8536d705030089049890a5e905e1ca94e3020f82d236b20503008906a68c95d504a4918ba7020ec8d635eb37000501d70186abc8cf0686a8cb85020dccf935c9050300894d99ae9302b195be91020c91ca34830503008950c7feb704c9dcdcfd020ba48a32cd3500051301ba9ecda33e8a99e1020afe9f32940e000528018982fbb502c58e82c7020ada8431f80f00052701e5decfc1038ed79ecb020aa0da31c10f00057601dafda58748ff8cad0209f59130f10e00051301cbf9d1b96ed39b930209b8ba30d60e00052801c5b3e9eb059bababb90208ed9c2fd90f00056301acdb93a9018ef3dbe30208b9c22f910f00053b01bcf7adcf03818a93a5020889a22ecc0503008905f0b1e3cd06a9d5a9af0207eae22e890503008901dcfb90c749d3daed0207cde72df30503008902ecbbf4e505a8ae84b70207ab932db40503008903f6bd97b103bef6e19b0207979e2d8a050300896200550101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block150 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨71,2,true⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 282 0x305030511d610920082030519d00fd6008203051fe60ed01800060a0122820d97040006160125f70bb700820305040503052acc09b5008203050305040501cec7e0ccbf02f4a6dea6b503abc6b2ef870355b00dd80503008954819098e31c80b088a10253c80dcb42000615014585e9a9df4cc08d87a50249f00da70f00051c010503053ebac88e9314e8edafb106f8a4babb0342fd0cf0170005130195e5c6a774e1a9efed023faa0ce60503008903c5faabb2910481db81e19b0495d0c99bc9033bc90cc30503008904053ad1fc94e152edcdfdab0236ef0c9d0503008918e692e5c708a286a1ed0380e5ead5ef0335f80c990503008919edeaa79b13c4b9f6e911b6d4bc830334b80c9007b3050300897500590101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block151 : (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨71,2,true⟩],543,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 45 0x93401050201062c010a1e01070e010e1a01091c010a1001060a01040502000708018203050300590101000100
      (by decide) ⟨271, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_69Block152 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨71,2,true⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block149 (.cons fangRankNineRaisedNeitherAt11At13component_69Block150 (.nil)))
      26 236 0x100057101070100072a0110b208bd0400053601067501a9c7e2a902facfcfc30210d6f24cdd050300891300065301030515d304fc0082080006310116b804d70082040700091f0101f4bceda0fd038990a8dcc70236b906f71100085401060191010305040504000b06018201000e0180010291bd80975b94aadd0217c5cc438705030089000000002191b3f8c0813596fb9ba7cb021f8b05e20503008903050700228efb90edf939b89684e4b3021c8205c2410006280107002d9fa9eb2385a3c9021bc9c8408c0503008939f0e5c53b9ba2b70219b1883df40503008904050305072b00300101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block153 : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨71,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block152 (.cons fangRankNineRaisedNeitherAt11At13component_69Block151 (.nil)))
      40 164 0x66b010a1f010ccbda8e83030bb402e801dc0503008901f4d7a7a90bf3f88bcf03fbfdaec503229e04f002be050300892a000a01af01040100057d0101f186eee706eedeb0cd08c3a69bef0303d4ff558305030089190008010108260122c01d9a008203052aa31cf9008203052e851ce90082030504050305041d00070c0103050305030506000b06018201001a1c01030502002b010109080104050600040504000800
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block154 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 191 0x55fbddb3fd1cd3f4bbff02028eab180f000b360113b3b9b4ff15c0b7fdd50201c9e715bf10000c3e0162d2c9add520f0ede4c70201e59a17b910000a3e01030100075a0101a6f39d8d08dfccadaf0201a8d314b710000c36010698cfc0a55892e5d7f70201b5cf15d5050300891400062a0116f6b8d88f199c87a4850201968213ef10000e2a010301000506010622010ef4d3b2a90e9e94f3e3020187ea13ad05030089040516000612010405070003050700010500810c002d0101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block155 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],225,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block154 (.nil))
      23 211 0x28cbda86e50dc3f3acf70203fff81ea110000e7c010e94e9810c9bb2a6ab0202a39117f20f000c01b9010305049ae78e9d01b3cd84df020ec0853a90050300890000019f85fdb578e4abe70203eeb31dff0503008901f4d7819ba30106f4c2c503c5fc050400893d0006760145d5fda6bd179cd4b7bf0203d1ca1dbe10000828010724010930012492c6d69527878aa5e70202f58d1baf050300891400060c0104050700030500060c01050601040503050700030506e4e8ec9102a1cdcedb0201d6fe15dc0503008904051e002b0101000100
      (by decide) ⟨112, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block156 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block155 (.nil))
      13 368 0x3050e90c2eea504daebcfb7020296e51a8312000f01d601e0ffd8b1039f869bbb0214acd73fa80f00062d01648ba5ed01a8f390cf0206b79f23cc0f000502ba01b9eddf8dad028bb084b78f0209d9a5f503eec013000c6f010604010700030502daa4c2f373b6ebd1020291f419d013000f01cb01aa82bf8703edf1daad0212b6c53ead0f00062c0101c78ce4fd42aef6ff0205d2fc22c20503008937b489beab01e69faedfb90208e3ff8603e6ff26000c6601089f82d5e702dfd69ccd02029ea718f210000e650104e5f2afab059c8a92b90210b8da3cc61000062c012bd9dbe552aaf5f70204e0bc20c7050300890299d994bfbf02beb0eae5950207eb839503d8f8050300892a00081d010f8bcebb0bf385a4e90202a3fe189b050300890405150006480103050194a7d6af02a6a3bce5020fa4ad3af31200062c014ab1eead18e5fa8f020497921ee70503008901cad4f3b4b301ba9389fc910207a4a9ed03cc85050300892a00150101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block157 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨61,1,false⟩],443,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      39 162 0x54801081e01f18ba6fd2ca2acd8ff0201a9d518dc0f000e1e011cb2cffbcb09bbc5a9990201a5a818c7100008430103050303000506010405070003050305070004056dda97db4bcdbcc9020ebbb155a5050300891e00073d019bd8b98f149cafa785027eaa178d050300890305000064b78e87010ca2a551f50504008956b19db9010bf59751bb05040089030504350005020103050105008106004b0101000100
      (by decide) ⟨221, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block158 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨17,2,true⟩,⟨19,2,false⟩,⟨61,1,true⟩],375,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 95 0x82c0117e315f70400060a011bb815cd0082040503051ee015a50e0006180121ae14ff0400061801050a01a014b80300061a0126e814a700820600060401040503052bf011ab00820a0006020103052eac0fde008204050a005b0101000100
      (by decide) ⟨187, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block159 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],351,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block157 (.cons fangRankNineRaisedNeitherAt11At13component_69Block158 (.nil)))
      31 144 0x53c010c01b00182030503000601a7010e9befab3e99eab90202858f1bca0e000b6801080c0106220107560130d6f5f9109cfcd30201e0c41ac20e000e1c014b86a9ed5984e2cf0201d0ca1a900e000a1e01040507000de6f89b8114c7db88ab0201c4ff19e014000e1e0112d98287b52787a7d3e70201bc8619b2050300890305000003050305071d003c0101000100
      (by decide) ⟨175, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_69Block160 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],265,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block159 (.nil))
      28 157 0x60601084e0118ad94d9d1088f86f39b0201f7d81fe005030089140010500116dad7bf33f599950201fd901fb40503008912000d2e01054a010301000526011bd4a7d0cd099c8d9aef0201db991def050300890000160007220109280143e9a0cf30c3cbc502028da71d850e000c2c0103050305070003050405070b00061b01822cb6fce90ee7d4a302028e9f1ca40503008903051500350101000100
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block161 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],181,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block160 (.nil))
      27 137 0x5330182030504040005210111d7b396a114c8cf8e8b0206e694018993050300891500061401083c010c120140de24af0400061201081001668418c604000c1e0109f808b10400051e0105100175d014de00820305080006350103050ab6089506000c180104050200060c010ba507ca00820307000506010405070003050305070900320101000100
      (by decide) ⟨90, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block162 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block156 (.cons fangRankNineRaisedNeitherAt11At13component_69Block161 (.nil)))
      17 283 0x30507bfceefe90aeeceaba30201d5cc1ced14000e6a0101a9ac86e538b9acf70215dae346990f00082c0161fafc8564b680d70208cb822be0050300896d84d8e89177ffd0dedb020ac481e804a4a324000a6f01081d0127eda0d704b8fe8a9d0201e7df1ca90f00066b01064c01030503f8defcdb048ee1e1c90215a4bf44f2120008300101cb81dd8501cb9acdd70208b5ca2a920503008901b1c2d28baf0192809ccbe5020adc9ea0049a8b050300892c000a7201139fdcbd01e1bbfcdf0209e48929910503008913000a4e0118a68de1e5088cd9f5f70208e7cf27da05030089140008300113fab8b5852295ade597020891d326b0050300891400050a0105100106040107000305040507000405070b001c0101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block163 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨61,1,false⟩],889,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 361 0x3a59cf9950384c3d08702f9d0c2ad030598d244e3050317000501de01dff4efb10596e2aebb05d3dc98e9030583a044a9050300896ba9838778bdf8ed0204f6f343fa260005019e01ece1f28f79cba68502a8ecb2970304eeed43d51300051401f7f9d3e301fea0f4a10204e8a343c30f00052e01bb8685fd01eb86a3ff0204e0c243a70f000601d601056f01f1c798b701a9ccfbfd0204bbea42a20f000574018a9389f12e86adfb0204b3e042880e00051901a682bcf906aae8f9d3028ea2fdf10304abeb41e605030089069584c7db028781c2c957d5ebc30304a1f541cc050300890299f99f9d5dfddfdf020499a6419a050400890305030501a3cd82b302cde786d1059de7e39b030489db40e9050300890190ff89a101ecaad78b020483d340c105030089030504050189acf6bcff018ab7e2c7d50203f28f3ffa05030089469094bba501a2cf90ccb7369ab099bd0303ecbe3ff2050300890405030501ac005b0101000100
      (by decide) ⟨444, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block164 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨61,1,false⟩],735,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block163 (.nil))
      44 325 0x496b5d3ad01b291f18f0285cbe2850307e8984c991500061301a9b58170c5beab0207d89a4bfe0d000501bb0186e5f8892cf7a88301dcbbfc810307c6804bca1300051901b8a1c9eb02e1f1a0b904949cc5930307b9a84ba41400062b0107e006e80082030504050200030504050184fcf8dd03dafdde9f02f5d3fab50306ebc649ea250008730104aefafbb504f68bfde7058de6fecd0306b8e748de0503008951c4fcf90106ace348a50504008901828faad1028cc5809b02bad6f2890306a6f148993c00076601eafe9cb304e9a2f5910593af92db030695cb471300054b0101bd9efbe1018bcbf8cb0205ffaf47c11000061c01030501eacc96e502b999e5f768b3a1fd0305e4e846d605030089030501ced385e304a4dd80a10596e0a98b0305c6e545f805030089040503055caaefdb0105aad045c6050400894700550101000100
      (by decide) ⟨367, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block165 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨61,1,false⟩],589,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block164 (.nil))
      44 349 0x30548e7a8f14ef5f0fb020bf5c154d11000051901e2eff3bf01a0fad19502fed48e87030be1b354be1400065b0103acaea89b03deace58902c79dcdc3030bac8153d4050300893f92d8c5010b9df853b123000501b1019ee4f1f502b3d7c0a703b9b3ca8d030afe8453a0050300893cb7b3b0d367e5eef6f101c9f3b5f4fb037bb718ee2d000801d0010305089a07b700820305040502003f8ac4cd02f4fe94ef03dca4daa5030aa88a51d7220006140143ebd1c35297ca810209fc9951870e00065b0163ea83cb038b89969903edbe9cb30309d2c350c80503008902ecabd58779b99cad0398eb838f0309b5ac4fec050300890181cde6890109a3d94fcd05040089030564d39cfd01ded2d1ff0287a7e3d50308ede04ee6550006370140baebfb0399c1f6a902cac2bba30308b5a74de5050300890405040565ecaac09901e4a0b6f3b34c8ae7d191035c9517880503008903053700550101000100
      (by decide) ⟨294, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block166 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨61,1,false⟩],451,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block165 (.nil))
      38 225 0x286c2a1ef01d4d4a8e501c48580b7030bf6f960f21500092e01055601438c198d0400064201081a0162ecf8f978b2add3020ca9865ed20e00051a010501890107005ca6c7f578b2dba7020cbbc95dbd05030089000003054dcf148a0082030500000023000506010700030504054ce68c9501a8e4e18702d6d1daad030f94fb5ac90503008903af8b919302a3e6d8f10389bdc3fb030ebfe659860503008902d5a3cfed71e19acf02d1b4e1c5030e8abf58c80503008904055100052001820305040502000305030503056d93c3c7010ca9d955bf050400891b00490101000100
      (by decide) ⟨225, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block167 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],367,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block166 (.nil))
      30 144 0x3050000030506000b7f010614010c2f010965010185bdb283028680ff8101c48bf6eb030a97e667fa15001428010293d480bf02bbfad39569a8f187030ad5fb66b5050300891800074d018203050405020600050e01309c1eb704000e1401030536941e80008203050000000003050305070059a5e997010bd7b362b405040089000003050405072900380101000100
      (by decide) ⟨183, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_69Block168 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block162 (.nil))
      13 254 0x601970134d2208900820307000a019801f8f5b38f0289c691850211c79c4e860f00082e0101c2c8e2ed40edcbcf02099dc2368b0503008901caca84ae9343c3ac8fb1020994a5b804e1cd26000e0195015aefe0c51ea5a097021489bd34b80503008912000801a00101cfdcbd9d459ee9df02128bc532920f000b7b0105130103050180bd0ec2008204050b00064701030502c6b9b5f36ce8bcd10213e7bb4acd1100082c017985819528acab870209a4eb31b60503008945bfc5b7e717959792cd020a8b80ea04c6d90503008928000a2e012adcb1a501bcdf9f97020e8a822e8d05030089130006040107000405030507000305070b00120101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block169 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block168 (.cons fangRankNineRaisedNeitherAt11At13component_69Block167 (.nil)))
      31 141 0xc1801040502000400080a010401000514010301000a01830182030503050305070036909c9a9f659584edb54ba494d6e70303dfc2758a0503008922000b4a01aaa1f2d505c0c8b2c7069daac7ed0305e58371ed050300891800072f0106210105290168c8baf10182bfc1bb0207b29d6ef00504008900140007080102000000030504050709003c0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block170 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨17,4,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],199,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      43 219 0x40503b7c98ccb0192c384990203f1e91cd212000617010405019ec283df34ebabf50203bc9f1be811000601ad012decd9931f8aa9d102039cf71b870e0006160102dcefd6c939d79886c3020387e11ada050300891400080601040503030005300133edabf7d911a4b9a7f302028cc618a3100006160114f5ddedb74d89ceeabd0201fc8b188210000619010305030534d3c1f54dd2b8fca70201d2d616eb05030089040542f495ffc768a0aabded0201bbb2169b05030089030504050be08bf68d0bc8e8b4ef0201a9d615d00aec050300894700530101000100
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block171 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,4,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],111,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block170 (.nil))
      31 255 0x40502000628010000000018c3fdb317fce0b10203e8b323ed12000b3001d70389008203050700030503e602f80082041200052a012486cc870c8299ad02049ef222a30e000b4701e002da0300064701067b010000040502afccb0f16599bafb0204cac320a013000c0196011e94db8f29d38bc50204bf881fd30e00087c01030503c602b4008204050700019299b4ab0133f608c204ce050400890df38c81249d9beb0205a3811edc0503008915b093df26dc9eb5020585961e9a0503008904050305070020e899f10104b7861d9e050400892581f0ed0caba5cf0204a5e31d8b0503008912bafd8915f9e0a3020495991ce50503008978003b0101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block172 : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨61,1,false⟩],63,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block169 (.cons fangRankNineRaisedNeitherAt11At13component_69Block171 (.nil)))
      15 211 0x759aa1e602d38ba6c401b5efbe99028c94aada02c9e5c1ad02d68faca402eee38292070f9a02f301d1050300892d00065e010bd1e0cf03edcdbca5022abd0bd307c2050300891400064a01769a1cad00820600060a010a100106019b01090a018203020008018f0112018901091001080101084b0103f1a61ff50082040534aec88b8d799ce4b6af0202eed3d905b9c31b000524010f3e01019bfcb09504e788eba70204f1ab44820503008914000501010504010305070300051a0102010005040104050703000e0101050401040504000400
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block173 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,2,true⟩],225,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      45 381 0x44bbf38b0399ef8399020ff4b93cae0f00054f0185ec828d0181f9abaf020fc0803c8c0f00056201d5dbc8f90288e1b1b3020eecff3bc90f00051301c9e7b1af6df7e5e5020eadf23ae90e000501910188b7f6b103db98aefb020dd6833aca0f00053b01c79193b302d99df4f1020ce989390e000501b70121af83c1038e95b3ab020c9e9838dd05030089018ac8abf703b19debbd020bd8a938892300052e01daa8e2a5019e8dcbb7020bac9337b905030089040503050700038feba7fd0488a9bfbf020ad08336d22900052701afab82a902d1a6c4c3020ab39936a00f00056201b5a6d8d3678cf2f10209fcd636870e00051401cb9f9d8d01998ab4af020998ef35900f00064f0101e786d7a74d829d8d0208bfc033c8050300893ed1efa914f0cfe30208aaf533b32100052801fcdca5b502eb8ca5c70207f0f333890503008902d990efe303f68bace10207b58231fe2300061a01040505d9ca8ab4950684adc2dcc70206dba330d7050300890305030504051e00570101000100
      (by decide) ⟨112, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block174 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,2,true⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 120 0x30520a20e9c0600060a0121dd0da6008204070007240127ad0aaa040006340129be09a200820600061c012ad308be0400050e010510012bcb07f10082030503050405030503052cf107920082040503052cf806f4008204050992e196c9810386a0b298ab022cf00ca50503008904053900590101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block175 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,2,true⟩],157,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block173 (.cons fangRankNineRaisedNeitherAt11At13component_69Block174 (.nil)))
      28 253 0x1f39b97d50292cbf6a7021483e248ca12000a028f010291b89b8b03de98bb9902149bba479d10000801f50103050ff003de0082040507000c00060801071601820100080601040100050201030502002801c7010199ccf9c53399d397021adac045920503008901d8c894bb489886e90219c3b443fc0503008904050305070001b8dc93bf3dc9b1950216b7dd41e63b00053901be95f3e16a87a6cb0215e0a2410d0005260157de95ad03a0a58ecf02158ca940e5050300892896b5d70390b7eedd0213d99340bb2200051401f08985bb03fdde89a90211c9e83ecd0503008902f8f3ba9f7dd193b50210ab9e3cf3050300892600290101000100
      (by decide) ⟨78, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_69Block176 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨59,1,false⟩],909,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      45 294 0x3057dbce1b704a0cfd4bd05acaba5bf0305998845bc0503008901dad28a9148f0d8db02058ca4458c0503008906808fd4890280859c8355acb481030583fc44e7050300892ef7f5d565b9be870204fd9544d40503008930bfb5cb66c1f8990204f59244b80503008904050305030501beee80e10198d9f48b0204cf9b43b07f00086c01060004050305000001f79fb4dd02e390b2df76b090f50304b4b642d91c00056001b996aa810590b08aab0682e3aab90304abc142a71400062f010305068be0f9c50283f5d39702edf4cc9d03049bb241f5050300895cc6c4c77ced80ed0204959041cc290008310101b7b99d99019ce58cf30204838141830503008902a2f8b2e30380b9bfa1018093958b0303fd9740fb0503008903050405023200560101000100
      (by decide) ⟨454, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block177 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨59,1,false⟩],735,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block176 (.nil))
      46 356 0x1c0d5a39b028ab7c88902a382ff8303088a8c4dbc050300895e8aace76390bbcd0207f9c94da20503008901bfcdfe9f03daed87b502ebe39be70307e6e04ced050300894c848c8d03b7cdbeaf04b0e5f9e50307d9d04cc60503008947adc3f901a2ccf7d30207ca9f4cac6b00083a0103f2e68ceb02fdcc89f902d6c3b3d30307899d4b891500061d01030501b7839fd303f8e489f101a8a1adfb0306d4e249fa050300891b0006019a0104dbf8ec9703aabdc0dd018e94c09f0306c29e49b5150006770101fdf5938554d1dbd701ff82a9dd0306b0ad4993050300894e97fbad010699b148db0504008901d1afd9ad0498c2a88f01b2ebb885030688dc488e3b00061b0104cd89f7a303afaeb0e1018fe4e5cb0305fdf747ee05030089030502f49fc29504dbf6bf8703b99dbeed0305def1478f0503008904050305030504050600038dd3fff304f4e5a4d105c1eb869b0305af9645f7050300895700590101000100
      (by decide) ⟨367, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block178 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨59,1,false⟩],589,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block177 (.nil))
      43 300 0x30502000701db01b0a9e8d902b4ce9cb366efb491030c94b755f4130006280102ddc4aadf74c1b8f5020bdd9d55880504008951af97c9018bdaabc3020bced754e52200064d0133c0199e040006019d01000001cc93dbd74486c99d01c3b18fdf030afbe753ec0503008944d590bb010ae1cd539805040089019ad9e6fb0393c3a0a90186c18ae3030ad4ea53873d0006150101ad90a0f539dae0a7020aa7ba52b50f0006330103d791f6ad0486ebe78f02e1ec97c50309fcaf51f50503008901d9beba910280d6909b55c7b0890309de9a519705030089030504050600030503053abf13ec008203050000030501e0bea8fd03ceeddfff019aa4cad50308d9ea4f8c050300890405040504d39192e501c6b0b0f7028ad9b3bd0308989a4de5050300897d00530101000100
      (by decide) ⟨294, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block179 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨59,1,false⟩],459,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block178 (.nil))
      37 205 0x6200102afc5ccbf01e3fcd0954bfef0870307a1e061f01400054701064d01091e010195bea5cd02bcc3edef0207eac05fb8050400890000160008018b01029586ca8b01e4fdbbd901d4fab6f3030891865ea4050300890000030504050700030503050700040503051fdf1be100820305000000004cd892e501add5d9b702e28d99bd030efeda5ac64b00052e0186f5c2db03ade699c9018fa288c3030ec7cc5a8605030089040562989bcb0187bceb99020decb958e1050300892d0006020103050405060500460101000100
      (by decide) ⟨229, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block180 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],355,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block179 (.nil))
      36 144 0x30501d59e6f9300820000030502ae9d4ff600821400086e010301000576010850012499f5d7f52e86f791a70204bbb369da10000a1a0133a8c49a99118dc1b3b3020591d068921000061a01040500002fc5c886dd33f192869f0205da9a66d2050300891800070e01050601000100050e01030507030005080106000000030504050700040503050e00450101000100
      (by decide) ⟨177, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block181 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],101,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block175 (.cons fangRankNineRaisedNeitherAt11At13component_69Block180 (.nil)))
      22 177 0x1bbec92e30287dbb9910202ba92459410000677010d18010604010c18010501af0102000200050a01090189010a018501070f01820305018cfa708b00820a000a0101061c01000001a3c2ed9f01f883e895020f8dfe50d912000a32010fc4069900820305070003050ffd05bb0082041300052c0101e0cb8b83028cb19ce10211d3f34d910503008900000000030510a304c3008204050700040503050729001401010504010405060300120101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block182 (hcut01 : (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩],83,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩],61,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block172 (.cons fangRankNineRaisedNeitherAt11At13component_69Block153 (.cons fangRankNineRaisedNeitherAt11At13component_69Block147 (.cons fangRankNineRaisedNeitherAt11At13component_69Block118 (.cons hcut01 (.cons fangRankNineRaisedNeitherAt11At13component_69Block91 (.cons fangRankNineRaisedNeitherAt11At13component_69Block85 (.cons fangRankNineRaisedNeitherAt11At13component_69Block84 (.nil)))))))))
      29 228 0x1eb8c9f5ac892ca1fdcefbb30203c301b5018413000601860105accdc9b10b8df794b2020bf302cd01c7050300891500070601050200030400050c010201000d01b301148af6f0e506d8fcfaf7029dd4a8fd0310b703cc0292050300891a000601990159d8ae995cb8c9930214f7b03d9b050300890000000001fcc196d5d105c9bc8ecdff01ede9afc4d5032ca305fc2d00093801f6eee8cad103acb3c6a0af0228fd05ed05030089041500091f0105c985bf81c901edd79580c30222d305c3050300890305070004050305071e001401010908010405060004050407001a0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block183 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨53,2,true⟩],225,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      45 445 0x1e9a2d4ab4de0f1b90213dbd043980f00053a01cccb81ad01e0d4faaf02139ad2420e00054e0168afd49902dbdd8ff30212b3e242a90f00056201bbeac3ef69a3c1a50211e5c941be0e00051401828febf101c7ebf39b0210f8d7419b0f00054f01d6dab3d30380c0dab1020ff1d53ff30503008974c5c4c102dfe4b5ab020f94f03f932200056201c4ffe6b70196fff7bd020ebea53eb60f00052701afa5d6c50281c8c1b7020e87c73ddc0f0005019e01c8cbf2af42eed0e5020dd3ca3dbf0e00056401c6dddfdd0289b0c4bf020d95b23ce9050300893be8b7e901b0b48cc3020cf1d43cb22200051401a6d2a8b303c5e8d6d1020cae8c3c960f00051401c8a3f1cd02b4c7f58f020bb2b53b920f0006019e0101aee5c3c73aa1ebed020ac3d539b30f00057501d79297a9028eecd783020aaa94399c050300891bece2f502c29c94e70209e2a138ee220005140189a4ddc301ca9dc3e10209988737d20f000513018487a4912c82b6db0208e1ea37920e00051401abc583f302f28ef5910208bba136ac0503008901c089e1d54083a0c70208a8ec36980503008902c49aa6e103a580d68b02088b9735f105030089030504053e00570101000100
      (by decide) ⟨112, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_69Block184 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨53,2,true⟩],173,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      33 38 0xa22010e20010305040300070801080c010305040503050006080182040503003f0101000100
      (by decide) ⟨86, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block185 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨53,2,true⟩],123,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block184 (.cons fangRankNineRaisedNeitherAt11At13component_69Block183 (.nil)))
      36 298 0x1d8bf3ecff14efefa9d502038ed659ea1000052a01070a0103050703000501010622011eaaf5bfa316aafed8a10207e4cd55ef1000063e01030508e306e40600064001065f01000002bedce1a7010c88c150e505040f000801d00161adf48b01bcf5f5f9020d909b4fa50f000801b70103050aa506860600060c0103050abb05ec00820405070046a6ac9b01b3f3b3a9021fd1894bd50503008904050305070001cdfbe4ff01e18ff0f5021be6de49a00503008976dac6e101c484e6eb021afaad48ef4800053b01aee9a2ad03c8c5d4cf021a92a948900503008902f49ed6f77c8a9cfd0218b4a547e10503008901a8d2e59b01d4d7c6a90215e48545d805030089030522f40dee0082040506f0fa89d49f02a5d3adf1b502118af343e5050300895a00450101000100
      (by decide) ⟨61, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block186 (hcut01 : (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩],83,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons (fangRankNineRaisedNeitherAt11At13component_69Block182 hcut01) (.cons fangRankNineRaisedNeitherAt11At13component_69Block181 (.cons fangRankNineRaisedNeitherAt11At13component_69Block185 (.nil))))
      21 167 0xcfc02be01b50700061c010d9cbdbcb504b494bee707e3daabc1031ba405a40383050300891a00070e010a01010808010571010305060003050405020004050c0007460182030557b8269e008203057ddb1a8a00821100060c01040100070601030507030005410115f4ee8ad145dea4a1fb02168204df02e80503008904050618001a01010b320103050200090c010b10010601000c01010504010405040300060101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block187 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨47,2,true⟩],367,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 132 0xb97bba1b703dd93e0bd0209c2cf3bcb050300893797a9d6d512b2b8c7c702099c843b8e050300892800082c010a9504e50400060a01089d04d70400063801079904cb040006180106c604c00400061801050a01be04ac030006200105a404a8008203050800050a01cf049800820405030504af049100820305030513005b0101000100
      (by decide) ⟨183, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block188 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨47,2,true⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_69Block187 (.nil))
      45 361 0x40503050700030504da04c500820305070001aca88dd902b091bbb30213a486479b2200052601b6b9f5df3ce8d1f50212b5f946b20e00054f0195b6f8bd5cbcfdbf0211f0ac45cd0e00051401e7d7e8d702c3f6d9dd0211aea045ac0f00051401c3f8c39501bcd4f1e70210df9544cb0f00056401ac8ac0a101b4daf0eb0210b1dd440e000601a401ecb1e9bb01f4e7fec9020fdbe843ee050300893eddffe50190a1b0d7020ebec542d8220006630101aaf9d8ef02afd7a9e5020db1db40de05030089308af7c10286dd89ab020d91a340c30503008901c79defad02b98e86cf020cb5ec408f3700051301da9a94ab73b3b1b9020bd7bf3edf0e00052d01f1d88ca97b9daee3020b92c53e97050300890305040507000191fcebed01ac80ffaf020aca893d8d2800051401d094af9902e6e09bf3020aa4ad3ce10503008902e097f9ff02ec8c8a950209f2923ca0050300892700050e018203050305040504050900570101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block189 (hcut01 : (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩],83,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩],45,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons (fangRankNineRaisedNeitherAt11At13component_69Block186 hcut01) (.cons fangRankNineRaisedNeitherAt11At13component_69Block188 (.nil)))
      33 285 0x40502000a29010588f0d1b8b901d8a5c5e8930213fd059903a305030089170009029e010902a20103050200060101050901bcff4cee0082030501f3f13b8400820180a6f8ad0123adad52cd0504008902acb2cdb96490ef930222a3c352962d000514019d95fb8502ab8bb59702219f9e51ab0f00053901dae8bd9f48f894b5021f84f350f60e00053901d795aba372b1e3e1021bd9a94ecb0503008957b3eba70293eadacd0219dfb74cb92100053b01ffb3bdf3559194d10219898b4be20e0005140193e5dbc501d7a3f9f70218b6b94bb80503008902c3bc97f102e2c2e9bb0217b3d14ae50503008901e1c684f701c6c487dd0216d09949ec050300893b002d010105040104050603000601010504010405040300060101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_69Block190 (hcut01 : (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩],83,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩],43,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons (fangRankNineRaisedNeitherAt11At13component_69Block189 hcut01) (.nil))
      7 100 0x6ce9929502e7c9938d61f78eda02a69cfeab03eac2edfc01e4f0e9c903dfd0eac177f1b6c220d68ab101b9a8dbdd628dafcc0af283bb03b488dcd501aeb6d8a20e2ba2049d01ef050300894b000a12010405020300050801040504000305060000000a00
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
end

theorem fangRankNineRaisedNeitherAt11At13component_69_closed (hcut01 : (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩],83,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩],43,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  (fangRankNineRaisedNeitherAt11At13component_69Block190 hcut01)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
  change (rawFangClosedBelow [(3, 4, false), (11, 1, false), (13, 1, false), (17, 1, false), (19, 1, false)] 83 4 (10 ^ 21)) → rawFangClosedBelow [(3, 3, false), (11, 1, false), (13, 1, false), (17, 1, false), (19, 1, false)] 43 4 (10 ^ 21)
  intro hcuts
  have hcut01 := box_closedBelow_iff_raw.mpr hcuts
  exact box_closedBelow_iff_raw.mp (fangRankNineRaisedNeitherAt11At13component_69_closed hcut01)
