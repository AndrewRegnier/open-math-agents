import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
  private theorem fangNineOnceNoAnchor1component_75Block0 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩],103,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 170 0x40349d8dca90edec5d502118003e20f00063b013ca9f39be08302a3f4d1ace95788fdefcce71d82ffa599cd040f9b03c81d00067201787100820e83e2b91bc781a50202a1860fc51200086e010604010403020006090104030903000b0f01010800810400104a0150c3debd5982edd902108803d90304008916cf9a80a9df17ffc0d1a193020eb003bf0304008904030acd91cd0efca3a9020291910fa0030400893a00150101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block1 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨29,1,false⟩,⟨89,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 323 0x40318e4dfd723abb6eb0214ec04870f00062c011df0c7bd05fcf4d90212d303eb03040089040301a27c008211e6bbc708f585fb0202e2b110dc26000b02a60105018b0103f31801e004028a02f502c40606050a0000000485039a028302db6903c232018c447804050c2600091b0101890200080a0101830201000004030800080101063e01055901070100065901ce5b1503c402a5029001b911080502001000064001810201e803dd3003c1113c2270302801080c1200145a0108018301018b7500820403008004030800010800810187020102a6029101fb2e06500739410a050200000181020386651818080801a101c90196301040403e010210057f0203000004030403084900070101062b0103e5de83068ec0870273bc09c50304008902e3caf1cb0388b0988f0250a5a45a86030400892500050101000403000000000700
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block2 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨89,1,false⟩,⟨97,2,true⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 186 0x403008004030000019b02010c000601a8010000040304000701920191020100000403070005018601850202ee0f03018c019a481860018a070a05018302030017000926016f02048f0296475148010801d0180d0a050200000000040300190005040108530102f605c4029d7201bb01ee120190602e02010c0000004706f10d03ec6d2501c3360282310a00000002e05d631702a903817e1e30010a360005010105080108008100000000010600810403090e00100101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block3 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨89,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block1 (.nil))
      15 193 0x403020005018f01070b017101000601c6010901000f018a0101c3f4ddcd028deeb6870288ac95e902d2a5eea3044a9707dc03040089000073021702e301ef01dc03ac01ae360108057102033300067f016f0201e301a1302d02be1e1a0b25310a056d02039d7a151e013f01e901e418010a056b020525000c2001000004030400050a01052201103c0104036b680082040300800403080001080081000000005fedaaaf2f8ed3c30243d807a7030400896b020100000403082f00120101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block4 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨89,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block3 (.cons fangNineOnceNoAnchor1component_75Block2 (.nil)))
      18 58 0x40302000658010106008100000600092a01051001102c01080e0101050081000500050401040309030014010105040104030800000000000800
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block5 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨29,1,true⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 302 0x40302000501ae01d401bb4d048f05c102842803422a121310000c0284010299028a31206002a101ef181301c60a0502120008029f010403080044049e01d80402ba01c75f127e253b0d0c00000003dc01c601b53a0e01bf66541255296d0c0000000c02cd02b80c557d01ef37300c01840c0c010e3f000a6f0108008103000d01c2016f0201e24401d701886001f07801d860610a050214000d7e01d401b65c0f01fa4001ea01b50c0c0e0005550101c12c0803cb3002c201806678610a0000004302f401a936243c01b1018f011f000b59010107008104030907000e4d010902ce01d83001ff02da019402cf011212010c1300053b01090000006d020100080005040104030800028b01e54901d828029c018b01c701ca010a1600090c016b0201030009010100040300000500
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block6 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨29,2,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 311 0x403020005019a010501890101850205ab0a4b0b0f2a028502a4600110000801ab010103a901fc180c02ad03029001d82401aa0a5a2a0b021000000002e00c3904d4186f06802400053a01099c5e069201f4555b04e8029d011e2c1000051501029504e5181904ad01822001a01f590810000501b501038806e3028e7a0101dc30010c000c1d010601b201054e011201b6010801a40101850203a002c62401b701f80f01d64801840d0a05018302030000667d01a002d80e05ce6e01d8180d0a2a00070e017f01000612010a6b01018702010000040308004c4a03f101f618018305a11d071d07486c230101100000005303019e03e703896406dc6030151b010c33000936010900000001830600051001018204020000010800817d0b000507017c0402000004030403080a000e010100040300000500
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block7 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨17,3,false⟩,⟨19,2,false⟩,⟨29,1,true⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 146 0x403040301ab0201b802d401aa028004d9019d0a018e32410a0501a70203000001a1023903ef03b31002ff01837a4002b4110a050235000612010c0101074b01083901a70201bf03d905280801dd02b3203933045f01010e0501a3020300000c01800199090e01c74c02854464781206010e000000040309000000019d0201003d0007060104030403080500120101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_75Block8 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨29,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block6 (.nil))
      13 225 0x67f01770100052001ab028d02d82437068512406201840c0f000b01ba017102010300066f010844017901000c01830175021d1d01bb426c1402f84820210e000643010700810300087f016f020184594862383533411a030a050210000e018d010403080073024302c5087701c91101c01701a8011400051801010800816f02038a019902e71b0c0c520e240d0a050216000a4d017502010004000504010403080001a602be112b02d5240c2c252718010c1400062001072a01710401000002ba743e01b301ec30513906010a13000512010901000e0101000403000000000700
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block9 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block5 (.nil))
      12 109 0x403040304001020010f6e0180040308007b020100007502010d001248017d0201000004030800790200000403780402000073023f28602c01b5447b1050490a05710203844f0418416801c728105048010c0504000004030403083d0009010106080104030200050101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block10 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨79,1,false⟩,⟨97,2,true⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 217 0x40300800400056001c70201b303a07d01ad028704f50148180d0a0501c502030018000701970101b7023a3d02ad0401985201c03e04070a0501b50201e31f01fe02a105b107019049080501b302052800061201000001a302010000018f02010c000668010183020100006a01860d019401bd03c277311e250a1500073501357c03d001ea7204bf221401997524010c000000010816000721010b440171020100040009290101060081040008280179020103000612010000040304000b0c010504010403090000000600080b016b02010300070101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block11 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨29,1,false⟩,⟨79,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 176 0x40304000a01c70102994e4922111b30590818181810090e1000054c014348701701b2311801900a000653013601cc02976c01eb0195454548366c3624130e00000006a603b701c31c397802ec4f3b0e0a00000002c94701ee301902e001e213306336000a190102931701a501b3019804b7073c0c010a10000f18010e3b010a250163040100000286019801c401dc1f6901bc048b0e040a1600050a010701010504010403090300060101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block12 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨29,1,false⟩,⟨79,1,false⟩,⟨89,1,false⟩],125,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 247 0x403040304030080232c02dc0904e801ca26028d06ab6c660501010e00000006af2301fd0a6701a901de1878018f01010c00000006ed4a5102c2019475029c0860610a43000701010e7301029b0200050801029a040204000601b90101ed0200066801ec01000668010801840105bb01c47a01930194018d52038001c03602090c00000008f10861028602a17e0b77305001807008070101102c00071701072f010801000c29010b2501df0100065301de040200054b01040302000506010b1c01052e01dd0201000400050401040309000107008108000c0101051301d50401000004030000000001bb020000040301ba040200001800
      (by decide) ⟨62, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block13 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨79,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block12 (.nil))
      14 299 0x73380392220b7b6103f7180b000501c80102bc03f34b01e1018301be016c483c0a030c0000000f4201c608e37e01802301180d22000501a201e802c67b5d018001c01848302f010e000536016b2f2d05ae3104cc01c030019001b906020c12000f01a801602107bf1b0902d303970a01ed01930c010c12000d01a9010108008104000a760101a30200061101a20402030006019c01019302030005018b019204020000019001c5029c0180280f01881008090a0000000d068009503f303116492200061f01964901ec4847113b180c0d0a0000002001c2227f083f091f01010a00000001ba2b02db224101b102a4092a00091e01091601281004ec02c503b301911f0a080d000801010504010403090300091201018904010000040308000701010004037d040100000800
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block14 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨79,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block9 (.cons fangNineOnceNoAnchor1component_75Block8 (.cons fangNineOnceNoAnchor1component_75Block7 (.cons fangNineOnceNoAnchor1component_75Block10 (.nil)))))
      20 204 0x40302000a04010801000501990110969cd110deb7dd02178304a7030400891100063301529af4bb31bebc91318ad4bf10ae9c9504158104890304008905e986e10ad7b5ad02038f9f11df27000c018301054901ecc1f302e0c6f7020192c70ae00d0005650105390106310109010005350101a5023103be03fd3e4808155008090a0501a302030000040309000000019d02010000040304030800040300800403083000090101071a01d592e7fd05b2c7ab99025aba9a5fca030400891300060801040302000f0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block15 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨79,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block14 (.cons fangNineOnceNoAnchor1component_75Block13 (.cons fangNineOnceNoAnchor1component_75Block11 (.nil))))
      17 174 0x17048f6402d90201bd04741e2901250c00000001b602c42f0844039c48100860174001090e00000002b73a01ca028c1102a32701ef070737000544010801000c1201040309000400064d01093f0193040100000403070007310185040100001101ac0904e20c661b1a01010a000000019c1a085e6b3b5c10080977090c230005080100000200060a0101070081000000070005040104030903000b140175020000040374040209000b0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_75Block16 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block4 (.cons fangNineOnceNoAnchor1component_75Block0 (.nil)))
      16 136 0x2b6c289ad01e1d5e1bf0206d6e918b0030500891400090a01074901064301018c750300064b0159889701619b08e10305008904030e0006220134a7dafd01819cb899023fd8078b0304008900000000160012320101040081040301817200820403000056d58b61e9cf0257f608b403040089040320000901010504010403070300100101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block17 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨29,1,true⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 127 0x403008004030807000666017701000923010f25010a29017501000617011075017d01000c270179020100007306000615010e4c017b020100000500083501770200000403760402000073024e0903a12f256808010805710201c2760805740197083325110a0504000004030403080004030834000e010100040300000500
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block18 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨29,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block17 (.nil))
      13 325 0x403019277008207000b5e013b02f401ad0302e604880c4626600b020c05018b020186039a13018b41090196038911371801c024010e2a00055401870201c604901902c9026501b25801822511000756010f028e018004030800018d02096b018901df1b03cd48100801c10a05018b0234111102d64402df685f01010a0504000001080081018502624f01f801e35103da664c7c010a050243000801b2010701ae010c65018f0202000501940108006e01b204f302d53d0c01b76c4812060d1200051601ca019501aa0190752e2c01af10018018010c00000001bf2601cf6801a802e303b30e6c010a00000019048e084801c501d33f01180183430101010e3b000b4501010500810400052101081f018904010000781d01ae06b30401f80601081100050801090100071c0101830401000004030403080b000e0101000403000000000700
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block19 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 168 0x18902010400065b0101a54e01ad01d10a3d06a30201be190a00001200076e0101830200060d010610017d0201000004030700097901064d01850201a179180c6706625d60180c0c30480c0b010112050200001a00084c013201c702a803c8121203ad018d01e81a121248483613101700060101050401040309030005260101810200050c010180040200007b07000507017a040200000403040308000403080e000c0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block20 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨29,2,false⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 158 0x4030080040005019a019b027901d525014f038f02dd6c483b0d010c0501970203000001931b00064a010648010e7b0156019205be540c019d25058f028b010a000000039a0505a03c6e03981d028d3001f030010c2500094801019d02010005000704010801000522010900000001970600060d019604020000018f0700050801018e040200000403040308000187020100000403081500100101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block21 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block19 (.nil))
      13 195 0x6400101070081018702380184260404870c038001a80c5b1130081018011005021e000601860101810201e419018e5101d94904e16308057f020300000403180007018101081b01bf04a60c02ae4f01c30190183021274817020e00001500064101890201000400050401054a01b256462902c23c5a570c60540d0c0e00054a01090000000183020100001b049f038101d802fc01f448240c010a1a000509010108008104000816017d020100000403040308000403080e000e010100040300000500
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block22 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨17,3,false⟩,⟨19,2,false⟩,⟨29,1,true⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 223 0x403040301cf0201000001bf01e101d603f11001bf03de04db08010a1c0007380101c1020f03ed02e83304d0019d01f00808010a0501bf02031800062901040305f190e902ea9c95021eec05c40f0015019c01085f01c902076d02bc019501bb04c02b65200602090c0501c7027c6176412573187060010a0501c502261003f3028f02aa44375e02010a050600000107008101bb025a018903b402ac0602ee104f01010a050200510007060104030403080001d6db8102879acd0235a407a2030400890591a7b7cb0fe4f6df8f0204ca94188e030400892b00150101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block23 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨29,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block22 (.nil))
      15 340 0x403040304030285020900051f0184040200000ee098a734f4d7bb0217fe04bd12000c39010291019300821cf0ffad4bada28705e3b389349fd5e30416de049e030400890dafdff70bbdb08b0203b08812bb2d000e028a0137a4c38caeb12cce8de9b2bd02098402d50304008901d3d183028ee3c70201abd20bd123000501b301090185010f03da02b4435e01c20f058d0382630a00000002a71b029c51028d250296018030507c0301010e002800063101067b0101c7020394038301ac01a4510802b011080501c5027f63018301d6019d06614040010a050400000108008101b9021a039101ac4e320182028501f70182010a050200000403040308000403008004030800748a8b01c8d9cf022fd606f0030400890eddacbdf90eebc6dee502048cba16e70304008975000c0101061a0102d7e5cdbb02ccf3f2bf0261f1eb63b7030400891400050101000403000000000700
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_75Block24 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨73,1,false⟩,⟨97,2,true⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 146 0x1990204b96c5c01960381020702d108050197021004f8029101ad02cb01e4180d08050424000651010189020100001b01c01401f33e4701e102ac0c010a00160005390102008103000e5101770201000002aa0b01ee654902af1d01f4081200052401072801051c010000000001bf02018803843a01b2246c24010a130007100104030403090004030909000e0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block25 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨73,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block18 (.cons fangNineOnceNoAnchor1component_75Block23 (.cons fangNineOnceNoAnchor1component_75Block21 (.cons fangNineOnceNoAnchor1component_75Block20 (.nil)))))
      17 120 0x4030200063b0101020081000006000525019b021b039975028901d25d2001c10805019702031400080601010800810000000001930a00062b0106450105230111410104030200062e016b0201000400072001690259150288791802950b01b4543c0c010c05020015000504010403080300100101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block26 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨29,1,false⟩,⟨73,1,false⟩,⟨89,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 316 0x1aa0303c201a928029c038b6d24010a1000077401234509d302c602a8019c134b0e180c0f000501ef013a019e3d04b901c21a029b5e03e76c6a030c000000058203ec06063901a54d03a5602402a00804010e2900093b010b02fd02cc039c01de02d76c02c4365b0a00000001040081010800811c000501b701050100070e010501a301010700810000000008000901b001ad04010000040307000701a2019b0401000058780185058e01ec3e1601c7051200052501064c028001b7244903c4571201c611140c0000002e03e203514104a80c01900c010a22000934014f03ec480c0c67433c019a60480c01b4020a0b010112000000039e4c4c01b7094802d402cc0c01b418010c2b000701010825010403090004030900080006150101910203000510019004020000040307000501010004030183040100000900
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block27 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨29,1,true⟩,⟨73,1,false⟩,⟨89,1,false⟩],231,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 246 0x4030200051901ab04010300057a010a01c501a1020200051001a004020000040307000965019f040100000b970504972d411e42480c0d0a000000019501fe03b20190018a3c03e801be0e0526000569018e029e04eb028d5f0125533017010e0005400107e44d039d3901c701a11101080d000d0196010901000c018a019b0401000001fe670202871803bc0f404d01f018010c00000003d301ec01cf0180019604a21801cc0c290005120104ff02ac1d01f50182266a08080d000d310102d40381018301ae2504c53a0c020e0007160103ea03e101983b01e62102c101b048010a1100180101000403029104010000040300000d00
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block28 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨29,1,false⟩,⟨73,1,false⟩,⟨89,1,false⟩],143,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 239 0x10700810400077401cb027b344f77078e1a01a80c04090a0501c7024a01d32202e81e180822048678481602010e0501c5020500000403040309001b028d01d702940305ac125a24250a0000000982019301d7018b03f10802e4028d02ff490a0000005303a5744f7807a70190240c010a68000f6201095601c3020200050e01c20402000004030700076701ab0401000003850201c22b386f01800f00060f01a80c453402b10192040108000000028b029a0c3e72690197263a18183030310e20000a0101050e0100010005040104030900010700810403090b000e0101000403019f040100000403000000000f00
      (by decide) ⟨71, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block29 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨73,1,false⟩,⟨89,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block26 (.nil))
      13 113 0x621010c7c016f02000004036e040209000a5d0100000200085b0101d50503080f6613201008081028090e100005200103ce096e019001d6374801080000007f64662d2803ac081c4819000914013a0a0801ce01aa58484e1e010a0d000d16010403040309000403090900100101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block30 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨73,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block25 (.cons fangNineOnceNoAnchor1component_75Block24 (.nil)))
      20 247 0x40302000601f4010080020005018d01f90100063301040300800403040303fc3504af63038f01be03be1308160006100104010008018301077d01df0201000004030700057101c30201fd02e0018b232a0294018419080501c1025e0182029f6e02803f03256b300c0d0c0501bf020500000103008101a90205825f573403bb01996c350c0748010c0501a70203470006400101970201f13f4b3d01c0770420244848490c05019502030000010600811d000721018d026101c301cb360c01e838601848302f01010e0502000004031a000617010181023d300301da0d410c0b01010a0502110005010105040104030800000000000800
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block31 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨73,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block30 (.cons fangNineOnceNoAnchor1component_75Block29 (.cons fangNineOnceNoAnchor1component_75Block28 (.cons fangNineOnceNoAnchor1component_75Block27 (.nil)))))
      22 207 0x40302000804010403008002b601c901ab32351c019030102a04e60190301008484830100602011600000001910197019705c103cf07075a605c04010c36000729014803ef5b7c015201fe1f0594360a0000003d019d028101ef2b04ed2f01c402a0090a0000002500052f010501000a5d010a5501038d040100000403000002b90c00050f0102b80200060f0101e7020300050c01e604020300082901018f040100000000630245243a4e02010605610203000001050081010700811f0007010105040104030903000a0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_75Block32 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨29,2,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],161,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 272 0x5812b048c05b26c01dd140409040a0000004a3f01d005df3101c304fe5a1f24051804090e00000005801a305701f903a101240c7f712f01010e0000003d00090c010501000601ab010501c201ef04010000040302b601aa02b648751c1603080000006403f5120802c901af0a26106f28020c000000019b7803b31d036502ba019901a81d03010c3b00092a0109e4029c2101a938125402b82e330a0000002c05ea3101b20388018264605f020a2100094401029804f801d602101b0702b61e02e278601001f701011000000002c9089801f8039f15167d4810090a2900081c01080081000000000403090a001001010001e50300061101e4040200050901000001c7020000040301c6040200000f00
      (by decide) ⟨80, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block33 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨29,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],113,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block32 (.nil))
      14 212 0x1fa64038901471202ca786c4812037b4e0c110101150005019501ad3e02af10240c0c69029760480c6c540b02101300091d0102ce08019c22028302af03dd0c44700c01110007018001073f01040302000e710101bb02563f4a02c21f3c4801970195021616020c0c01911005020000083c5402bd1601be03bf19082800054d01090002832464019901da540c05a03016020c224a074d0b0212000000010700812000072501fd01d5140204184d059b0c0c60610c0f000f0101091001b5040100000403070005010100040301a1040100000900
      (by decide) ⟨56, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block34 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨29,2,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],179,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 246 0x40304030401bc03a86401aa10029201a10195019018781204321a000701b401029c03091a02f202a6018004e001e02018090c13000d7201029b020300056d019a0402000021068d300e02ca01d1029324483b0d4601020e00000006bb028c300e4904c905018901ac4630310c2d000730014558039701a1018201d8028b03c40102a016330c0000006801ad01d702ee04db2c02e9019001bd640a29001050019901000650016201f11810086a2b056c01aa431d1848481601021200000003af5f180802bb6f761a46601e0101010e29000d12010901000e0101000403028b040100000403000001e3020000040301e2040200001a00
      (by decide) ⟨89, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block35 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨29,1,true⟩,⟨73,1,false⟩,⟨79,1,false⟩],339,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 251 0x40304030403029e2a04c9546b03bf1008303858060216000701ed010b029301d101d801d201912302fc01a001c030010c150006019401ec06a73304ca01db402008610b2c0e4a0602011014000a0101144501e3040103000501b6018003d804cb1603be018201fe0c0c06424814280d0e1500066601997601cb5405895801ad6248010a0e000b0101092901e104010000040301c00407b10284071e01c001d00c050a170005090101040081000000000800054801d7040100000e019f5401dc03f13f18082b0558090c150005180102b80401d22e5a0801a54d02be08383030010e13001201010003bb030005080103ba04020000040300000a00
      (by decide) ⟨169, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block36 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],113,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block34 (.cons fangNineOnceNoAnchor1component_75Block35 (.nil)))
      16 195 0x40302000c04010403008004000e4c010781040104000601ba0104ad020300051401ac04020300082f0102d30200062f0104036801c301a502ef05dc03a9050208100009670100000003000c1401dd040100000403090009000b6c01d504010000341e01ce04ff482b05230d010a00000003c729019d1f3602cf452110090a0000001c2e0f6f01fc08038903200301010c35000c1201070081040309000000090008170101cd020300051201cc040200000403070007010100040301b3040100000900
      (by decide) ⟨56, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block37 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 217 0x1af0b4101cf4701944802a1080000005323616f049c038a11050e011c0005019a018701b76701c30187603101fb24010e00056301f5321601a9612d4a5808010a00000044019d1f01ac3c2701aa0180081c000f0195011571010d51016b040100003802ac7902dd0c7d1f7812070a00000003b34723241d0702c41e019d6524010c00000002b901b55d325c7c5502d501060a00000001b4019101ed02ac5011064400090101090e01053901000002000e2501080b015f04010300050101050a01101401010700810403040309000403090d00060101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block38 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block31 (.cons fangNineOnceNoAnchor1component_75Block37 (.cons fangNineOnceNoAnchor1component_75Block36 (.cons fangNineOnceNoAnchor1component_75Block33 (.nil)))))
      17 179 0x4f01c4058704b712341f4f24130a00000001080081000000000107008104030920000701010511018f040100040005740101830200000403018204020000403b3d3b780321010b010a18000542010900430603ea3503c20e2e0e08000000019d546701a70902ac0506bf0f14011212010e230017010108300171040100000000070006020104030900040300000009000925016d02010000040300800900061301060601040308000403080700080101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block39 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨29,1,true⟩,⟨71,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 136 0x40300000183020108000a6b0101a9019d03cb03a3762646610800000002ad028b7f0943029403a00a01c20d0a20000b1e017f020100007902070017500101810201d40c0c052c5d019248300c6107280b0101100502001900050401062001000000007d02000004037c0402000000000403770401000004030403080004030821000c0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_75Block40 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨29,2,false⟩,⟨71,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 330 0x403008004000501a8019e022804a32102a901ef18019c6c180d0c00000007a77902820902a602b601997e621c040125000501fe01077c010000010700810000019502010000018d0223028602977308048d01cb501d010a05018b0206e0019801b01e491f250b601108010c050436000801d2010403008004000b01d8010901ae010000019702048f01e64501c84101a13601842401b424010c050200001c0005019a01080081030005018601910100050186019702963e01d71c01c82f480f0901e3020c00000001e003dd03050b18038706133530100197020e00000001cb4501a01001e8048f01d207080000000d0a0602c0374018028401846040186840180601021251000b470106dd01a72501ee03bc3f5f05130c2401b50c1200070a010901000722010403018904050005100104030800010500810183020100000403081100100101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block41 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨29,1,false⟩,⟨71,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block39 (.cons fangNineOnceNoAnchor1component_75Block40 (.nil)))
      12 232 0x403019c7a0082070008018b010904ed018d0284712106eb46260d0005140107f74001af01de01a903ba01880701010a11000a0193019502010000018d0204865b01cc0c265d3002e948185301850b020e05018b0202b90390180c0201d901d56c29051a180c6c6b021005043600074a01060198011101840105018001800100065601090100062c01810205ed050e716801bf654301a80c0c010c050200007d170014400101850201a401b103f0018602922d690c3c1236486c010e0501830203000004030821000522017f020100007b0201000004030403080f000e0101000403000000000700
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block42 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨71,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 186 0x19102010400077801db510502b302d72402f713486c24010c00000000140007018c01018b0201f802b301c03d2f134d18485f01010c050189020300000185023c0101ad33039848144a02010a0501832d00062701096e01064d018d020199019601d603df205408050805018b0203000016000845015903e02027058f1b0609000b0101051d01870401000004030008000504010403090300051b01018102000508010180040200000403040308000403080f000c0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block43 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨29,2,false⟩,⟨71,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 165 0x40300800400056101a502587f03eb3c03ef5a0324241830018c04010e0501a30203001a00054501019b025e01bb0d01843c0c02260498246c4305490e0502000004031b00061e010601010a1e01000001a70400084c01053e0105008100000006000824019f0401000003e501cc1a02ac7501911f056c355b010c1600050801090100051c0104030197040500050c0104030800018f020100000403080d00100101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block44 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨71,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block42 (.nil))
      12 168 0x40302000551018f0201eb01a61a01ce231e1902f830310a05018b1400057a01080081030007200187020103000a7f01127d01019102010000060008610101e601bf180c31302d03bd01019018100847195f010112170007530109000000018b02019401fb084101c205134c0110104020180601010112050189020300000185026f0396019b1b22403e03080501830203000004030403080004030842000e010100040300000500
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block45 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨17,3,false⟩,⟨19,2,false⟩,⟨29,1,true⟩,⟨71,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 197 0x52a0104008101e10204b804914a029202930180541c10010a0501df0203000001cf020121000644010403019f027106fd01b6039c019e1301b80510310a05019d02031a0005300193020103001c0101084601010700810000040301d90401000001c90201c502c92001b0086b029701b61060025607020e0501c702019f01866e7a02d3039301a80230010a0501c50205003f0007060104030403080074d4a30136e407af0305008907c4dcb5850b8ac5d1810204dad518ba030400892600150101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block46 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨29,1,false⟩,⟨71,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block45 (.nil))
      15 333 0x403040304030600051e01a104010000589d8924cca6b50218d504c511000c350102b10197008204032bd4cba312c392870216f604a515000614010d8eba990fbcc5850203bc9d12dc0e000e028e012d9da786b8d133b0f48a89dd0209c602df0304008901d7e5c307bcfba70201b5b90bfb23000501b80109018e010108008101d70203ab0e322102ee01f15c1c07020a0501d30203000005aa019c0c0901a2028401a01701ee7801a81701010e000000028703ae5978018501d202e544407010450005160101a501f805a601ea46028d0303e010440c010c13000b510101c7025502f9114001c702f9065a20410a0501c502030000040304030800040300800403080032e5c101318206fc030500890ecfe7acf70ad1f5c2cb02049b9d17900304008946000c010106190103a78e81d554cfcd910264d2e564e9030400891300050101000403000000000700
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block47 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨71,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block41 (.nil))
      12 155 0x6f0202d901962f2701a301c71001d8028d020a130008710105847f7a19500294019c3c12010a00000002bb1b01c002bd018702a901871a376c5a130c0000005e4b03937b4b263204a220050a000000010600813b00060f010108008100006b020109000835010403090000006d020401c718121267028d24180c7f120c0502001a0007040108000403040008010106080104030200050101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_75Block48 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨29,1,false⟩,⟨71,1,false⟩,⟨97,2,true⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 80 0x2f62a2d029c029f01881112242424490c000000001900113c0101080081000500092601062001081e01019b03a1164c01bf01ce01cf02fb080f000601010504010403090300100101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block49 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨71,1,false⟩,⟨97,2,true⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 249 0x403008004030600067c010293040300050180010901f901f50204ac01ea02c56b2d2a01f61b48010a0501f10202a7023d1301cb01954301902e1b0a0501ef02052900093e01d102010300053601d34501ce02cf04660c0c06ec244801910c000000232a02e702d601f4049c2c306001b40b020c26000b5401052301b30100087b0101a1021a3f01884f026d6b019103d3250a05021300075801b74c531702fe48481106020a000000485703a102e93301db4562240703010c1f000b29010403090001f56201c2018f49241202ba01c25601d82401b47e0c040102121e00090101070e01950201000004030700050101000187020100000700
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block50 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨71,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block49 (.cons fangNineOnceNoAnchor1component_75Block48 (.nil)))
      19 136 0x403040308000192100708eb0c03fe01b46501b5070a000000010500811d00075801a102010300060c01019102010400060801050101050401063e012b1a0c6d01aa787a1f0c01b40b0c010f0005160103d1038201982e069f2f12121b55173f12010e13000d1401010200810403090700090101080b017d02010300070101050401040308000400
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block51 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨29,1,true⟩,⟨71,1,false⟩,⟨89,1,false⟩],139,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 211 0x18801e5029801b6511761480c0d0a0000007f01a1018901ee300291018801df2401c611020c00000005aa0c018501c1654409300c0601963800052d012901b701a7018f02ab059969710d000c4f012503840101e8460e0e049a01c017010f0005520106fd4402f502fc3030070251070a0000007901a501fb04a002c35906030800000003c7022f0188029902c4018e01960830000d1f0103c22c2401dc019602ae480b4901d824010c12000d1d0109854507a0062b6503e403a51901df0a1000120101000403019904010000040300000d00
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block52 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨29,1,false⟩,⟨71,1,false⟩,⟨89,1,false⟩],101,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 230 0x1b018b1e01e73b0c01e701a5182c640d100005019e018c24018401823303c301d6480401d50a0000005d02f401a44b3001f3019e02bf24055e3930010e00000002a003b4246803a101a10f180c018e02010c00000001b320039701b110201001b903e7302001a028070101100000005900090c0108008103000815010107008104000b76010b400173040100003c6a14340c019c180c0c1838110c1300084c0101835401800968060a080a00051601000022761b463f332d11080b000b240108220101ab47018002b904cd15603236510f0d0c11000801010504010403090300100101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block53 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨29,1,false⟩,⟨71,1,false⟩,⟨89,1,false⟩],153,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 265 0x4030200080401040300800400052d01e10100052d01df01df02d901e51e6e51655301ad20010c11000601010f01860103d3040104000601f00102e30200060801e2040200060701d301000601d001d201000601d001067a0100000200101001074001c3040103000501aa018001a86e04ef0808039a3e5401940a16105040380701011200000005bd1702af501a2652441a26000d5701056a01bd04010300057501e701bc02f30b10082505c25f02180e00051b0101080081000001d103b2151901ad01d5039810020501010c18000514013105d15401a003ce02c2483a0e010a0f001a01010002b1030005080102b0040300050b010000000001fd020000040301fc040200001100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block54 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨71,1,false⟩,⟨89,1,false⟩],101,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block53 (.nil))
      14 257 0x40304030905000501f2010601010a0e01010500810400054e01db040100001301ba038e01910c04ad371449030a00000003d70291203b029001843e09192400051101075b2002f101b91601a0140c0c00067b010c018f01d301000601b901d20402000501b10107019601b704010300061f015f039724120601b0028c01902424044427213609060201011419000701010a540102fe31367e3e01db0283090f7860010c000000059f03cc01b101d03701eb044818010a23000b1a01a93602da03921f7c01e913010a0d00050101072a0107008100040005040104030903000b0101051501a9040100000403070005010100019902000004030198040200000e00
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block55 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨71,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 58 0x10502000a3b0103b0475601a86b01a001ac5d0386320a10000b010111180105008103000b140105040104030900010700810800110101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_75Block56 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨71,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block55 (.cons fangNineOnceNoAnchor1component_75Block54 (.cons fangNineOnceNoAnchor1component_75Block52 (.cons fangNineOnceNoAnchor1component_75Block51 (.nil)))))
      17 258 0x2a1150ae301c7106673018a06010a000000068d2101b61008136a05bc0f18786d0c000000730488019025068b2424463201910a34000501010501bc01040100057f01c10206c3442101b701cb01ef018325080501bf0203000002ce03a30c01a902ae5e74018d061802881112020e00000006f56502d6463f5d019e253f071a3d00051c010105020006460124018b01de03f70f01960b0416020c010c11000931016e028103a2041901e21202b3029402ad0a00000001020081001900070a01040309000108008108000c0101051101b9040100000403000001a50b00060f01a40100060f01018b0200000403018a04020b00070101000403650401000000000a00
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block57 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨29,1,false⟩,⟨71,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 208 0x701a7018f019f2001eb385701d05001840803b4010c120013420100007102000004037004020000752501cc2f01d82d030c722a0190010c00000001a05c02b101b42401f13a1a082d000c01010504010403090003f82b01b74e037b01d84812125b7d6c6d0e00000003fb250801d9038c019b183c0c010a00000002e16c019f6e5902b001ff387c250a003b00092001a401a0018f0c018501e30c01ba1260540d0c1200053301081f010191059e2401a802ee01ba017407150a00000001080081170011010100040363040100000800
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block58 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨29,1,false⟩,⟨71,1,false⟩,⟨79,1,false⟩],119,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 265 0x4031d02b9048f1804f5671d4f18030902940b020e000000010500811c00055601040081000005000a120102870401000004030800060101061d014901f4028301b001fc0396051b5e010a0000001300063801040309030010019b01fb0100061101fa010008019b0101d70200060801d6040200060182010800810300077101cb0201937e01a32a0c3f01b43948300c019b01010e0501c7021701d458019d1304a917260c010a0501c502050000040304030900040309000188029517190c36091c01d148300c0c4828080c0a0102140000004d4f3101ee7802bb01810108090a61000b0101051301c30100061301c2040200050b010000000001ad020000040301ac040200001100
      (by decide) ⟨59, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block59 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨71,1,false⟩,⟨79,1,false⟩],193,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 219 0x4030200055d01f30100065d01f20100055d019803c554485c01ab78312905010d000513016d4e5601e5018003ac2014603709010c10000722011e1c01b901f1190c0393018f0678540b01010e13000a530116510102b64a02893501a2019203a202ad080000007c06a002bb2527141b1004020a1f00071c016c026d1405df011c01a912010a0d000821010a5501e90100065501e8040203000501010d0c01000000030005040104030900013e018f01ba260360081d0802020c130006180107008103001301010001df030005080101de04020000040300000a00
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block60 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨29,1,false⟩,⟨71,1,false⟩,⟨79,1,false⟩],193,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 194 0x4030403008006000874010856010a0100067c010ad20200083f0105c3020005080105c20402000006000502010304c808c0103103a2441f0908010a0f00051c01010300810400051d01e70100063d01e6040200053501114f01cf0100074f0180040300800500091b01d104010300050701d3020200050c01d204020300091e01bd04010300071401a5040103000d01010004030493040100000403000000000387020000040303860401c5020579177901bb4c01bb0b750b05010c050400002f00
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block61 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨71,1,false⟩,⟨79,1,false⟩],119,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block58 (.cons fangNineOnceNoAnchor1component_75Block60 (.cons fangNineOnceNoAnchor1component_75Block59 (.nil))))
      16 283 0x403040301dc01d5019401ba30019e2402e401c03e6c2807020e00000001bb03860399147004d82001a01c441f020c2f000901010b5901bb04010000029d05a6557901c8028e0601da1e2a6c2301010e0000006302c0047a019902d00c05f83830600190240b0130000b01ca0102bd020300051601bc04020300051c0108008103000a1c0102a902000d6201f7040103000b4601c101000554019d225a01eb7d47361348010a0c00077b01018d059305317302fb632803bf010a0f0006470107008103000e5d01070e01970401000004030700063f0101890401000001822a022010082365200f0108380804020102121a00071a0101b3561006124b01ba7f1a125a0a2c0c060110130008010105040104030903000e0101000100
      (by decide) ⟨59, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block62 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨71,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block56 (.cons fangNineOnceNoAnchor1component_75Block50 (.cons fangNineOnceNoAnchor1component_75Block47 (.cons fangNineOnceNoAnchor1component_75Block46 (.cons fangNineOnceNoAnchor1component_75Block44 (.cons fangNineOnceNoAnchor1component_75Block43 (.nil)))))))
      25 124 0x602010a019e01710201030005018f018001000648010a6901060801085701090100063101a50201812203e5392b11058f5808010a0501a30203000005b102284903eb01f97f0222000e3001019b0202e419614710081b03886d1820585f020e05020017000706010403040308050013150104030200170101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block63 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨29,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 207 0x4e0641018901d3019175025f01d5040f00052401060401c56901ba02a6496b02c40d00052301023f02814301fd5f7e662f0c310d000501a00101b32101875501877c380602010a0e00052c0109019501c0018701ce450c03b06c18019f533a01906c250e00000017000616010b730105060100000107008104030909000d2b017f0100055f017e040203000815011004983401cc019d02ba3119080d000f200102a502d220385803e001bf61433518010c11001201010504010403090300060101006f02000004036e040200000c00
      (by decide) ⟨42, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_75Block64 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block63 (.nil))
      14 133 0xa5e54333001aa160108000000382301c55e018c33246c019319000a1f01083a018b01ea018901fa517c04a3040c0d000d3b012e02b101a37d48361242019c380a483601a2029d02010112180007180101c003a1018c02d62028019e029b09010a11000b01010a0e0101070081000500050401040309030010010100040355040100000800
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block65 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨29,1,true⟩,⟨71,1,false⟩,⟨73,1,false⟩],209,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 246 0x19a03cb019f02c42604d801f4112601fc0a00000007ff2c01d07702bf0f0101b801c61212010c27000959016e6902a07603d05e01aa01fa26110e000673010001000d4501028d020005018b01028c0402000001d107071301ef02a0170c0c60540b01010e0000000e02920701b3614f05fe190827000c46010400810004000e7501ff0401000002e601be616802ca6d01aa1f0c0b01010c0000000196048604038118029f3004080d0a00002a0009310101080081040008300101ff020300052e01fe0402000005d030102e2c01a801b901ce5b0d0a00000000180005040104030903000a010100040301f304010000040300000d00
      (by decide) ⟨104, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block66 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨29,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩],135,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 305 0x4113147c019001b401a00101f718019a030c00000001980185445e260c4f02991410186a260b0101100000003f2102f0093e4b019701be02010a000000056d029b187d6a612018018007020c0000002867377d61692701fc019018019c010c5f001158012c030901b701ed0c7504f30196070a0f0009380108018d0110495605d37e01a201d801080c000801b201d12e01d41a01b11278028f059f367e6a02110013018b01070e01b30401030006018e01050180019f040100003b01e7012a02821d013a0e0c0c010c00000002f92f2615013b490108000000019402956f282b16062d0009380104030403090004030900039a01d6043303bc3a5b0a1a250a00000001af01e407019041767f57134e01a501f31b010e2f0012010100019503000508010194040200000403000000000c00
      (by decide) ⟨67, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block67 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨29,2,false⟩,⟨71,1,false⟩,⟨73,1,false⟩],241,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 262 0x403040303e10600064401e0040200001f02af01bf02028e02186b04b647180188403808011000000001c50f6003b50a059303f00604010a2d001001ce01d3010006019701d20402030007380101c001c3590402f70180402f01240c04c001853b301b090c606030240802031a20000e3001d304010300050196018003e02401f0071b0c321902d0018f0c01eb650c01c0611018000b0101052f01d1040100000702b303c41e0218081b03fd280180201839080740202001141e000a3701b90100063701b804020000600c01b401ce7c7401a002e02018487808010e0019000625010901000e01010003ad030005080103ac04020000040300000000040302cb040100001400
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block68 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨29,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩],241,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block67 (.nil))
      13 124 0x4030200076a01c3040103000d34010a6e0101080081040008010113260102c30200061901c2010006190101080081040006150102b1020300051001b00402000004030700093101af04010000322a03b401ad2f6206815315040a130006010105040104030903000c0101000403029f040100000403000000000f00
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block69 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩],135,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block66 (.cons fangNineOnceNoAnchor1component_75Block65 (.nil)))
      15 307 0x40300802601e302019b6b04dc03dc6c660712000a01ab0107018d01e9010006029a01e80402030005028901801902e003aa02cd04028502ab694e6c64090c00000005fe28310d01e205db56540c603001840c010e00002b00096101096301e7040100006c02981d03985c2501ff0398018721181500056101076a079603ef02cc25018f0b0800000003ab5e05940d018403b30c0d081d00096b0102ae038d04fd02db0418150c3f010a0010000501880105008103000b6101e10401000059019002ca5f206903e738181038130005140101d401d5504001c02b09048c406020010c0000001005de01c76d0701810190241854245715010e27000b160109000102008106000c0101051101d1040100000403000002930b00050f0102920200060f0101d1020000040301d00402000000000f00
      (by decide) ⟨67, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block70 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block69 (.cons fangNineOnceNoAnchor1component_75Block68 (.nil)))
      17 177 0x4030400062a011481040a8305000501a6010a01000557010802010a3501092f01e1040103000e19010beb020300051601ea040203000916018001000816010bd304010400053a0180040300000500085c010af10401000009ed0800061701ec0100084301063d01099102000508010990040300050b0100000000058b0600051901058a0402cb020100040302c504040000000001f1021500050c01f0040203000501010004030187040100000900
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block71 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨71,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block62 (.cons fangNineOnceNoAnchor1component_75Block57 (.cons fangNineOnceNoAnchor1component_75Block61 (.nil))))
      16 143 0x7702000004037604020900050101050a010a018b010a01ec03fb02f803b3012f060800000003a11402f67a5f01a12406070502fa2412010e00000002dd01e27c0424019905018e60010a35000a3f01cb6a4f0289018f24615f2a6c6c010c0f0009180104c013727202fc01f51301d71b010a0f000a01010d1a01010500810403040309000403090d000c0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_75Block72 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨71,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block71 (.cons fangNineOnceNoAnchor1component_75Block70 (.cons fangNineOnceNoAnchor1component_75Block64 (.nil))))
      17 126 0x2611052b0b14010838200828300e0102101100076b010107008104000660010606010403090004030900102d1f028a1601b429436c180c010c000000734302dc020f0299121308000000018702bf2d6146010301080000000a3801c00a01f74e242001b7020a0000001701a56901f21376401808010a5400220101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block73 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨29,2,false⟩,⟨61,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 158 0x40302000565010700816d02018603a1049a01ad180199100908056b0216000733016f0205fa4a04a94a627d020606010a056d02031300062e01294f01cf3d029b028506f90b00075f0104030200094601083a016d0100083b01010800810000029d53019501f701a26d01e6018102b101c80a00000014039603fd1e1d0202af03ae0800002b000713016b02010004000504010403080300060101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block74 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨29,2,false⟩,⟨61,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 305 0x4e604832403d04536240f01c90a02070c11000801ae019501000701ae010501a40182019601db51019401a3042448490a05018b0203000004033e77048603a601c401e4028f350101a236010c00000003dc01e0062b08029201f801b7019b012c050c4100090194010552010700810000018902019402cf3c0c0378415f7118019c010c05021a000801ab0101810201d95d02e64c2d2412029156496c36247e1e3c1102120502001c0006018e010d018c01018f0201000006000872014c01c002953201b401e0019901b42301090a0c00000002c2633a180c4c3302f924180c6c24010e000000002b00062a01052601050d010523018a04020000018b029d019f341a01cf240c018f020a1500050801090100071e010183040100000403040308000403080f000c010100040300000500
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block75 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨17,1,true⟩,⟨19,3,false⟩,⟨29,1,true⟩,⟨61,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 151 0x1bb020100000600097d01d801ca01ea363901b701c6480c01b4120501010e00000001a40184615f642203aa6a4e1860610c2700070101052401075d0101b10267400394380c01bf6f0e02010a05021200083e0104030900000001a7020903ba281b443901b03008483e0101010e0502000004030403082300060a019d0201000004030800018702010000000004031300110101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block76 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨29,1,true⟩,⟨61,2,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 250 0x7410107008101bb02048401f80401d501a562111b3401a818010c0502000001af026927018801c002e86a6e015f610a0501ad020332000701af010801a90182fcedc2fb018fde93deff020ff303fc0304008914001401b2017503bb334303af02dc1246025b41070c00001200063a01bf020103000679013219202704d248121803aa6c48126660120c0502120016000a1001040301b5040100000403090b0005540101ab020e01bb02ac2a7b7e02c10b01010a0501a70201b401b4780f01ca34385f0c5446030c05040000040304030800019f0205df1102ce01845d01a2126d6b010a05020000040308480005040104030200130101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block77 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨17,1,true⟩,⟨19,3,false⟩,⟨29,2,false⟩,⟨61,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 86 0x52e010504010403090001070600091001df0201000001080081090006300101cf020100050007060104030403080001a102010000040301f8f3db71889f021f8005e1030400891e0006080104030200110101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block78 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨29,2,false⟩,⟨61,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block77 (.nil))
      18 230 0x40302000659013b6b3d02967801a201f3019030180b020c1100050c01066501072b01e50401000001f17b71029f5401b5180c02c902bf6c48180c6c600b02121d000901bf01057801d3040100040009060106530101a2018e0082060011019b0106410105008101e70205844826019202b90283450323020a0501e50203be03913101ef02bb01ba3d020b020a0501e302052e00053601073201090100053d0101d90200060d01d80402000001c9070005080101c80402000004030800051401b90201000004030800040304030080040308000191020117000c0e0104030200150101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block79 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨29,1,false⟩,⟨61,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block76 (.cons fangNineOnceNoAnchor1component_75Block75 (.cons fangNineOnceNoAnchor1component_75Block78 (.nil))))
      15 177 0x403000001b7022302aa09260c03980c4f4b030a0501b502421a02ac3f019201a559018008050427000a0182011a04b00c0182560e7a0206010a0d00050801090100083e01ad040100003a54763501f103941801820e010a00000002b709544001832e01a201082200095e010107008104030907000b480101a30401000004030800081a010199026203864a0398052c770108050200110007040108010005040104030200150101000403000000000700
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_75Block80 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨61,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 152 0x1cf02000b019701055c01090100054601018c01ca01a920019d018a03aa48580602010c13000d01820101c3020300052501c20402000004c901018e4602d0028c019e24542d03010c170005080109010007490101b5040300053301091d01a90216019018267d01de0191220c0d0a050212000a1401019102010000018d0201000b00050401040308030007090104030200110101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block81 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨61,2,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 217 0x1d9020100000600050186010700810300057201cd040100004c01d804831202cb01a85f24180c380709115b230101120000004603990c4501a03001dc4f482a06240c010e31000901a001033e4404d624038c01d82b412c0937241000057501039005a301a2019a02f001b4137d36130a000013000f650101bf040300050c01052e01b1020100000403080800073d0101970202d001d301d20846028d01c0019108050214000531018004030800018601e303ce01c603b4153e01b7019024487e12010e1b000510010901000d0f0104030200110101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block82 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨61,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block80 (.nil))
      16 184 0x1d7022901f9028e01ec4301a61a01c1080501d314000d6001cb0100060801ca04020005290101080081040007019201086c01bd02744d029208527e3070104020210c0502000004031600092001af027a7503b003b260240d01b102010a0501ad0203001600050401053f01da049501960c0c4f018803f9181167302f020e000000604d0181028d6503d90490540c010a250006010107120101950201000004030403080001080081100006080104030200130101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block83 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨29,2,false⟩,⟨61,1,true⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 260 0x601a9010900059605e701b301aa01ce7d23030810000551010606010d7401fb020200057b01fa040200004101f819029a01f202ff2448018a0501010c00000001941b02ca3c60181008651202b960181830302c020102143200054301053101cd038801e201c201d73101b4180c010a0000004d01d72a02f203d201b10381601c050a000000010800812a0007340107008103000a780101e5040300052601040308005e0299019e01c302ac068f6c01830c020a1500094c0101d1020100000600051d01af022a4301c702f201385801080501ad10000c1d01019f0202fc01de04a001c358060605019d020313000514018004030804000d0f01040302000f0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block84 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨29,2,false⟩,⟨61,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block83 (.nil))
      19 228 0x53e01062101050081000400051b0107019a0187010005080102860200061701090001070081000001f10a0005080101f004020000040308000601b8010403080001b50202b801c001cd2e019101f201ca6018010a0501b31b00060193015a01a5018604b501c0201804d901af019828202e724020180402010101161e00070f0101a3020104000d0e010530010e01010526018603f70190241801a963038801902405674527180a010212000000041c0005240100000000028d02018e019a01e10e01d702b625246c48420501010e050287020300210005040104030800000000000800
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block85 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨17,2,true⟩,⟨19,2,true⟩,⟨29,1,true⟩,⟨61,1,true⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 203 0x4035b01ab02cb05db0c722a4206010a10000b0101053b019b0401000001ad5b01c71002d001d301a509120006130105e43d03fc03812101f101b60b080e000d5b01038d0200000403038c04020000038601c012063105e13019081900053001090100054601090003f4029902d002aa741606010800000001be03981001b102e324382438050a2100070901124c01040302db04050005160108140106280102af02010005000504010403080002ceedc78d03fdcc99e90208bc8a20e50304008904031a000f0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block86 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨17,2,true⟩,⟨19,3,false⟩,⟨29,1,true⟩,⟨61,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 180 0xa60012e1e03d105ac10097b018001b80d000b2b010a01ae0103a3040300057e0105ad0501991b01d5019422048538090a1000050901010400810400066f0102ed020005080102ec04020005000906010403080300056c0101f10201fa02ef3a028e01de01c702cb01c010010a0501ef1800071c01d5024e4d0180038c1003c11006102807020c0501d302031700050801bd02010000040301b10201000001ab020111000a010112140104030200110101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block87 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨17,3,false⟩,⟨19,2,true⟩,⟨29,1,true⟩,⟨61,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 112 0x85501213001c302d51a7d501068010a0d000733010657010c1f0103ad020005080103ac04020400061a01040302000e520102f304010005000b060108000403040301d70800070801bf0201000004030103008101b30201000001ad020115000a010112140104030200110101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_75Block88 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨29,1,true⟩,⟨61,2,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 208 0x2bfddb8b34e48e8f020eba03b0030400891790ebdfabb923f9cdbb8aa5020cf8039803040089260006018e0106d104dc01a43d52019d2501a70c0d0a10000519017b7b01c44d018f0c5904bb325e300c54780c0d1014000b470103bb020005470103ba0402000018550402e101e41b5b4001ae1e18010c1600051f0101d1068729070c0c0394432e01830190300c0c48780c0a0201141a000b3a0102ff020005080102fe040200050007060104030403080001b0facff0f123b28ffcfd0211e204990304008904031c00150101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block89 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨29,2,false⟩,⟨61,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 185 0x4030403040306cd020900053501cc040200000500057401870100052b010323c3d0cb26c084af021b9704f30304008912001001a501040306a70401000004f30a00064401f20402000025dad5d96cc992cb53b7aee51be7e4f704199b04d1030400891e0006010108340108170105d7020005080105d60200081901008004030400054401c10100060801c004020004000706010403040308000faeb2f106e1b4dd0225b0068b030400890403190017010100040300000500
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block90 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨29,1,false⟩,⟨61,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block82 (.cons fangNineOnceNoAnchor1component_75Block81 (.cons fangNineOnceNoAnchor1component_75Block84 (.nil))))
      14 243 0x4030200070280019945068b7f03fc0d6902c106010a0e00095c010a4e01028b0401000001f5020900054d01f4040203000e01bf0102859485d69f02a5b487a993020bd203b311001e01bb01070182010501af0101d50401000016068c310302a00d029a01a502f001b46c2301010e000000019303d02102d7049201f00f0230010a2e0009690101c70205ea01a4019945030190167a2e030a0501c50201e4019e01ad01c0018b6a03a60523250b0e0c0501c10201a501e202ef02d1019456641e18010a05060040000706010403040308000191d29303d8b9b70213ee04b80304008904031900150101000403000000000700
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block91 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block79 (.cons fangNineOnceNoAnchor1component_75Block74 (.nil)))
      12 123 0x2e301c0019f01b7692f36127e1212010c1100090182017f01000c2d0105200175020103000b4f010d51017b02010000050007360105400177040100007302019754051740080d0f0c1c04010c0571021a01845370182810011f210a05040000040304030800040308310007010106080104030200050101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block92 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block91 (.cons fangNineOnceNoAnchor1component_75Block90 (.cons fangNineOnceNoAnchor1component_75Block89 (.cons fangNineOnceNoAnchor1component_75Block88 (.cons fangNineOnceNoAnchor1component_75Block86 (.cons fangNineOnceNoAnchor1component_75Block85 (.cons fangNineOnceNoAnchor1component_75Block87 (.nil))))))))
      17 111 0x4030200070c01c70100060c01055d01870401000005000602010767010f390103eb0486018b028901e2487401f43c0d0a110005190118049002961b03e201e601c80c54483c0507010e14000601010b180103bf0401000500050401040308000400080a0104030200070101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block93 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨97,2,true⟩],119,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 280 0x1ba4f03c803fe02d27b02e8440194250a00000003d102a801c902ad2d3e018f244901b4180c01d7020e2a000862010400810300055a01ff022401fe01d851018e2002fd0c4a1a086d0c0501fb160009019401d90201000004033e03e65702d101ce12364805680a15000701af01181302fd2302a65903875401b4190a000000010800811600093d01c50201e456746702bd0c5a021c0c0c010c0502000004031700052101ad02010000029b02a2029601a92d02fc24631b5a12010c1700095001019902018f01cb5802b30859484311490a0501970203000004030000018b0201d30c2b327e2118504b020a050189020330000817013701861f028f019e01dc5d7e24010a0f0008010105040104030903000c0101000100
      (by decide) ⟨59, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block94 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨97,2,true⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block93 (.nil))
      15 215 0x40305df0600082b01040300800400071501a5020200051801a40402000004030700081801038f040300072201010502000a5701040302af0401060006690101fb0201000004030403090003cf02860c7201cc4e01901818194730180c0b0220000619014d04e3180c0c574401a701ce187830181701011014000610010800810300060101071e01e10202c401a43703a730321801080501df02030000040317000501010001c30201971f4d7e1821019e494830240d0c0501c102513e01a9610c019b243030310a05040000000077020100002f00
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block95 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block92 (.cons fangNineOnceNoAnchor1component_75Block73 (.nil)))
      17 142 0x4030403040300006d0201fd03066702bb03b56c0b02b91700061e01081c016d021106aa08019e01b501d33401840c010a05021400064601040300800403080001bd03dd03fa4a3112019a08441601d8130c0000003303a602be02a602b2244403b508000000039303bf029902bc300c092d03aa300c010c40000b14010108008100006b02010900150101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_75Block96 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨29,1,true⟩,⟨61,1,false⟩,⟨89,1,false⟩],203,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 151 0x403010700810000000002830c00050801028204020400076f019201da6c01816a03bd01f1211901d20a1000110101056801f90401000001b501c8690302f508087f01010a00000004fd3f01f3230c3f4b0708210009320105f8126e10510a3e1c01fb48127e6308010110130006010105040104030900010700810403090b000c01010001eb030005080101ea04020000040300000a00
      (by decide) ⟨101, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block97 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨89,1,false⟩],133,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 144 0x715e01c60e018f5701bb0f3a2424010c00000001fe5e01df01e201ec66243046030a002300052b01081401070081000005000e540101af020300050e01ae04020000040307000743019b040100000191525301cb185c0104080000004c02db01904c0a03a118030a2448490c000025000b12010403090004030907000801010004030191040100000403000000000f00
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block98 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨61,1,false⟩,⟨89,1,false⟩],231,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 192 0x40302e4240601bd7802af02be0c0b020a0012000b3301bb0100063301ba040200052b010d177805b003ac04dc01c04106020e00086201010700810005000a2101a90100062101a80402030005010105040104030900000500083301a3020200056501a20402000001dd170202863d460d6a260c0c120005270102fa6f01ff0577200616040b0009290102fb7b18290601b62302880a0e18010c10000512010302c61a0e0c1c03c44818010a0d00140101000403029304010000040300000d00
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block99 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨89,1,false⟩],231,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 187 0x40304000674010e9f04038f1a02cc1f13280841325d08010c0501000403078f0403000004031f00063401061b010ab702000508010ab604020000060006020108730109c1020005080109c0020006170108150108f7020300051001f60100074701800100072001e50401000002bd01bb01e7059a6b08206305090a0000001700082701089b0401040006010106150107db020005080107da040200000403080005010100040304cd0402b3020100040302a6040300001300
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block100 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨89,1,false⟩],133,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block97 (.cons fangNineOnceNoAnchor1component_75Block96 (.nil)))
      14 167 0x40304034069049c019a1802ce0203b0481854018c04010e18000b2f010d5401dd04010300050183018402cf0410505b3701f7039a01fe0a00100006560101050200093b01cf0100063b01ce04020000029006a36602d33f2f029518542448250c1600090101051701cd040100000108008109000501010002c10300061101c0040200050901000002870400050f0102860200060f0101cb020000040301ca0402000000000f00
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block101 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 217 0x4401aa1501ee039a541824486d0a00000002c60183018e7502e41101d5018a10090a220005018c010000280302d603803302db0d0d08000010000d69010a6b010108008104000501010949017d01000507017c040200055a010a440103fe01c5019064760d01a57201d201910a00000001bd01c301b3028d02da018c1b1b018701fc2d1c0c00002b001f50016d02000004036c040200000d1f3d2501b503bc03b0241201d8485a36010e000000018e27038904b002c20648310298520a31000716010107008100000007000504010403090300080101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block102 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block95 (.cons fangNineOnceNoAnchor1component_75Block94 (.nil)))
      16 129 0x4030403080500053b0100007102010500055f01c801f302a77e01d70204811361130a00000003814e01ef6802c21212018202a40901010c24000801010504010403090001c801d201af0702da02f30388070800000022019f0f038902a07e019e0401d64b0a2600070b0101080081040011010105040104030800000000000800
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block103 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block102 (.cons fangNineOnceNoAnchor1component_75Block101 (.cons fangNineOnceNoAnchor1component_75Block100 (.cons fangNineOnceNoAnchor1component_75Block99 (.cons fangNineOnceNoAnchor1component_75Block98 (.nil))))))
      19 176 0x4030403008004030800097f01c104010300050701bf0100061301be0402030008700103b30200061301b20402030005230180000003a7020600054a01a60402000001ae0c4f03a53608305e02010a001300063a0103aa6d6018101b02d4173260181008303018100602011400180005380108008103000601010a1c0103910401000004030800060e0102bb04010400060101050f01e704010000000001850200000403018404021200070101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_75Block104 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨29,2,false⟩,⟨61,1,false⟩,⟨79,1,false⟩],129,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 249 0x4030900520180029303b06c180c3002ef116c180c02a00190226a020102141f000901cb010701c5010601bb019d026d01e83101fe01d64a187801a92d01020c05019702686c01af1801de0648090f784b2148180c01100504000001d701a72a481401df185d01c31008010c0000007101d303a501ac5b7c0d6b014e0005100112585101c03001d77a5f60010a00000002ac0191584902b50201b427390d0a0000002102a10a510801c00937180d5b01a018090e34000f4a01092a01fd4e019a25274f02a16c18050702a0019001840c0110160005170101070081000500050401040309000108008108001101010004030195040100000900
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block105 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩],97,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 224 0x403000000001c02a661372d2b018d0408000000577901a6367e051f011d000601a1011401d2014303b901e8055203b076315e3f69040c10000501010e01a901570a2432181008154b18103822360702101100065e019a01d301a1377c144009080000004a5620731801c07e08090128090c00000055018e2418504c24183e16018a0401020e0000000202871701ac654b32160190010a0000002d01ec462d08764902084e000f4301010500810403060008270101c501d90a03b05839028d1201a1673c6d0c0000000107008119000501010504010403090300120101000100
      (by decide) ⟨48, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block106 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 194 0x40302000c2e01010502000801ad0103cf2c0180271f01975901901d140e000e0185010801b0014302c8376c01db01af01a101080000005e02cf214b019e3002ce140f020a0000002d3f240e2e4335195324126c01a20234011000000002af1530322d1032730c603001910c45000b2b010e110f019d550298742401830e0a0000006f01be375c03e901904801c501130a20000f13010108008104000d0101071f015b02000004035a04020000010700810403040309000403091800060101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block107 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨29,2,false⟩,⟨61,1,false⟩,⟨79,1,false⟩],163,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 167 0x4030900040306000801010701a201f5040100000f772701b3246c26029e6c180c010c0000001e16018001d2252018085602aa1e2220182460020101011400000012019104815e03fa022b4b180d0a00000001d301dd032101fb1a1a10382e01020c000055000d2a013c02d95436019a01df019607080d00052d0105140107008104030906000c01010001e7020400050e01e604020000040300000000040301c7040100001300
      (by decide) ⟨81, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block108 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨29,1,true⟩,⟨61,1,false⟩,⟨79,1,false⟩],281,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 151 0x4034e17019f029507d868300190600110000a018f01052901950401000002f12e0c02bb752224320c3c48190c14000d6d01038102000508010380040204000e2901052c01f1040100006f0491494c01d90d3d01c90800000004031600071901082f01ef0100062f01ee0100062f0104030900607552272e054c0368090a0f001001010002dd030005080102dc04020000040300000a00
      (by decide) ⟨140, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block109 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩],163,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block107 (.nil))
      13 134 0x3854e01f9065b1f536e240c06130e00052d01950e0181063d02ab0c0c481602010c0f00054701075d01b2474c06162802cb3f145a48010c00000002ae0f4f02b547751212482412130c000000019802d97f41028e491e7216030a31000d1901040302000604010900040304001101010001b7030005080101b6040200000403000000000c00
      (by decide) ⟨81, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block110 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨61,1,false⟩,⟨79,1,false⟩],343,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 192 0x403040304030600053a01b30100060801b201000644010403090300054e0103de0301ad02e5371860240c010a0e001801a701fb04010300050701f9020200051001f80402000004030700092a01e90401030006680102a618029d6c770c0507562e0c010c0f00125e01e1040100003f1f22029530430905080f00051201029f1c0b7b5e01bc1f0118090a0d00051b0101ea180c0c5501830702e160180c1c20151b18180112160009180109010014010100040303bf04010000040300000d00
      (by decide) ⟨171, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block111 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩],163,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block110 (.nil))
      16 150 0x608010862011ae3040db90500050195010db104030400082e010000000009bf060005080109be0200081701063d0108dd020005080108dc0402040005440103008003a81a02824a03b43928019202050a00000015000d1401cf0100061401060101060e01079704010000040300000000040304b5040112000501010002d7020000040302d60401ad020100040301ab040400001800
      (by decide) ⟨81, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_75Block112 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block106 (.cons fangNineOnceNoAnchor1component_75Block105 (.cons fangNineOnceNoAnchor1component_75Block104 (.nil))))
      14 114 0x2ef0e0190018c02f02f3c0309010a11000b01010a3d01019c03ce53121501c362462f020a00000025020199019b04802b01fa01081e0007090104030200091a0107008100040005040104030903000c01010001810300050e0101800200060d01610200000403600402000000000d00
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block113 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block103 (.nil))
      14 70 0x80201040300000005000a31010080040304030600061d01081b015d020103000508010601000608010105008100000007000512010606010403080004030800000000000c00
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block114 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],79,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 161 0x7019e01fd019c4a01dc01e701b40a030800000f0011420100007102000004037004020b000826010b02e301dc3e019a111101120c00052d01018d03028a01a6050a01b101080d000801010504010403090026018b201b191f5e30240e00051201243e018702c101900283481c490d0005100103ed02f510463a224e4709010c000e1b0101e326133d4201b35d0f1501a00a0e0014010100040363040100000800
      (by decide) ⟨39, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block115 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨29,2,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],147,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 291 0x1b1019d05915e3204b401a902ec370f0005400102e008a74d0c01a902ef2306080d00084501040081000001c1020b862101d7210f0d060501bf0203000001ac02cf028135039e038c1e721226000501b301060603801a1302612401cc0202fd020c10000a01a00107008103000b01c001b9040100000193050602570626494903a204cc010c15000717011704c906200602a303891801cd03800a1000085e010800810300075401b7027603ab01d0530d0802a001080501b5020d028e4f460282028301834008010a0501b30205000001db6b02c202a1235701c918010803010c000000265a028001af048710020402010a4a0009280101e74a02b301be15019f18019c02940d0a110006010105040104030903000c010100040301b1040100000900
      (by decide) ⟨73, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block116 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],107,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block115 (.nil))
      14 245 0x4b01e002942b7f0c530a020b0005018e01214e216f20086825250608090c00055601a51e01c729018b019e52190800000010582b5001aa77490e08010a1b000d01d5010403090004030900086b02c80d088a01d8041308000000018701be6e4501f101e401d901bf4e060c280005160101f51b02b101a3028d019401e008101212010c00000002e002b9107f617001a401c40c0d0a25000c4501966f0190295e03f601f203120c000510011b632a7701d42402a00103010a0d000b1b0105b9243001cb0c0c124301bd560c0d0c10000c3101f103d31002a1018f6a021201a801820802a10c13001c01010004030193040100000900
      (by decide) ⟨53, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block117 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],79,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block116 (.nil))
      13 143 0x2802c102d124019c016b180b020a000000019201aa01b74501cb55247e01a22411020c002400070a0108008103000613010107008104000b60010b3c017904010000264f60180c0c411708070f020c0c303024080302140000005e5f3901e00f120600000001c11c6401b7230e0631000b12010f100105040104030903000c0101006b02000004036a040200000c00
      (by decide) ⟨39, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block118 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨29,2,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],195,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 163 0x40301f96202936302d201e2028402c501a26606010c16000b3b0102dd020300053e01dc0402000001aa291b01c51e482424180d0a0013000673012e01cc05cd2901ab05b522020c010a0000001200134501c704010300073b01bf0401000002a901dc6e0c050381018a2401990201010c000000001b00050401040309000108008108000f010100040302ad040100000403000001fb020000040301fa040200001a00
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block119 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨29,1,true⟩,⟨61,1,false⟩,⟨73,1,false⟩],397,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 167 0x40300800400072501cd0100083501000005b7020500051201b60100065c0101060081040007220193040103000d7001f904010300053a018004030300061b0105910200051b01f30100061b01f2040203000b4301db0401000004e10700061101e00100084b0104cb0200063a01ca0402000002b96e422302ed01b43c13054206010c15000b0101051501b10401030009010100049f0300050801049e04020000040300000a00
      (by decide) ⟨198, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_75Block120 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],195,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block118 (.nil))
      12 158 0x1866028501923e51019111028f0d00056e015a01f764225b01ae1f2a3c2e02010c0f00092f011e03e201d8514001981b24482214130c10000716010827010107008104030907000a4c01ef0100064c01ee0100064c01040309000403090002ac5d0195081803133e0c010a15000518013f019901a4224b345b01e430010a000000040313000f01010001e1030005080101e0040200000403000000000c00
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block121 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],529,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 258 0x6010110029d0101808b0440910600051b01408504030400063a010ac1020300051a01c00405a1020100040305a004040d000634010670010aaf04010400050701ed0100061501ec0100061501075f01a30100065f01a201000613010403000009b1060005080109b00200064c0103a301d12c5302d7018306019801a8010a1100071b010197029101ee03bf029066023808010a1000050101061b010a69010897020300053501960402030008500107d70200063301d6040200007a2601c17501cf05a401a30d0b3130310c16000b2f01088f0200081b0107d1020000040307d004020b00071401e7010006140109010100040306bb040100000403000000000f00
      (by decide) ⟨264, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block122 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block117 (.cons fangNineOnceNoAnchor1component_75Block114 (.cons fangNineOnceNoAnchor1component_75Block120 (.cons fangNineOnceNoAnchor1component_75Block119 (.cons fangNineOnceNoAnchor1component_75Block121 (.nil))))))
      20 308 0x51901910100053301049004028d0201000403028804040e00060a01128f040104000633010fa704010400061501040300000e8306000508010e820200074101805607ac02eb07371848721e010a0e00070c010c01b9010cab04010000040308000801a0010b9f02000508010b9e0403000515010601940105d5040100000000038d0a00052501038c0401c702634a180601b201fa1f0208010a0501c502051800065c0101c3020000040301c204020801a40701b8020e010805010004036104040000334717601818191e09090a000000110e5d2248121e300b0b0238000547010d1f08244617541908000000353e2c010c0c1107181d070d0c19000f3a010606010403090004030900225c01d34b76501249592412010c0000003c384e4e5b1d48018f01130a25001a0101004f020100000600
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block123 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨29,2,false⟩,⟨61,1,false⟩,⟨71,1,false⟩],155,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 356 0x4f604c401af03865a5d33019001840d0a11000e02f201cf04010000019502bd049b5b01ee56080a01a225028d1600053a0102bc06a90418324f01ea34010c000501c2017d02ab7e6530029c018859590286040f000502990117029f01d502fc25121901896101ad24130c12000c01b701070081030009028801c704010000040307000501cf018d018701a2029733029f6c010800000001942101960862028610367919604817020e2200080e0105008103000b6701c502019502b902d010112d17434206301008010e0501c10203b07b460201d00e4347781602010c0501bf0205000001b25702b701a601b201130f02010a0000001e0503c91a01c0690801f7104c0005370104c0018a371e1f0293060a000b4d0101b32102c25501e701df3a0f1e070a00000002995b356501bb60312f58090a1f00093501040309000403090002dd1f01d501830c03b202907109180c010c1a0018010100040301bd040100000900
      (by decide) ⟨77, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block124 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩],111,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block123 (.nil))
      13 274 0x2b301c23c3101a7451d01820c3804010c00000002c801b06501cb6f02aa060c1221000539017d02bc180c7d38029f480b0e0c000a018f011202dc019901a104cd02c906040800000007d101d4600802bd376e01871b1e000766010901b8010501aa010501b0010a4e01a30202cb0e273c0e413001903c0d0a05019d020300000231018501981902050831373f1907020e0000003b6202fc3217334847080000002d4a1f203501860501b010010a44000a4a01c501b0283005070c3101a7300c0c791731470c06040101011600000001946101a20d7301dd019b0701010a2b000817018501df028301d602a1090d0d080d00091601010700810005000504010403090300120101000403019b040100000900
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block125 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 211 0x108008104000c01810175040100006303019a018e5e3306000000200a02b40b46560c01080000007e02042068471b48082700060195019076591601a5031105080a000b3d01585717497d015924075312010c0000001e4101c301940c541d1e3d1b000915016e6c0199331d028e7e01a2120c000c75010b2901000002000c0f0167040103000a4f0106060104030900040309004201af260a3c4828140c1200052b010192462201813712443908000000018c48051f7001832707080000007901d20e181216081840010a2800160101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block126 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨29,2,false⟩,⟨61,1,false⟩,⟨71,1,false⟩],209,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 190 0x2a501b74401a6019712048402d501a2010a12000d580103930401000071019d6c270f2401ec4d44456c26102448366603030114001e00055201054e0145019a02db01c27c028b02f602d730010a00000001061600060801010502000e5701053101f50401000001f029581602bd4824483c0d0a001300064e01082501092d01ed0100062d01ec0402000400070601040304030900010800810a000f01010002d50300061101d40402000509010000029502000004030294040200000f00
      (by decide) ⟨104, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block127 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨29,1,true⟩,⟨61,1,false⟩,⟨71,1,false⟩],467,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 178 0x7e50200061501e401000c3c0107af020005080107ae0200062701040302000b5b01ef01000a5b0106c3020300051201c2040203000556018004030300073601f50401000003aa064302c204827901852e1a0c0c010c00000001d201d201d401f22901e0200181080000002b000b0e01bd040100000500091001950100061001082f0106970200081b0105f3020300050a01f204020300071401c9010006140109010100040305ab04010000040300000d00
      (by decide) ⟨233, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_75Block128 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩],209,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 230 0x801990115bf020005610115be040ae505000501fa010adf040404000c100114f702000e22010fc5040104000a5e01052501eb01000610010403020006440111d70401040005150180040300000dcb0700063e01ca01000a0187010ca10200063c01a00402000001902c018f1203ab3301850a180f0a00000017000c60010dd702000508010dd602000849010cab02000523010caa0402000024019301bd01c502bb2018090813000914010a9902000515010a9804020000060008170109b7020005080109b6040200000403080007010100040305950402cb020100040302ca040300001300
      (by decide) ⟨104, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block129 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block128 (.cons fangNineOnceNoAnchor1component_75Block126 (.cons fangNineOnceNoAnchor1component_75Block127 (.nil))))
      16 247 0x40304030403008000002c990c000508012c9802000701e90180040303000814011ef3040104001001d50118e7040cbd0500051b010cb30403040006019a0107eb020005190107ea0403f705000501b90103f504040000000003d30a0005018d0103d2043801de0815011b018e1e300310010c050100040301e90404000003af721a0b5f1473039724125a3611020e2e000653010800810300091601930401000004030403090a000b4c01028504010400050101050401040309001e603a035c01b4045f30010a001100081d010a190101f5020300051401f4040200000403070009010100040301d1046b020100040368040300001100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block130 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block129 (.cons fangNineOnceNoAnchor1component_75Block125 (.cons fangNineOnceNoAnchor1component_75Block124 (.nil))))
      17 222 0x6f642b019e01880624185401910a000000131d6a02ee2808019810181c000511011f01ba018302a1496b1a04060c000551011701a12a6101df01d00101080000000010000a3e01cf11630943225101ea362412333901a2241310000015001177010f5801d603d4795b1201a636010a0e000916010107008104000d5201093e017f01000507017e040200054701000003191e02e31e0c0c6030071d0903010e00000002895424121201902412120e3a3e2e2103011028000801010504010403090004000811016f02000004036e0402090007010100040351040100000800
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block131 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩],69,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 69 0x61a01040304030400050d010e1d018004030300070101052c010d19010000750201000000080011170109000106008106000e010100010006060104030800040308000800
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block132 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩],63,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block72 (.cons fangNineOnceNoAnchor1component_75Block38 (.cons fangNineOnceNoAnchor1component_75Block16 (.cons fangNineOnceNoAnchor1component_75Block15 (.nil)))))
      23 96 0x188b787a1018b869fe30198929aad019ae1b2ef0413dbcc25b4030400891e0006060106040107010005390104030003000504010403090000000600133001010500810000010800810a00061301060601040308000403080700120101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block133 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨29,2,false⟩,⟨59,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 206 0x40304030800730203af5f04d04c156760580813000601a0016f02315c01f31f02c91001c837092060010c05021400143b01d4600c01d76d2028180e01a2346c600d0e11000a3c01061701062f010a0180017502010300074201e74301d305f41402e0182f0b56240d0c1000055c0104030900000071020100000108008100000000730202832d01ae296d3f028c01cc71010a0502002700050401040308006f023001a831019f391d113148010a056d021c01a801bb0b3d3c14301008487818010e056b02052b00090101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block134 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨29,1,true⟩,⟨59,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 107 0x4030200060b016b0100070d01072f01010100051c01052401756e551d2402a012154e1b6c4824010e05021200104001690203ba018d18029f210c4b4701c11206010c0502001600071f013001de04d276018201d40382130d00070e010504010403080300080101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block135 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨29,2,false⟩,⟨59,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 157 0x3b201805d02ac75452c03ea01c02f01010c12000b5a01019b02000c0186012001aa02c92701a977563201980d0005230101c01664116c01d31810115304010c000000028a121228018e01cb62510c010a0000007401d701e601f56a0140012e000a440106220109000403090000000800070a01950401000000000403018d040c00051001080e010185020100050005040104030803000e0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_75Block136 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨59,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 279 0x2d57e1201eb3b2001af03220212126c230101100000000e03d5028f2f332f02ba6c361b6b1c6b020e29000972010189020104000a01a20101850202940c6e302e0a26180c3c2f020c050183021e02e5326447306c05080504000002dc01ea1b018401ac496c1201a2310005130143018303b901d063028b0397511b010a10000715011b01e85a065220403d7d0124010c0e000b19017f02010000050012018301066b010185021001d64d2d187a018e0c6c010a0501830203000017000856010286019d01b6232b1901180c0d0a000000093d01e41f01c70802070800000001d901a70198221c0e0629000f2c017f040100007b06000507017a04020300051a01800403040308000403080a000c010100040300000500
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block137 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨29,1,true⟩,⟨59,1,true⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 276 0xa5f4a614003a00600000001ff3b4802cd4017090701090a0000006d145c01a438300c02ac48300c0c483c060302021230000a26019b5101a40d2e5b06010800000001c403d902ea01d21020700a02010a00001e000801be0107008103000774010a7001bf040100005103a502a32606493c600f0006460105c274201104083b0403020a00000002f1671d02c41107672306010a1c0009018f0102b802dd5e51019237028703ad0800000003e401ce57345060483c0c010a1e000601010504010403090300073c01040301b30405000516010a14010900000001a70600071001070c01018b02010005000504010403080300071e0101be8d82eb992682cdaf85020ce5bbf503c8830304008917000f0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block138 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨17,1,true⟩,⟨19,3,false⟩,⟨29,1,true⟩,⟨59,2,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 213 0x877010a01a6426e01b00f04a1028e24010a00001100083101cf02010000380302e601fd750296028e1202851c0a0000001f01da038003b403f3018e1201b20e010a29000701950101070081000001c10201aa2502e201c501b601ad785a06010a0501bf1c00064e0104030803000948015be38ad2cb12adb5aa8f0210ff048d030400893207bc04a6029d6e12577e33190a21000939010197020596029c193e01b20f47190805019502030000040300800403080001ea049d01e4102805a87d015201912b250c00000004030936001e0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block139 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨29,1,true⟩,⟨59,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block137 (.nil))
      16 214 0x1d1020104000901e501057401090004d630018e304002aa01c00c0c010a0000000108008118000901a001c502018201ae44018101ca01a6080840410a0501c10201c201f201aa330c02d1020c0401240005260101b7025a02d40229184802c70a36010a0501b50201903901ea35020902916f40410a0504000004030403082b00060a01ab010008240101930200061a01008004030805000828019102010000018d0201090005350114010105250101cb022c160703ca060c303c02b80c54490c0501c7020300180005040104030800000000000800
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block140 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨29,2,false⟩,⟨59,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 170 0x4030105008100000287022402bc4901d87e02b1066001e3020a05028102031f000568010764010901000a6a01f5020200053b01f404020300081f01090004033904ff01c403aa5602b808320186090a14000b10010e6601040301e1040500050c01051401cd0100061c010800040304000816010108008100000000019d020100000403008004030815000d210106fbf2edad03e4e3e1890238bbb954d7030400891400110101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block141 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨29,2,false⟩,⟨59,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block140 (.nil))
      18 303 0x403008004000501a7018401b32b02a3018002ee184801e2030a0000000104008117000a5101000002000501a201fd0401000001816d01dc038701e92b06c81816029501010c0000001703c9421a75012706a760010a0000000c02a102ae02cc2805d51b7c0188050a3b00097c0101070081000001e90248102901b45e034a4719481001c403020e0501e5022b01895b0407048601eb01b018010a0501e302050000040304030839000a6901af02080903af2203bc08029c03c8041001c8010c050200000403019f020100006bef9d01cda6b9021fcc05ed0304008930000a55010bbf370401cd029902a0029a0187028b6e4601fc24010e00000004030900000001ad020124000a1e01019f02607c1b160291447b1108010a05019d02030000040300800403081d00200101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block142 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨29,1,false⟩,⟨59,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block139 (.cons fangNineOnceNoAnchor1component_75Block138 (.cons fangNineOnceNoAnchor1component_75Block141 (.nil))))
      18 236 0x403029e0195008208000b3401050081000002870700050801028604020400074e01f10100066e01f00100066e010608010080020006019f0101b3019400820594f2b70b9fbe8b027abf0b8313001e01aa0101d70203d9396a01a501bb12196c1203664b24010e0501d3020300001c00053001cb0100060801ca0402000615010800810000010700810000000001bd0f0005080101bc0402000500052201080001af020c02e4752401e104c2191212010a0501ad02030000040308000403040300800403082700071b0105e18084bb0193b39abf021be0bc3baf030400891400150101000403000000000700
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block143 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨17,3,false⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨59,1,true⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 183 0x2cb1502039801c72701927b01ed190a0000000604c3019602c434030101081f000d01b301040301d1040500085f01063401a05601e2364f03960601a8300c000a3901c1025601ea5901de01d902a301ce0b0d010a0501bf02031700055c0105580103f202f3100802f6038116019b18010a1000082401a3010006370105350108008103000510019501000e2d0101a102544a6f026e500f320805019d02030000019d0201000004030800019302012100190101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_75Block144 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨59,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 237 0x4b260180c01861502a10d5318182e021f29120401010114180008019b01e902150c7618091401d518480d3b1701010e0501e5027a4b01ad018401a93a028702481701010c0501e302052c000b0188010700810403090000000900070a01d9040200057801040301c9040500051001095e01bb020103000a5001029801df019902c74008181f510818010c00000003f30943019001a301b20c485d040a23000a34019d020100000199024b01743102ae03058e6060240c010c0502001a00050401040308000191020108000c230101e7aca2cfab6ec88befef020ea68ea103e28d030400891700110101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block145 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨59,2,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 221 0x4030000000001f902010a0007018501d903d97060593802d4244626484701010e0000003903d101de028202d22f0101082100071a0102cb0197018b01b40702b5029d0924247e130c13000d0101070a01e7040100000000040301d50401000004031100063b01000001c5027e464201f302956d02ac546601d812130c1600061701080001a50205c7090180018b4f4930311000052201040300800403080004030900000001970203c801af100502c701af300108050200000108008126000a1d016ad8eed1019ebff7dd021f82b43ee1030400891300110101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block146 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨29,2,false⟩,⟨59,1,true⟩],115,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 281 0x6d0ccb203e7a0e390148490a0c000701b60105018401c1023d7102d7038101af12063058090a0501bf020315000a26010104f44603ef048f01c6691b0c010a000011000701b40101ad02000601c001008004030800029705e11a5b028f2701cd01ea6c6c23020c00000002be5b02e06a018205d4744408010a0000000c01b20b996e3501019049083900050101070186019d0201030006240110018e0105f25b0193029c341201ea0108000e00090601080081000001bf020800053101be0402000001b7020701885d6101cb02852402e2028224605424010e05021e00081c01090100073301040301ab0401000001a9020100000403080004031400061801019b021603f527450c4464028818010a05021200150101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block147 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨17,3,false⟩,⟨19,1,true⟩,⟨29,2,false⟩,⟨59,1,true⟩],109,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 235 0x506010701aa01068906c2515601ff01a8160210090a001000075b01c70202b004e31801c52004c80330550c0a05021300050801b3010006080101a302010000040308001201b80108e16a2e01801201ca2802e801f00d0a0000000403091600056e0106018b0101c502395018611f03a81d5b302e02010c0501c10201ea11782a7e10081501dc018f0190181860302e0102120501bf02053100092b0107008101b1021c7501b20398060a01a102a156181860481402010101120501ad20000a22010108008101a1021c02bf5601a602b201943001f10805019d02030000040304030821001c0101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block148 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨29,2,false⟩,⟨59,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block146 (.nil))
      13 206 0x4eb1302b229241801eb01e102d8242416320184060501011200000003e6163001c8029e6001e2476d03ca01c0540b020e3100070101092201bb0401030006019701040308030009380101080200066701053b01a104010300063b010900040302f6019802b8305104ef261a3f020a13000b61010403090300095301028702000508010286040200000403040308003e01c402af30182604bc038e33160a001c000508010500810000000001ed020d04e203d1019d018e4a01fc01080501e90203000004030822000e0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block149 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨29,2,false⟩,⟨59,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block148 (.cons fangNineOnceNoAnchor1component_75Block147 (.nil)))
      12 168 0x403040308000403040301a57e0b04d501ee02d00202a05f020a00001c00077b01117d01b30100067d01b20402000001bb17501108c901be4102e501d64406010c00000002d14827028e1001cd731803981860302f022c00052f0189019f028d6602b90c039901c278090a1000092a0108aa24270503ee2402c31c536705180c010e000000010317000608010105008104000a150102950200000403029404020b000b0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block150 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨59,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block144 (.cons fangNineOnceNoAnchor1component_75Block143 (.cons fangNineOnceNoAnchor1component_75Block145 (.nil))))
      20 322 0x7710107008101f30500060801f20402000602ce01070081000005000502c401df0401030007480107420103e1d9e303ffa6c702159d04cb0304008901a90204cc4a7b019b6201e1018f161a010a0501a70201d8029a3a01f81b3801d401d80190310a38000a37010199020197018c02e53001cd186701dc78610a0501970201b801a40302e0038c018d03181860161a2c02010210050400000403040308360012010110019201f30201b9029d01db03ad3001f31501080501f1022501e46d2102a205ff01180c0d0a0501ef020500280005040104030800000006c20702bd01bf184e49290b260a1400095e0109004504a70367019701f7028b0108000000028001ea271901aa3d01ff02081f0007190106db271f018601ab600f029161018906010c12000501010a150101e3020000040301e204020b0009010100040300000500
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block151 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨17,2,true⟩,⟨19,3,false⟩,⟨29,1,true⟩,⟨59,1,true⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 200 0x40303f007300808475003a9602030084870100110000000180006330104a0102b01957f02927235487808010c100017018b01040303c7040500055c0104030800040300800403080002970202b001fd018030080802f501ab200180305003234a0c02010101140502952d00072101f10202aa740c30084f01f3077d0182018030507e0102100501ef02031c00050801d30100060e0101c50201000001bd0201000004030e001001010e220103a2a3fbf303ef91d797020588f319af0304008914000d0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_75Block152 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨17,3,false⟩,⟨19,2,false⟩,⟨29,1,true⟩,⟨59,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 216 0x40304df0400061701de040200060701f301000601af01f201000801af01040302919bc3038de2a702269506930f001401c5010b018601c50100061101c404020300063f0104b10200066801b0010006600101da03c655018222140805d02008086030310e00000005bb019a5f0802bb1e350292200801984414092900081a016a4704cc0802d001896701902008685010010e13000d470103d3020005080103d2040200050007060104030403080001b7c2cf0141f7088b030500890fa59dbaf90b84e3dbe50205d59f1ae9030400892700130101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block153 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨29,1,false⟩,⟨59,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block152 (.cons fangNineOnceNoAnchor1component_75Block151 (.nil)))
      14 282 0x36b9c8cff4f7168bb4a9cffb02098702d603040089040304030c9f1b00050d010c9e0402000007eb020900053501ea0402000501cf010e9bf58d0cfca3a9021c8d04fd0d000a35010a4b0104030ba504010600063d0107b70401000004031d95a98f1693da8302199204db1500061c0109018b0194fbdd0f8e99f9020496cb14c40d000e01990114b89b18eaff020fba03bf0304008914bca0ee99a921b580afd6d5020dea03a60304008905bb83af010286e10eb303053000055d010608010308000403008004f801df02ee018202900101b738503808010c1a00081301b3020200050e01b2040200000500082601049f04010400061a0101e3eb8d8903d9f4f3b502798f826ecd030400891400050101000403000000000700
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block154 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block142 (.cons fangNineOnceNoAnchor1component_75Block136 (.cons fangNineOnceNoAnchor1component_75Block135 (.nil))))
      15 224 0x3501a31603d802c7732405fe3601362412010e1300085401a30201000005000501950187029168461a14018d1103c25a12010c0000000c029411082e01b403b3018f01610a00000001e801985a4c01bd1b24019b02a336241201d7020e3a000901010737019b020e303a79104d4a180c018408050c0501970202e401b1012767401a01c8180c483c0c010e05040000040301060081000032000508010700810000000001930201000004030403081200053001018b026e01e403f9381702cd01b6245c5731070c050200000403081b000b010106080104030200050101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block155 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block134 (.cons fangNineOnceNoAnchor1component_75Block133 (.nil)))
      13 132 0x403020007250171022c04d004c30c034a0296043d0d0a0502000014000c270175020100006f020499180c5302b918790a0c0d014c01d3010e05021b000701010538010080040308007302796c0a31186c01c0180c16154101cc0d0e05710203000002e901d238193d3601a202b101b51302b101a30c0000000403093900160101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block156 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨97,2,true⟩],127,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 278 0x501c901cd010006740104030080040300800800064f01068f0200050801068e0402040008570103ff020005080103fe04030005720130038804b6241d019704e23e685824010c000000028b03a901da0e02914202ef6001f030240d0c0028000701c501050081000000000700070e01eb040103000601a901052801a304010000040301bb0301b52a02a202d62d01ae06010a17000a6301950200000403029404020a000579018703c3417501fe01e0018e03080d000b2d0168697b029107f7391919080000000e4106dd03df01a81930266a1f291701010e2000090c0104030903000901010625010281022a0802f03a64018e600a0e1830302a020302100501fb0203000004031f000501010001db020100000700
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block157 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨97,2,true⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block156 (.nil))
      16 292 0x10400810000040302a704010c000701e601f502231c26038a140402d048180c01a32906050101100501f102623901d401dc06018502c301c0242800064b0103d4071f02a651521d01a903f70190018f020c000015000501bb01075701eb020393038326029b540195019201a624010a0501e9025e650382028203991103851f12010a05042800053e01063a01b9143d0f01cf02018d03966c3a25020c10000c0101082001dd0100060c01051401bf02010300064a01040309030007630101a702029e4824184201a9241d481c08180c612d010101121800083e010195020100001f292412175601933248210312018c13020210000000040309000000018b0235282301b50c0c01aa1630180c5417020e0502000004033c00070101007f020100000600
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block158 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block155 (.cons fangNineOnceNoAnchor1component_75Block154 (.cons fangNineOnceNoAnchor1component_75Block153 (.cons fangNineOnceNoAnchor1component_75Block150 (.cons fangNineOnceNoAnchor1component_75Block149 (.nil))))))
      18 201 0x403020008018d012c019d04f901cc0c01aa0402058c6c2e6101010e00000001ec04bd5703de01c5362a6624019b01010c00002b000e4101bb0401000008c701cd02a302964b01d83b01dd0196038e600c018f020e0000001802d602f502d330018a01ab02df01fc01f10a33000d5f01029b04010000040304030800040300800403080001fda7c3a8ef02a6e4a383ed03f69481cae3049fd0e1a5e1040cb903c10304008915e7cfc51289fdc1020188f40bd30304008947000a01010c0e01040302000b0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block159 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 147 0x40302000c4b0101bf01bc750601039d1b1a028f0a080f0005130102fd03991204fb07227c0a2103120e00063801c802852303b03c01e63a2a06010a0e000c010106040103090004c53d0a019964571e01c5028e7e36010c00000001df01df2803802d02b102a420600d0a00000001be01f00e1f01873c0f07832e010a00000004033e00080c01010800810400110101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_75Block160 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨29,1,true⟩,⟨59,1,true⟩,⟨89,1,false⟩],269,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 261 0xe01b80380480c0c0202930a01c1480c10312b5e01021600052c019c157e10080902bc4f3d050a0c00074f014202fe60480c1e02a734732e1a0c6c540a0101011200000001d32824200c02c801922301976c540d0c000000412b01e801e117068910010800000040018201d00d05d10f02fd05084800104d010b3b010297020000040302960402000003dd5a01ae1701551b01b00d3c0a0000001e1d02cf080801a41a01b20808302807020e30000e0101050401040309002f04e76402c10660543c0b020a0000002405130a01ad5501b102bc033109130c00002600081d019d480c240c010b0f0801ac02b5300c543c0a0102121500070b01010800810400110101000100
      (by decide) ⟨134, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block161 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨29,2,false⟩,⟨59,1,false⟩,⟨89,1,false⟩],227,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 256 0x7040180040303000d4b01b3010007028c018003a5020400053a01a4040200002402df7b6d019302a002e001e00801990a000000460299082f127e01e868186018010c28001201c1019904010000038f04fb4a01e802c801da11436c250a0000000593280293062a01c360059d5a5a0c010c2900073a01010500810400090184019704010000642902f5028c02a0051830100006530102d901e24301a601fc1e0198487c050a1000085401bf01b66a2c2e02a901b3028460205e030c000000780e7802fd01f402f716030820000918010b018a3e099801a40f5101805c050a0f001a01010004030383040100000403000002b3020000040302b2040200001a00
      (by decide) ⟨113, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block162 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨89,1,false⟩],143,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 267 0x1070081040005018301cb0401000001cb018301b30315019801dc24182a4e180b17000501b1012501c12930180b057901af3018102e0a28040302120000002b237a01b754019501b7240c01ba06010c29000d01c3010801ad012a0908bd6e038d3b30019b01010a0e000801010c6801c10100061101c0040203000601930101ab02030005018201aa040200006f029410010188470185100801120005100102d27906111201ae240a030a00000001c5100808072217270574100847020e0000004e3201cb241801ea423108000000003100081401a801810c711d60260c69040a0c0007160101060081000000070005040104030903000c0101000403019d040100000403000000000f00
      (by decide) ⟨71, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block163 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨59,1,false⟩,⟨89,1,false⟩],265,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 226 0x403069301980c01da5502913c54180c6b0148190e00000001060081000005ae01890c02a10188730186460c6903610c00003200123b01fd04010300066101074a01f50100064a01f4040200003e01af03c07c02be01a80811080000000016000e018301e3040100002301b301ce171801e51502ee02cc0d0a15000a2b01e90100062b01e804020004000d06010403040309000007000b370102d9020300053201d8040200000d01c801e72801b702ba01e7010800000002b2019e7502b06d11362412130a0025000d1001d10401030009010100040302c304010000040300000d00
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block164 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨89,1,false⟩],265,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block163 (.nil))
      15 185 0x53c01800403040301f4048e1901f405c201c23801975d01150009019f01104d01d9040100000500060201040302000b3301bb010006018301ba010007018301800c0202a003d002c701b9038301f4240c546c540d0e000018000e2301a5040100000c2502f102882005f8082f096820010c1500090101053201930401000004030900291703f902e301d55f3d0c1e030a170012010100048303000508010482040300050901000002fd020000040302fc0402000000001100
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block165 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block162 (.cons fangNineOnceNoAnchor1component_75Block161 (.cons fangNineOnceNoAnchor1component_75Block160 (.cons fangNineOnceNoAnchor1component_75Block164 (.nil)))))
      18 300 0x4031fe3a9040ff1dd0b000515010ff1d403000853012a9f0415930500056a01158f04030000040304030a000a1b011cab02000508011caa02000701ec018004030080050008490117dd04010400060e0116e7020006550106310113a30401000006000a7d0110dd0200057d0110dc0408bf0500051a0108ae040404000c019d0106e50403b7020100040303b20c0006018701054d018904010300057f01c204b103957a01a12e02fb02a47c0212010c120005180107ee311253019a02e5721e58141202b101010e000000001700091f01071b01af0100061b01ae0100062a0109000107008100000800050f01a30100060f01a2040200000000028d0900050801028c040300051901000000000400051101e30401030005010100018f0200000403018e040200000e00
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block166 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block165 (.cons fangNineOnceNoAnchor1component_75Block159 (.nil)))
      15 160 0x48186d5f0d0b48180c49231c01bb020e0000007a01c101a71063685d481033019550105f0101100000003e04c804867f01b901984c0d083700053c010617011602f126616f06e03302fd0190240b020c0000000015000916011503bb2d2103b002b703990108000e00123801051a01850200000403018404020a000819017304010000000001060081010700810f000701010504010403090300080101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block167 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 69 0x602010403008004000b1801a5010006290100800403090004030800080c010519010d180161020100000403010500810b000c010100010006060104030800040308000800
      (by decide) ⟨42, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_75Block168 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨29,2,false⟩,⟨59,1,false⟩,⟨79,1,false⟩],137,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 220 0x403090007a407067b02b901e91e0c055501c602a11500060185010107008104000501b2011001c401ab0401000001b94a4d01d36601a2100187111977010c00000001c7038a01804701db276b600a032700051201d701cf751801ec330301be58090a00000001af0280180801c0023e186701314c140f1806010212000000019701da01834c02b861173d2f5f010d0c003c000e4b0103ca6f3c018b01bb02c201a2018b05130a0000006502bf01c94902d3272a0d08200008010105040105080103008104030900010800810b000d010100040301a3040100000900
      (by decide) ⟨68, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block169 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩],101,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block168 (.nil))
      11 155 0x79104a4436460c3d174848010c00000008410b01f702d00f19090800000002a34824018d0c0c46020101830b020c00000001aa617a11386f020708000000245f4343060194410730190a4a000e01010f5201083c0103b43301ce7501df02dd01d870120e000511013c01a902880e181a5405850d010a0e00071a010108008104000818010403090004030907000e01010004030189040100000900
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block170 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 178 0x40300002901920d5d1301981b13080000006118018401ee03892701a210021f0009760110018c010c7c0138022323050e174e48190a00064801106101ad01b008029452250800000002a03d018619104a2448246d0a0000006760091f2010084917262210507402010101120000000a03b008271202c93001840c010a43000e01010b3f0101070081000000000800072f01110101080b015f04010300061301060601040309000403090700060101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block171 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨29,1,true⟩,⟨59,1,true⟩,⟨79,1,false⟩],431,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 204 0x403040309001c029501c5300b010c3d02f31731300c0c30184603121c000d6f0103cf020300057001ce0402000010018001cc01970202f80660603808010c0000007002e50c02b1462d70104e24000534011403db029101e52701b919019230480c0d0c12000c4b0105470103e50e1001bd01da103c344a030a0e000a01010b220103c9040100000808340568432a12302008082030100110000000001b0008080105240104030900650901f248300c0c1a02ce776148300c08043018300c06030301181f00180101000100
      (by decide) ⟨215, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block172 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩],177,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 246 0x4030200064701029d0200064d019c0402000003976c180c2a01915501a0361224181911710210190007650100006e04b60601c001c201895d3203da0d11000948010800810300084b010293020300054d0192040200006c18562e018c1c192f2202180c01840b0101101800052f0109002903c30701a202bb407b0206010a1000087901050100052c010b0101060e01028704010400066801051901df04010000010700810403090c00064101d70100064101d6040200000b12126101ae019d056b1211011b25084702100000001d6502d7039a1932624818010a28001001010001cb030005080101ca040200000403000000000c00
      (by decide) ⟨88, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block173 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨59,1,false⟩,⟨79,1,false⟩],421,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 284 0x4035c02ee2002da04c3631c01c90c0f000701f90101f0018c02a9029502e3028932022401fd1100060187016a191703b718059c2102840800000e000d01cf0106b7020005080106b60200074a019b09f015044b0c0c0184020b0a00000004f401f901ec696702a4104e621010010c21000e019301e704010300092601c70100062601c601000601a601019326019f6004f008086d13210d000a5b0105b90200062301b804020300065a010948019b010005480107008105a9020600053701a804020000028303df4704a4123e085c2412060d0c00000002816a02b5019c4f1001a61a10010a0000002a000b210103058d040100000108008104e70d00061501e6040203000901010004d1030005080104d004020000040300000a00
      (by decide) ⟨210, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block174 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩],177,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block172 (.cons fangNineOnceNoAnchor1component_75Block171 (.nil)))
      16 231 0x403008004000533010701b40108df0401000004030800070401800403030008330107c50200061301c4040200000500064a0107830200050d0107820402000006f10800061701f0040203000c700106d3020005080106d2020008018201049b02000608019a04020300050a010300800300063901048d040100001b150c0e0186396e0181482c040c201c540d1000000001080081000001a6301d0c02ae01d10c0537223a050c320005080104030903000b0101050f01eb0100060f01ea010006220103af020005080103ae040300050b010000000002cd020000040302cc0402000000001300
      (by decide) ⟨88, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block175 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block170 (.cons fangNineOnceNoAnchor1component_75Block169 (.cons fangNineOnceNoAnchor1component_75Block174 (.cons fangNineOnceNoAnchor1component_75Block173 (.nil)))))
      17 273 0x1e9904000525011e98040f8d0500055c010f8c0200065c01061901061b0116ad020005080116ac040300052f010403008004000a5d0110a704010400062f010fc9040104000c01ca010eb902000557010eb80407a10500052601079c0404000004030800060e0106b1040104000a01aa0103a50401d3020100040301d204030e000801940101b104590240094f018f2317160108055302040000730200000403720402000001c4301c113a4101900d082b0005640109001272412b180c0c300b490c010c000000092069120201e102af240c010a00000001ff180c431e1b051b180c6c5f01010e32000b190101950187612e01c70b735151130a0e00110101060b0104036504010500050101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_75Block176 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨29,1,true⟩,⟨59,1,false⟩,⟨73,1,false⟩],161,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 173 0x1904c3401e92b01f502c41e06010a0f000701b401581633030595157d6d13595a130c000010000f01a701247106c001b10391019002b93b6b3d24010c1200080101057e011001840101a702022a02b70402bd771603080501a3020300002371435408018c2c01c602010a000000500201d3023301d24201e508000000081b5e038d0c01903022260c6c60481701011047001901010a0e010107008100050005040104030903000e0101000100
      (by decide) ⟨80, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block177 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],113,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 133 0x14019a01028f029a02a06a1a1f5922020c00053d01746502ed01821b01be01d7361b01a201a201871a020e00000001b960019209534a01b05a038403dd0a00000001ca1d3802c7301803a60901010a3a00070101070a0108008103000613010107008104000a2a010e1601018104010000040308000b010105040104030900000000000800
      (by decide) ⟨56, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block178 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],83,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 138 0x5c701a401941001c403a31201080e00050e010e530177040100001801b204043b050190483c0d0a00000001b73e7860463d0c01850c2000050f010f0e486c080901d81b09010a0c00081901fc01c01402a869477504080b000c01010a2b010d13016904010004000d270106060104030900040309000101d50a0a0230182808010a14000c0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block179 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨29,2,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],217,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 298 0x403040301e503ef028d06c74f5273011211000901e7010d018101b10401000001a103a6632c4f03fe2138180d0a00000001be02f330240c6c5036236b6030243c3a26240a0201140000005d01e54a018d02842c02a33636361e4f4000055401de019d01833801e8203d03305010010c10000b7e015e03ad03f8023535672a080b00050901010500810400080101056d01910401000004019302b2534602241017150c010c00000004ca7830656702f92b305d042300081801242701c101a402f202d03c02e86c01c110000816015c01ce0380320c03ed03d00102010a0f000601010d3001038302000530010382040200001f1f41626f019b44260a010a00130006250104030903000c01010002e9020400050e01e804020000040300000000040302a1040100001300
      (by decide) ⟨108, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block180 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨29,1,true⟩,⟨59,1,true⟩,⟨73,1,false⟩],771,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 209 0x4030080018d5e02965503e401970c6c781602010c15000743010839010883020005260108820402000001d501f630433601bc01fb01943c4816030c180007120107b9020300050e01b8040203000b27018304010000040302b501f27a4f01e302ec01a009081500080101095601078f04010000018601fd018a01e42d01d5103c64010a001700084d0106df020300053a01de0402000002a31901e75d2702cc0828172504010c00000004f577018817019b57300c3c610a2600090a01090100070d01040306a904010600070101000100
      (by decide) ⟨385, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block181 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],217,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block179 (.nil))
      16 118 0x87c01052401a1040100000601e07a601d02a21d01850811000b4d010293020000040302920402000002d8193e7f3f12420d080000005273018406180701010824000924010822012703852f01e0286048100a170a0d000c0101050401040309030012010100040301ff040100000403000000000f00
      (by decide) ⟨108, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block182 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],217,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 254 0x20006570127c3020005670127c20413e3050005140113e104040400061c0129a70414d705000501e00114d30403040008340106160118c302000822010c3e0114c30200083e0104031ba304000732018004030000138b0700050d01138a0402000010fd0800063601fc01000a6b01052601c904010300061101120100065f0112e4040204000a690110ad020005350110ac0402000001b4023952038a5c0861100006120101b101a92651039e019e0c0108000e000a15010d8102000515010d800402000006000821010be502000004030be404050b00061c0105f2040400000403080007010100040305e70402f5020100040302f3040300001300
      (by decide) ⟨108, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block183 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],83,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block182 (.cons fangNineOnceNoAnchor1component_75Block181 (.cons fangNineOnceNoAnchor1component_75Block180 (.nil))))
      18 240 0x83f010595e50402b84102de02d0516e01d91008010a130005550102ea81030006300106180159fd040104000646010e7d0134bb041a9f05000501a9011a9d0403040006018f0109b30200052a0109b20402f92d092b427a01a81908050100040304d904041700056b018004030080000008f5020a00053801f4040203000574019705c402943202da01b7020d0800000001875805cd01a501a6028301dc01ab0800000023000c100108990401000006000a340107d9040104000810010683040100000403080008180103f9040281050005170101fc0403040007010100040301d9046d02010004036c040300001100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_75Block184 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block183 (.cons fangNineOnceNoAnchor1component_75Block178 (.cons fangNineOnceNoAnchor1component_75Block177 (.cons fangNineOnceNoAnchor1component_75Block176 (.nil)))))
      17 243 0x10500810400054301d704010000029101af5002fd0490019001b4019011020a000000018901e0332801fb0181019c01907c1003020c2d000840010701000d4001cf0401000003a76c1602f701b9049c214c02e7315f1500054a01038a6f6102920190029b05ee4730010f0009480105008103000b4c01cb040100000403040309000403090005971e01d701d001b43c03df0445180c010c0000000183018a3d592e131504a40c190a0000003500051a0108008103000a0101050f01c304010000000001a10900050e0101a00200060d0171020000040370040209000501010053022d0614054631040108054f020300001200
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block185 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨29,1,true⟩,⟨59,2,false⟩,⟨71,1,false⟩],171,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 162 0x1d029e1901b40703be01ae03020d00052301038c01d13c0e018e5a7e244110630e000524013c3b01a904960d5874540c010c00053e01e301b7095401c17f1c3802c82d03010c10001001010b3701090005dd2602f80f48751e6c48250a00000001080081000000001206921502c501d625121202a001c702580c2c00090e01040304030905000e01010001b30204bd15010c0e4648102c0d0a0501ad020300001700
      (by decide) ⟨85, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block186 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨29,2,false⟩,⟨59,1,true⟩,⟨71,1,false⟩],211,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 162 0x6cd6c185501b301b46c180c350186651e2e01b023010112000000001c00051d01052701e70100062701e604020004000504010b7c010c5a01dd020000040301dc040200001401bd02c42b3b019b3701bd3f3024010c00000007ae79121301ef055f016101c00a0000001a611c2102b6441801c85c050a00000003c813039d1b133e25231d080a4e000a01010a080107008104030900010500810b000f0101000100
      (by decide) ⟨105, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block187 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩],117,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block185 (.cons fangNineOnceNoAnchor1component_75Block186 (.nil)))
      15 207 0x18301cc01bf02f601d0019001cb03f80190010a1400070a010b5301eb04010000040300800403090005d65f018e2c028e0c019068280a7a0b01010e200006019401a401f5048402cc01e80b010a02b54101b40d0c1300110101090c01e10100060c0105018001d3040103000a01010c510101d90601b6483101826109019301840c010c0000001a02c001901002a21e01b00808010a240007120142284701bd01a719332e080b000b1a0102040081000000070005040104030903000e01010001ab020000040301aa040200000e00
      (by decide) ⟨58, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block188 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 210 0x29949270602ce014f0900052f0101ed0b01a30c01b325565e240c000573016b03a34f447b01c001900108000000039025214701d30183110d081b000a01010c019a0104008103001853017d040100002b3001c10c3b0c3c2e1a190a1100072b01032801894749173112120a00054f016e1606286801872e6b224a2401910c000011001257010945016d04010000018408012a14043c0d0800000002d15101a2019e070b283501010a20000b2a010106008106030295075e01df363627460a110006010105040104030903000a0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block189 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨29,2,false⟩,⟨59,1,false⟩,⟨71,1,false⟩],237,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 274 0x4030080040006630104890401000007f73c60131d02fb767402050a00000001e402dd05815c01ea24120e28490a000000048702bf028102c7483d01f30108000000003a00061601ce2a02894103db5a01965a06540c010f00065d010106008104000b2701e7040100000b01e101810191029103c35b651e130a150012019d01d90401000003d50700063401d40402000001d0763f4d01c06702f138302a36610c1500093201010500810000000700082a01c70100062a01c604020000029b4501da0e5301a04011042c0a1300081b01072b0103ad020300053201ac0402030008260109004101a8019301e0018040283404010a11000f0101060e0103a104010000040300000000040302c5040100001400
      (by decide) ⟨118, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block190 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨29,1,true⟩,⟨59,1,true⟩,⟨71,1,false⟩],1091,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 167 0x74e0180000000000db307000535010db2040200004601c801da0c6d01e701ec780c3c48190c0000001a000a27010bed04010400074301eb0100064301ea040200053b01008004030400060101052d01f3040100007501d2442c02e215394a481048090c00000017000535010001000837010a8502000524010a840402000002c910107911019b01887d060808010c160007120109930200000403099204020b00070101000100
      (by decide) ⟨545, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block191 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩],237,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block189 (.nil))
      14 164 0x2022018f03b001850b3a0e36130a0e000a6701c70100066701c60100076701a201921901c11401c01818571850020c0011000a5b01180503a51801a201ba180c1c2c18010c10000515010e2f02e00294094802ec01b002893c0a1000050901010600810400070101082901b30100062901b2040200000500051f01ab04010300050101050401040309030006010100029b0300050801029a040200000403000000000c00
      (by decide) ⟨118, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_75Block192 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩],237,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block191 (.cons fangNineOnceNoAnchor1component_75Block190 (.nil)))
      17 174 0x6510111a7020005270111a60408d505000501aa0108d304040000060008040104030080000000000fdf0a000508010fde04020400057b01f902df5a01dd0c324d370c30183b010d10000e2e010854010dd3040100004c01c33403a0691d01fa019d0221402050110e19000734010801010624010ca90200050f010ca804020000000008c30a0005080108c2040200000403080005010100040304f10402b9020100040302b80403000000001500
      (by decide) ⟨118, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block193 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block188 (.cons fangNineOnceNoAnchor1component_75Block187 (.nil)))
      14 214 0x29c0276183c0e0f0601c10b00051f0102a4371801d11b160679080000000701863f4a018e01ae6f4b481a0005450144017b540c01c030240c600257075d02021012000f01a201466d0701a00288184d4f5a12180d0c0000000901a301f37e136c01d9018e360120000922010504010403090002ce02de26028101f501ad4f01fc24130a15000c120107008104030906000b3e010189020000040301880402000018028429436d2601b102fa3601d4706d0c0000004d720192038e02b702e00113082e00051601130101000403750401000000000a00
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block194 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block184 (.cons fangNineOnceNoAnchor1component_75Block175 (.cons fangNineOnceNoAnchor1component_75Block167 (.cons fangNineOnceNoAnchor1component_75Block166 (.cons fangNineOnceNoAnchor1component_75Block158 (.cons fangNineOnceNoAnchor1component_75Block157 (.nil)))))))
      23 114 0x40304030800010600817902010000467f0190130102ae0201081a000616018101065d0a02843501f501df010d0008190103b001da01ad2401da018b028e5d018a070a00000015000a21010403090004030900010800810c00080b0169020103000701010504010403080300120101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block195 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩],69,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 85 0x4030080000500057b010403008004000b2d010520018004030300090c010600810300081001018702010000040308000a1e017d020100040008080107250109010021010100010006060104030800040308000800
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block196 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨19,2,false⟩,⟨29,2,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],145,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 189 0x7b6d5b0802aa01c5247e327024130c0f00053b012602b62305a73d02eb1b01a1360d0005130103980203a001914001f1711f02a00e0005140138018603c70283710297039501d81b010a11000d7a0104030900010400810009000e4a01b9020200055d01b80402000003ac4f19491801b40f1302010a0000002801b04d7c018f02f306030800000002c53b2b6321019c0a62186d0b6927250e000037000b18010105008100050005040104030903000a010100040301af040100000900
      (by decide) ⟨72, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block197 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨59,1,false⟩,⟨61,1,false⟩],161,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 171 0x6e05b616447500188015501a724010c12000f240142450294019d0f01ed1201b47e010e000701900112018a01084301a902545b0c0567180c3c4c1003020c0501a702487101a3050205584b18010a0501a30205000001b6531a651831530d080000002a416b01972949063b00073501019e2e07241201a22412120d0e2d7e1101011013000d1d015c01af3101b12f01cc0e4612130a0e0006010105040104030903000e0101000100
      (by decide) ⟨80, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block198 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨29,1,true⟩,⟨59,1,true⟩,⟨61,1,false⟩],277,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 218 0x1b602e221085002ad01b401bf48061210000576010189018862156b4901b33c48010a0e00051e01051801954c7204a1090a020d08000b000f2901bd04010000040304cd6860033924322f1000050194010536010a0101053101ab040100000000444e6603038202dc018a01a2171918010c18000740010403090001080081000002a5020000040302a4040200007f1401941c08394f30084107013f3f01011000000001e52a4675019f54301701010a390007240101980b02805e101b1a5d38090a0d00051001028d0601eb3305020601080b00100101000100
      (by decide) ⟨138, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block199 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨29,2,false⟩,⟨59,1,true⟩,⟨61,1,false⟩],407,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 240 0x403019905f604900c6c253a68110d5f6d0c12000e4301f30100055101e7010006018d01e6040200000acd0702ec02e719019001912f0184020a010c18000d019c010c0101050e01c7040100040005018201054901d5040100000384074401cb029301c8605e02010a00000001080081000007ed01e901c403c4222e3c01ef6703a040210c30000d0101054001b90100064001b80402000001c7029a01f75e01a062181902cf210a00000002a801bd4f3302d07d01fb0908250007320104030900010500810000000003af020000040303ae040200003b74400f0908714f40186806019a180801102b000e0101000100
      (by decide) ⟨203, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_75Block200 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,false⟩,⟨19,2,false⟩,⟨29,1,true⟩,⟨59,1,false⟩,⟨61,1,false⟩],277,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block198 (.nil))
      14 202 0x403000002dd0600064101dc04020000018d049b02a201c07a3c396c12130a140006200182027601810287029e0199038522030a100010019901c7010006019901c6040200007301cb01cf01c902e7190c0c01c023019d010c1800090101057301bf0401000004030187464901ca306601d21801e83701010c1800053a0101940495247701d701f101c65803010a00000002a903e401b55c460b0302080000002f1610100182502e3e2002524e01807f01011035001801010002ad020000040302ac0402000000001000
      (by decide) ⟨138, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block201 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,false⟩,⟨19,1,true⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],161,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block197 (.nil))
      13 152 0x8018801018a01c0058702da01a8362413080e00060e0108008103000b2d01dd0100062d01dc040200000702d301c92601be2301180c01902e1a3c0b0101101a000c5201d10100065201d0040200006c01b1019e01b5018e4001ba2106010a1500090101052f01cf04010000040304030900040309004b010203800613019f09081a000c01010001c5020000040301c40402000000001000
      (by decide) ⟨80, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block202 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],105,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block196 (.nil))
      11 164 0x4e664301ef012b1d01080000002e066a470d300c19231847020c00000023471e550196053501a378780c0d0c2c000d24010a7e01018324156b3d019d586c12130a0d000a01010b260104030191040100002f3d36247e362419062936082e24040c0102121b000b40017902000004037804020000042801aa480742060000002b31094d24540b2516030a2100071401010700810403040309000403090d000a0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block203 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨59,1,false⟩,⟨61,1,false⟩],513,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 187 0x40305f002840284262e01dc162202010a11000f6e010be702000c6e010ae504010400092d010e4601b701000a460107f5020300054101f4040200040005040104030900019a01a6028104c001912f4e122012000a5d010d550108a3020006550106470107e1040100003d01bb0d281d56029820083010010c000000330294028818022f2f18183124000815011801bc01fb01b724101b0510010a00000011000b1201bb0100061201070101000403069304010000040300000d00
      (by decide) ⟨256, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block204 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],63,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block202 (.cons fangNineOnceNoAnchor1component_75Block201 (.cons fangNineOnceNoAnchor1component_75Block200 (.cons fangNineOnceNoAnchor1component_75Block199 (.cons fangNineOnceNoAnchor1component_75Block203 (.nil))))))
      18 255 0x6010108018a0100800000018fc307000613018fc20402000006000501e501828502000601e40182840441890500051c01418202000654010a019d013ff9041ffd0500051b011ffc040304000538010009db0300066801da0404f70400051d0104ed04040400096a018101000543010480040281020100040302800404000004030080040304031800094501f70401000002e2440105c101cb571001a80c010a0000001700053101eb0100063101ea0402000400050401040309000105008108000c0101050f01cb0100061b0103970200051b01039604020400081d01029504010000000001a1020000040301a00402130007010100040369040100000800
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block205 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block204 (.cons fangNineOnceNoAnchor1component_75Block195 (.cons fangNineOnceNoAnchor1component_75Block194 (.cons fangNineOnceNoAnchor1component_75Block193 (.cons fangNineOnceNoAnchor1component_75Block192 (.nil))))))
      26 223 0x501d30100040337be810600067b01028eb70300053e01028eb6040187a50700051f0101879b04040500081e010901b801ef042afd0400056f012af704030400084f0159eb0200053c0159ea04019101ea616c517a0c157a010c010c05010004032cf5040400000403040321000c250124af0200066d0123b9020005080123b80402040005200180000003000a1c011bd3040df10500051c010de904030000040300000a00082d01088b0404890500051801048504030000000001ed020000040301ec047f02010004037604041b00060b01040355040105000b0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_75Block206 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩],55,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_75Block205 (.cons fangNineOnceNoAnchor1component_75Block132 (.cons fangNineOnceNoAnchor1component_75Block131 (.cons fangNineOnceNoAnchor1component_75Block130 (.cons fangNineOnceNoAnchor1component_75Block122 (.cons fangNineOnceNoAnchor1component_75Block113 (.cons fangNineOnceNoAnchor1component_75Block112 (.cons fangNineOnceNoAnchor1component_75Block111 (.cons fangNineOnceNoAnchor1component_75Block109 (.cons fangNineOnceNoAnchor1component_75Block108 (.nil)))))))))))
      30 142 0xc190105af020005080105ae040300063b0103008004030500074301f704010300052701b31101a20d2d2103d03c0286610a0e00064e010500810300091901db020200051401da04020000040600054001081d0104c5040100000403000003a10c00051d0103a004020400060c01040302990401060006130101a3020000040301a2045302030d00170101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)
end

theorem fangNineOnceNoAnchor1component_75_closed : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩],55,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  fangNineOnceNoAnchor1component_75Block206

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
  change rawFangClosedBelow [(3, 1, true), (7, 1, true), (11, 1, false), (17, 1, false), (19, 1, false), (29, 1, false)] 55 3 (10 ^ 21)
  exact box_closedBelow_iff_raw.mp fangNineOnceNoAnchor1component_75_closed
