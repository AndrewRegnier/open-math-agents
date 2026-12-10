import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  private theorem rankNineBridge3FiveOnlycomponent_153Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 169 0x5901f0018802cb5d6d03ca6b6c020a0f000745011401b9018302aa01cc08026f02c301904201b529010e00000044079901a70e3201c92901f8080000006805ac080e0a6d028001c75401d90a3800070101084f0103ad0d01bf0392029f50155708000000029d02ac01d00a4f02fa1001af01d60101010c0000002903c6028b018901ac48030303ed02f301fc250c3a00090101060401040402000e12010106008104000d0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],63,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block0 (.nil))
      14 199 0x5e5f1e01a2140c0e1538060a00000002b102d301de4a018601c8146c6b1d000501810101d601cd6a0211048b5a122a11019d010c00000004be1f01800183090197068e01970800000026000a0189010c0a010108008104000c79010d636f02d203e66c1a0308000000430a02f62e01dc475f763a110a1b00094d012530553901a301fb03c12b04020a0e00073601049963018701ce0709019001080000004602d501c5090603bf4242480189052624010e000000010700812a00080a0104040200110101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩],69,0⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 334 0x79029b48385a018d2401fd48010d0006270101b10701cd02019e01a84b2101d80e000502af01444b019b1342019403b20301d2040a0000003102a401ff01db1854019201ac0620000d01ea0101e248300c08021c4b7c3f0137102424483c0a010214000000291001ca018301b501c102b7420627000501b6017003e0064203226e01b101ba4801840d0c000000604d523d5501a70386031e000e2e0102c630018542120c040202c46f2801a706010e0000005e01048b02fa4b6d59130821000d6601240401db01ee02e83501a402080000000601ff1a03f64b4901fb6d01a3028d0a00000002fd02d329221501e502bc0741080a0000004a24028a13605406040202c45d3f01c0610e000000497502f30f01af11038a02896d010a59000f3a0103f301864931233b01d801b2140b070110000a1a0105843b1e130389019301010501d1630a0c11000e0101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],75,0⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 329 0x38f018e175401da1c036f01d83c01e0050c0000003f1c02b301a4018801c2132b306030240005029f0151255801b90e0190300c0802021c02cc01d80346100000000259019001cf1d250c0904fe022500051201d82931028702e56101b909030c00064b018601b301e508280b03dd2d02020a0e000f01e50102b904d6094c023404020800000001d95305906c4b0a0201080000006303d3481702b82b320401d82800060184018101c502b50b038a77253606010a0e000b5601266503a90b4f01bd6d28018c0d0a000000029841122a60180c0604026901b760019018010b060502140000000688233d0f03b101e405c40813160a000000521002c46c018c04ce240191084b000d44010195022302db01ff03bf0e0301010a00000001b64c1803ca41010f02801b01e002e8010c0000002503db4d165a030303e002b3281f070c3700120101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],63,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block3 (.nil))
      12 284 0x1c0701bf602008040202070189064218019031100000005a0d7e601810040202147c601501870c1402031200000001f7541b0b028a1229210439000501ce01313d20096f0c0802019a104801902c030101100000001f110181600b0d0c0604353825603060240a01010114000000285d01a10c06033d4a3c01903001bd03010e00420010019a013c039c04a12904e101901c2c7102bb04010c0000002e04e7305002a06c6f07cb01cf080a00000004fc02cd019f02a31501b601d302c402c46605020c000000010500814300073d01060081000002d002da354e01e67c08b802b2110214000c1a0102e101dc5c451201aa02ab0c06010a0f000d11010107008104000f0101004702230a072c03030199710f020a0543020300001500
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],61,0⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 244 0x29942060820019a1048019040080e00063d0197039d0c04017452136c08127601901212011000000001d36c2f019f6c5201896c0f01c96c2500051201048f04225a0a764801d81a220c010e00056501b15f230502a2028e0c010800000067104b744c40100c02010101c06001af531a020101011425000d018e0117606c1a2d02b23f743703b10a0000000107008114000a6d013a019c01bf12571549018602d62d34030c000000019c01d6690201035c5623029d5d0c27040e000000201d01f341038036161f240135000b1701b201d10e080656116c03ab060c000a160102e71e73216f0401c65f1b010a0d000e0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 233 0x1ee453a02946769028901a76c541801cc0c120005170101bf6502c4019e384b690302e76c01cc0b01010e0000005c380381296d6c090906a22d0a000000010500812b000901ac01c008028501f003ee4601a816029c11011000054e016e5e2c0288058e02c3485b08000000010611000679017802ac01d801a26c2409067a2114019801a201a202c3021018000b39010497025b01a91b01926b6c0b019637010c0000000ad9018609510d0e48120c031c03976c26466c5a0c03020101162e000d3201132c048d041e136c039e7e01d836370c000000010815000c0e010107008104000d0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨41,2,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 236 0x383056708018001a501ec04a80800000001bc03af21038701e50602b20701f0480c0123000501a001b745202f03db01a6049d02c26d0d000525010283647b049102c00d71019b220a0a00000070019f01d70286410801f202e602010a2200050101096a01da0c01c302b601b25a4a01f870490a00000007b502b47c6301f87f01e34e01904801cc0507010e0000004701f802bb4759018e039b0197029c0103010c3d000b3c0103a03201fc6b0227090903e301cf01db070c12000b1801050c0106008103000808010108008104000d010100550201890b37122b1101836d315f30010c0553020300001800
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_153Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],71,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block6 (.nil))
      9 274 0x230d2c4f30200804026230081e0a302e010212000000380c0133746201be011f000556018f2009032f53202038090a00000001c34e1c5102411d32602f011a0006110101b1061e06046c2630300a0006018701028c33215948300907080a000f01c1010c1d5b754b5609020800000001263701a7223604020201a64a6030010e0000004a145701b31f01ea172201b4030a0000000601e934020c01a2484503490a000000260d01c422620603018c4f1801c0010c51000b610110121401db0236018a2f016030010c0000002d6319028c6f140901a11e010a000000133754502b02240c3003812d000a28010186051601be226f6b232601900a00000003ba48018372662c02bf062f140a1f00120101000100
      (by decide) ⟨35, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],55,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block8 (.cons rankNineBridge3FiveOnlycomponent_153Block7 (.nil)))
      14 196 0x1a634018916177101fc310800000030220282285871370676050a00000001a801940c6124019d542d0d010a00000005f85601a501af0543264b01d6018f01d8014100053401b801ae0184277801bf3801bc28030e00106401028303f623025602db018f01bb031a24250c000000019659644e03f97103cb0420000519010301000819016b03ae04a551050498116d0800000001080081130006140103045101a25501fa3401b135070a0e00110101080b01510401030005010100040447040100000800
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],55,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block1 (.cons rankNineBridge3FiveOnlycomponent_153Block4 (.cons rankNineBridge3FiveOnlycomponent_153Block2 (.nil))))
      14 49 0x10800810400080a010529010801001429013f022b2618380402622020210a050200000000010600811700150101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩],49,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 127 0x19601c40a49744b6002080000002a3b019c3b252e020701e9147c310c00000068019302b55803350b1f01010a000000040400003400063f010c4d0102af06c9730c01a5029405e6052e3f0a00000003be7402de01be0c6f019e01a606b90c18010c0027000b0e010600810300060801181401010800810400150101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩],69,0⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 351 0x2a103cd01802503a111050d019030080f011400060196016f03913302e42b632d4801d3050d000525016a03df019d018b02be02e747020800000003c702ec346c4b01a6150501a80810010c00000004fc0408020d5702ba4f25303751083400054a01038119382304b001e30182090c00077e010d7801500701ea0a0201d801904b018d490a00000002b805800401bb018b01d8600c01df211b052425000564016f05ea79018801a60c313b02ed2a071310000566018205db02d302973601cf01ab3a200a01020c12000b1a011601c801d702ba01b003e703b55e080010000c01890105b5543c080202a77901a2252357018001010e00000005c101907b01ca4f01a701cc233601c658030c000000018452022d2203cf5f7a215e685b0c0000007b078e2e039102f1352701ca2a310a4d000917010304aa02f86d039e028f02dc01080e00050101070a01030100080a010107008104000b0101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],61,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block12 (.nil))
      14 201 0x601216029b24110600000003a1018c070201ab0a3a1c15480190490c0000002001d53b01e56c1a4503bd19019a256d0c00000001c16802bc01f64926039702c50800000001c01d02942c01c31c01d6018610190a00000002e501d702fa3201dd3b5c2643210a0000003d0a022101de019d019f4d01d8010a0079000e33016a03c91e512d0f2c03f30101d7630a0c1000050101084001000004040400081e010c1a010a06010108008104000a1f010107008101070081080005010105040104040903000c0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨61,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 142 0x103008104000574010b5c01072c01c22502af01c501a5028201e401d502020c001500076d01d1039401ab2a029d0302c802d103b42110030c0000000ba54712039a01902202120c03033303c30192019048454b241e05021633000910010d0101050401040409007f1301b003fc01fa6859018408000000010700810000040400000108008122000f0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨61,1,false⟩],63,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block14 (.nil))
      13 213 0x6c4f2724071001ab13020a00051101720702da4801fb5f0401e604010d000801810104e114680202f85f49240298070a0000001f1f01ba03f15910037d048b440193020c220007170103a94901d46f02a801b902936308020f000c7f01067901127f01250e02b04d5b029f2e05030b00054f0108018a01fc6a012e0c03a660310a0e000744010d02e3643008021018028c4e3001910c00000001a401824c5b24180c060402a2600201b20d0e00000001c9755201f40397250f0306010a370009150104040200060a01010800810400110101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_153Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩],69,0⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 264 0x402fa0402021d48670c3e0b018e01010e0000000a0104e40a6c030600000056019e02550188681253062a000501bd014901e80a624812090601a51e182e3e492301b4120f02021418000d01cd0105d5025a01fc13018d01d30190422604250c0000003f019c4301cf01df0195018f0191080000002c2e01ee01a306018a01bc6a01870a36000a440101e802b102972d1c12627e35020a000000232a12018436240c031801fa356c0401d30101102500081a01ea028a6c01c671231002800c130a0e000b450103be01822d2201e301c61e0723010a00000001ae02b67016060163018c0190131d010c00000003a11810040401a02702f9055308530d605f02103a00140101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 223 0x1a02846018030906030301f30825600190240603020101140000003701ba01831a1c0901d5412b02c401d82f0005370102af3b01b332018101b13514080d000c0101050401040409003201aa01d9061c08038f018f019b7d0814000516015e03830194183e01e10d0281029b03af01010c0000003304f504e21a1104944f010822000e3601b6019f02e5018e01cb530201080000004802f002f4464601b405dc039818010a00000004040026000f1f010292098f02b15701d844132801fb370a00000013000e1801010702000a06010108008104000d0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],61,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block16 (.cons rankNineBridge3FiveOnlycomponent_153Block17 (.nil)))
      14 271 0x2c50826076528421c01c00b000501bd014036191f01f6502f02080000001d4401af40100804020225019b2c143f39070101120000002f2501be180c0802020190602a162b252c051000000001830291316306160301f116034800054701f718030183028201830f01080000005a04022b660a477727030a1a00110101067c01470401000002c463703b79244b6b04e7440a00000001e01003e9381806046802ca076502881822020110000000069d01ba1301e37801e21f4003010a3c00091d01038602df2f6c240c043f1901ee01a2038c24370e001500090c010800810300081b0101070081010600810000000b0005040104040903000c0101003f023f2f20552b0a0c4b080502000000001200
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩],55,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 66 0x2803965c4402021a5e03c8018801980f00051a010404000001c703ce3404a90404fa0281490a01fa4a010c1700071001060a01140e01010800810400150101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 138 0x10300810400065d010c1a0601a901c7206d2341080a0d00081901fa01ac062102cb029f74400190010a0f000a6701de01942902a56503d101a3019046030a000000010315000737010701000d4b010504010404090001c1690506b71808020282038878606c02c4010e1800071c010514010600810000010707000c0e01010800810400110101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 170 0x7e001fc180802040f038603c95c1f019e0195030e00000002c70b04fa0285232202b202af02e50502bf2a00051301092205fe393c036a02c706b71c0c0e00052e010804d60287029202028e02b001da02e40201021300051701c803c301a80803df0182028701901c1418010c000000010518000c4301040402000833010205a301b804a44c05a001d00a5e0d0a000000010315000b0c010701000a0c010108008104000b0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩],69,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 222 0x7102a6101d2702020401ca01e2480e0005480106e656630d5e5e0705020a00050198010d256203881201db0190090669038001a201a26c360110000000010500811e00094a01913801d64426240202f8380e3a490c0000003601d55b01860d6c1a1c02e76b010121000a1a014f6f6603a201ab2d0603e902e73415370c11000e3401fc4301e002c102c5574a01a20114018d370c000000173005860602876302ec01d818010a2400080101081c01040081040404ee01870604b20d19450e02b5020a14000718010107008104000501010504010404090300060101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],71,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 229 0x5405283201a8197f1109000501b801ba30018812480d060000003701ad2b2f281365090815000a0e01121201096901050101050401040409007f0301b8263b494804c1080f00074b0170018701d016136b03e40c04010a0000002703e8426c0b3d1209066e01fe476c5101ea0602021200000001d10291019101ae4102e9440378190a3a000d6b01040402000533019704bd311704846701f4020800000001db092c028101a624453202b903f90a000000010624000e310101f31e2401b501fc68020203ba273b01d86c010e000000010800810000040400000207008125000f0101000100
      (by decide) ⟨35, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_153Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],63,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block23 (.nil))
      16 299 0x196203b601d2015c591a080b000501850158019201b001890e022502a101ca310f000a0284016f01fa02e20c0187680202059d2f0194029c286d0e1500071401066101010702000601ba0106060100000107008104040909000f01c701570204019f044b3a1343070f1b0a05020000019560210a019d5b2601920190010a0000006001b42b14020201ae0301c70602010c3400097f0101a10303c8019b058b640325013c0c0f000515010201b96f1f03bc04022c038201da01d81000052e0104d801942301180603034f0b01b501a1216f029409030112000000311004021356039401c80d01ec04010c000000010500813200070101071401486603f22273100205ff01610a0d000523010c0101060f015302000004045204020900050101000404470401000000000a00
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 177 0x313701ec52040201f377482c63020e00051301b733196820020902a914445801a90c00000002f2313b481806042d01ad6c2301d4410b01011026000a4901c0110c08020201a9482f0f102948384019100000002d6201e0051f01af47253f2d01c61324000a4901096d5b098c084f03a10801010a0d000d330102d75e018501d4069201883b7906241210000514017804e32f0401dd01df63019b1e5536010c0012000e12010107008104000d0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨37,2,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],87,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 248 0x1d702c801a3018a01bb4a03e601810410000501a60102a11632019802f5240c4f038449501c02c41200057b0104d702c401d801c52825019e2501ac740a0012000c01b3012501b0029a70028c03f05c7d4c1701010c00000001c7026002970617313501a1032100084c0106aa0c07121b5401b9757f6c01d86d0c10000b5101029f03fe018502c002020f01f004e17401d03b31010e00000024029b049e02da048402f30297600c010a2a00082001060081000003fe03db6c7403955a6c01f62a250a14000a0101060e0105040104040900010700810000010800810e00110101005b021b01e50185029613781701080559020300001500
      (by decide) ⟨43, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block26 (.nil))
      13 253 0x3905e370193018c190600000001917c03ba30390a6e01b40c190005110102a641750192144b01902c040c000501b8012201f82166434e054b02b030780c0c0f000501900166028664023202b020304f020a0d00050101074601b101cf0e0180085d01f30b02ad490a00000005ca1f01a801ee7f019234496b4801d8010c0000001b018a1e02b47f3920190832000977010201000a6001fc06dd36240c043602933803e1497c1201a324131000000003e53a04018802ac370f02a702b601bd4801fc24010e00000003b701f10390075603e202821f01d8010a000000010647000c10010c0a010108008104001101010057020000040456040200000c00
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],61,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block27 (.cons rankNineBridge3FiveOnlycomponent_153Block25 (.nil)))
      13 197 0xe3c3b0c01d0612f484801910a0000005402990f3b018a505d04080000001b7402990401bc13606915040a0000001f2001fe4801cc0c133501840705010c3e000b36017b23018d1b2c0201f23030310a0000002601d2137d3b0e6b01840c010a0000006a3601d73801e067290a2a000d3c01b27a7b0601bd6544340182250a00000001bb4101901401873e01cb381b4801010c0000005b029102e101800f7a36210830000b190101070200080a010208008104000d0101004b02000004044a040200000c00
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block24 (.cons rankNineBridge3FiveOnlycomponent_153Block20 (.cons rankNineBridge3FiveOnlycomponent_153Block22 (.cons rankNineBridge3FiveOnlycomponent_153Block21 (.nil)))))
      16 281 0x123c3f018d03060d01ae5f3c54010c0f000501dd0109004d0801ae1b04ba01b1028701080000000202ca04e51621682007011d000501b90103ef300c080201da19770e3a0f6d0e36140201021200000001c403a4630a060301c15b02ec02b212010c2a000d019101401702cc01827404f701c30402030a0000004b01831102d401d21809250206df01210005150102841f018c450302fc01c40201cd4b06010c0000001500076a01028701db05815404a31837080000002c4503905b02b2240c030284029b13039706010e23000b1f0105cc46019a6402c43d01831848010a0f00053b010501010d3b0149026d720a7c7a140c0108054702030f00060e010106008101060081080009010105040104040803000c0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],69,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 218 0x2b2029b02c80c01019b6e2a040d00055d012d262f4701ef0a7c536c02a024010c0000007857020e01d3631702ad02bb1e000501b301028c1602ad01b201e5103801080d000b64017303ca095146221f3602fa250a00000001eb314301ef2402a901c95343011e000863010d02c6490502bf481209060201e85d511b01dc01d51016000727010a1601058c028d31029801ce03e9060c000d3f0101040081000500073d012903bc01d862018102c75f02810c370a1000081c01c61202e834162402ef1203dd0a0a0e000c01010504010404090300060101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨37,2,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],97,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 266 0x1a201bd48315401e3383b650c00053401028d0402df1801b4263903f8520d000560013f01986a040498355938060d0c00056901802c294402a201fa018b0449010a000010000a7b01b037707c3a361f2f19490a0000000b60038137347455460201d91a000817015d01a102e212050198028e0501d5040f000c68016002ed345e0489176c013b019d0a00000001b303892401ab2a0301da03bc01ca20000512010ebc01c702c5010d018c171b0c0d00074301055301cb5b04048e029713303c0800000002a07101d101b401ca049b4502b203101e000c1a01134a0591066e02ce01cc01c810010a0f00070101081e010918010504010404090300090801010700810400110101000100
      (by decide) ⟨48, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_153Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨47,1,false⟩,⟨53,1,false⟩],103,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 294 0x6150103e53030019401860b2b05018b310a0f000a0101050401040409000287354e0b3f097f01bd01be100005620175029901860a4f02e2332c1e130a0000001902862406030379730191030190310c0000006c02157401ae2b204f111010010c32000b53011b02c704020201d60190395e15740e0005650102cc018c4e4201dc6b670201d80d000511010102ab02c87701a51b744804010d000a590105dc7302b102b401800182060c000d01860102e20904029d043e52253a310a000000080296060184046501b06d724806010c2000081901c801970e01be126c01fd163101d90a0f0009420101fb242f03ca042701ac210193250e000611013d7d362c07be03ba0e12010a00000003d901cc01e704a60d070401081c0007090104040200150101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨37,1,true⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],103,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block32 (.nil))
      13 330 0x675c641805837b0c05040a00057e01555001cd01924803ca66100b00065b013004c80a0201dd018506153467700e000501b20101c11301e91806030324492802e2012d1b029d041015000d6b017201c17e4a4b187701fd02c301d81b2e0c0000005702a101dd2a532201aa05a046032200051201d61b1201c801d001ab407808010a00000003a002871f5d3702865b02a40800000003ef180a060402020f03a1550b0190012b020101011237000d68017003e6690396018802fa31060800000049039402d6160e67028401c41102940c010c00000004039d03b236240c030302c4161601ac62029835021000000001bb1d2d02c96504f810030800000001a8039f1e420d757d1f0492310a5b000501010e0c01060a01010800810400050101006d0231421b01f002031a1309018502010c056b0201876f1d7301a10187540537010a0504000000002900
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],87,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block31 (.nil))
      14 214 0x5d023a01a10a0e021360190401910a055902030000570c3c5804020260290730035d010e0000001b01942124100106000000130d16019c273a3031080000003e640b01dd01904822111501910a4f000d55012a33018e0802019701d37917490a0000006301a00902bb281303c302b16c01d503010c000000018002a101bd0203893001cf1801f8290a00000018038e029a02b401b102c10e03470010480102ee30018b02ae2004f12102b403040a0000000107008117000b0c010401000a160104b6127003a90193634b07080c00180101000100
      (by decide) ⟨43, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],59,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block30 (.nil))
      13 340 0x23280181031c124e1f09000601bf01263601be152a0e040800054b012b7e254a3001060000002623250a3001303755050a0000004d3001830d1b10280e21000501ed01c01315433c0105140800000b000e02930147033041019f1001080000004a111b11086d080102a0160005019b012b0f48491c2c022f17490a00000001890a1743019501b10c18000501b8010b2201980603020103453612018d03010e11000b3c014307131d57014920145c470b00052401255d102e1c01de304701010b00080195014f04125f3f2301502a02b302020c0e000f0191014701840502011a0c3b1501aa01010c00000001851d2e4501902a26340b1d00051001354401da4c450e1901b147020a0000004059029551411b7b5e08000000018701ba230d01da414d19080000002601de01ef252c013e020837000c1a019026274601c80e6b081a030a0c000d1101010800810400110101000100
      (by decide) ⟨29, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],55,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block29 (.cons rankNineBridge3FiveOnlycomponent_153Block28 (.nil)))
      12 162 0x4f1e04190101bd02c41540190a00000057083f310801b10c170103b10a0000000501a801d80647127f1f71490a00000001df01b20c734b1a6a08481f0a0000004000094801c701904304019148103b1b4e240d000513013a018b02971a13400c7402dc6b01010c0000000801ba1902a8040101d90f02b5250a2200080c010500810300081c0101a26002bd0602013b019d1701d5018e1b1b010e1400160101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],49,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block36 (.cons rankNineBridge3FiveOnlycomponent_153Block35 (.cons rankNineBridge3FiveOnlycomponent_153Block34 (.cons rankNineBridge3FiveOnlycomponent_153Block33 (.nil)))))
      18 236 0x8d4270699717701a16e25080000000a992a01a904b34a03b705f42101b701fb49010c23000867010601000667017b02010300085a017502590e0c7f01b7043102b701885044050c05710203000001963b01aa01906b01ba028b0208070a00000055018302db01d8473a3d01f30800000001cb01f401ac01ae01bc5b7d1e29020a4b00090d010107008104000801010659016f0201d001d641622d5a018c0508056d025c01a70192352901c3147a01010a056b0201b2461948106d724930602c050c050600000000673700050d01660100060d01570200000404560402000000003b02011000050101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩],45,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block13 (.nil))
      18 138 0x2c702c402c001b1019404e6751f01d20501d36d0c00000001ff0202db02f65f6406049f02c303ae02010c000000205206a502e801e602fb1301059a020a0000000142000951010e07a21402be0402d0028201c0029701ea0a0000000af101e6079f2a039e04e73601d60824000501010c0e0104040000010806000c0e01020400810400190101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],69,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 194 0x3d02b8039503b501d2033975121008010c110007560103cb3502843d185603de01bd6f0d0005019101039201bf1f1859210f0c060401d001e201890702940b01011200000006a93201d7311203030903c201c501884801d64b0e31000540010665010a28013403be02d73748240c0406895902c45a0c070e00000001031800061801063d01050101061f010400810300062b012409947c03bc5901b11901a3029b010a00000013000806010107008104000701010504010404090300060101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_153Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨53,1,false⟩,⟨67,1,false⟩,⟨71,1,false⟩],73,0⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 206 0x1f101f21a018b1d03840f018a49060a0000002571019f6601f031029b03011f0005130172018201cf0192670283212d01d20e00054701018101a501b90202b92b0202028816021000055701030497019c01935d01c37503d808000000010813000e76012701d80401a961140701eb30010a0000003102dd01da01b901e80f018059080000001d05a301b92d0603b86753192402a0010c33000b370106f5056805cc01cd1d01d003b9080000002c27420303060196192502e6029a070c2100070b010103008104000f0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨53,1,false⟩,⟨61,1,false⟩],65,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 271 0x830018001c31a3e0205010b000578015f143e024849681f0403010b000501be012e7b0701976f01db360308000000533401800930180c06040250703023550c060401021400000001f61d25029615153319083200110199011012028626018d018702ef29080d0007400134146001be24039e2201980c010a000000180e03e60203a3541436080000004d4902972c18340c06030301c35d48390f01911033000b4101053b01028003a902a201970b010a00052301019a04bb018b4e694f01f61601a22412010c00000005d25302af402f2006011f00062f010839010a2701052b01052501000002f203d26468064f079957080e000b1c0101070081040005010105040104040903000a0101000100
      (by decide) ⟨32, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨53,1,false⟩,⟨61,1,false⟩],63,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block41 (.nil))
      17 298 0x18b5f3c01c00193083d02d8019b10481000054e01070291622f01ef0193300191080d0009460131125601fb02cf052b01080b0007320154029267351b01ee0404c4028c130a0000004610019903d4035b5f01f502e94701010c23000501c501080197010c01bf012c0201c303900217039b01902c01b83a030c120007740102912207b310284e03c402dc3802c202010c000000048e02c301d82a060c0802025903e701ba1e062602b8030212000000018d019e02c00c0701020203b201c80e01906801b90e000000048a039b0208020204de3a155360029e02010e0000006000092e010301000622010404000000006f6b0597023602af049405fe0f280a1500060c010801000a0c010106008104000f0101004b02000004044a040200000000410201000000001500
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 136 0x107008104000701850105250101c812050c0112192f01d96b01d5040c1000056a01ba3a0a71143f01815d050a000c5001536102b6241806030301806d3348122d513c0607121500051601029a0f03337901ca3a0194018c2d5d070c11000b1a012e247e06b101db01b51e01d2241c0a0f000c0101050401040409000108008108000d0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩,⟨83,1,false⟩],85,0⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 257 0x19102ca01c0037a4a02f2211b0d000523010b03cc2e3d2101bd382f2b01960d00053f018701917765018f0301c90a020c00052d01049a67135e5d02d45e0b08000000010410000c01cc01120804a60185019f686a1a300c000628019801b3240c04711203900b02dc061830070e00000004a504b62a01e01402c5660103220005130103a90284180191018f0487151212010a0000000106150008200106e5250106030501f84301dc6c7101d201010e13000f520102ed02da193401f808019101b14801b422030c0000003101be01fb2501d94b01b10290062902a4490c00000007ad42036f2403c501a12201c35e0a3b000b0f010103008104000b0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],69,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block44 (.nil))
      15 245 0xb7f052701aa028f2b0725050a0d0005019c01722f3c2b01f24205080005018e019b02ab0d0701b928280e020b000555015801930c0802246e60052b6a2204010e00000050029d039735330180019249080000002f01a2029e019a37130c01082f0011019c0102cc01ef4001d80181058a02ad02bf051000053b010204d12202ac416b02d90b03e002a024010c00000002e301dc01c801c801aa05f8048f7608000000018d47023e2302a001a6029302c6010a000000010200813f00092b01080100062b01410712010b041701a001e001f301c6126c02a0121002011218000b0f010107008104001501010004044d040100000800
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨53,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block42 (.cons rankNineBridge3FiveOnlycomponent_153Block40 (.nil)))
      14 99 0x103008104000643010c6404fb01de019e029b01ff028e06010a00000003b13a757d02ac02d1214205020a000024000522010930010701000616010e2c0101060200071a010d22010105008101050081080005010105040104040903000c0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨53,1,false⟩],55,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block46 (.cons rankNineBridge3FiveOnlycomponent_153Block45 (.cons rankNineBridge3FiveOnlycomponent_153Block43 (.nil))))
      14 259 0x290533c0202021d1801a14801900e0005320101af3008180804021f240d2c760188090e0000004e1c0187581803b106000000510c019029173d226e4801cc0c2d0005500102c90c060327284448481b040e4b190e10000d018f012f054641302c023201ba0678190c0000000501c5371b01e101d001010800000001bb162f07043901a10147018a06010c000000234e0299656c48242301013e000c43010152540c1844603a5a310a00000003e5091c02180180773b0c3c3c3024010e1f0009190102a801960301871b0e6c02ed01861c0a10000501011031014502483d264028203908080543023a41270f233f400519030a050400000108008121000f0101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_153Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨71,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 175 0x1d902e24601dc5f0195551d485c184c18010e00000001d903b203a27a039301854e0c136d0a00000005a11d22294901f904b116103500054601475206a803049378513332018b03010c000000010515000a3d013f01d901d5029e019b04aa450f01010a00000004c201a301970a6504e101b601be3c0d0a0025000a08010e2a0102ee1a180801010262027701d503018d4801d80110001600080601010802000e1001010600810400110101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨71,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block48 (.nil))
      13 266 0x3ec070e01bf5635029516020c00067501a919018d02d72128028031080000007501820194080201a201c8570a01bb02030c0000000601bc02fb01d86375650c1b4d0a0000002302cd2401d87f5c5e01f458040a0000005f01b01b3404e143050550000b7001085101f801a60c04482301b601ef300c0005100101e902ef245a04017403010b0005750103a336240905015d1601d46d6b6c10019a642d081400054b011203fc0f01cc640202ca048d0a030a0f0007150102e94b02c04801a17e01d202f0080e000501010935018802995010180c080202019a7214603001840a01021200000005ca02b144071b125507e348010a00000004042c00080c01010800810400110101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 168 0x103020005019e010401000b72010701b2013102820b04a21a4f04960601932f19010c0000000206b3120c040201a101a301d808018a018b1b720601102b0009370106ce06322c01cf5901cf3301d8010a00000001ba0e038d0e0401ed01ef01ae02c2030a2300050101082c01092a01e406ef06040201e504817a01a401f218030c1200050f01010600810000010808000a0c010203008104000d01010504010404080000000600
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 230 0x80288010a5f010e01da0748300c0603164324164801cc06050101120000001d591e03035c7c3f524106010c250005120128038a6a02eb5c0d7b08040a0a0d000801b001d2029c5a1801ba0371019101c30a0a0f000c0101050401040409003b028d7e5f794934039f02c410000527013e04e744140e0a024901c00d02f201d91000055a01df03cb2b720603fa01b101b2030d000b2d01341302c07601830403e86a0d01cd01a0030c00000003dd2c04fa220289028e23060d010a24000b390103ca7b0c041604886c4142074d020c0f00100c010801000a0c010107008104000f0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 219 0x1f303c4251c01af02fc4e01bf080000004e0103a8481808021002b64201964401d6019204011000000002f13203de1612029e01894f4202ef0a00000005b63066030c323e7d02a66c02a0250c0000000186018a1505db019a3d08915c00054901040402000c018e01040904f4020201a4039c4857075a081810000657018501b905e250028a02b802a00194018c010a00000075018304d33905d16201c019082200083f01040100060a010e290103b402b2180802019344510299014801cc0c010e001500080601010802000a0c010106008104000b0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩],69,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block51 (.cons rankNineBridge3FiveOnlycomponent_153Block52 (.nil)))
      15 263 0x2102b5036202ef13110a080b000501e101019903c62b018603080401080000003802db14020255019025086e042666311f00051401d619060402283901a01f60307818010e00000001b201bd671401944803931009040a00000002e5061f4302b701906a0d191106010c35000d3b017f0298019024120c04460194018c04440401924401010112000000210c03031401c40873150401430184302401102e001369015102000004045004020000480f500804021b771e12174a0c00000050010206107c312f1c0c07020c00000036551932120201c03f013500051f011f01b334293708018831080000002449029406019d0901cb4503010a1c0012010100470201000000000800
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨37,2,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 309 0x40409007d01ec6003df02b32f03af01bc029d4a02c416000501d9017306c502eb0203b503c2330d01d86d0a0000000103008117000901e30101820781058c03d001d528140f250a00000004df03b0710203b301d502bc081902ac0a23000b01b401010602000a01a40167020388050c02ad01da018501d70208056502018c57010395650285074101a03008010c050400002c029b364a080301021f580f01fc30602809103b0007660105b31a01ae5f5e01d701c45d08000000616f53048e0d0c06040203b07d13029a05010110000000018301a53a02fc6801cf5106950e029548010c00000002ba04a101862d1e029f03a8019f0190490a4f000833010401000833010804010001000504010404090021058803f3462608a51b546a130a1200090d010107008104001101010061020100000600
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],77,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 285 0x4e270184040e13019f262a040c0d000501db01444477371a113060300900052701501d01062f02067171210a00062a010660011201a74f01da31019e1402020c0006019301996001855e7e10019b4112090a0d0007140100003701fb01ef18233d3f22080d000701a30103be152601810c02b1094001250a00000005880107405c4701b663065418131f0010700102f5018574020202770190018901f601a50f24010e0000000c5703e70e01843d4a05be21070a000000620e680389018045058201ff063600064c01da040202636a02ab2820018e020d000516017c04e01101fe02590191039601de01a101010c13000f36010404000001cf03a001901a1519049d6e01d5010a000000010819000a0c01010700810400130101000100
      (by decide) ⟨38, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_153Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],63,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block55 (.cons rankNineBridge3FiveOnlycomponent_153Block54 (.nil)))
      15 139 0x1f038921115602c7067810090a0d00071c011e01db13454403b4661218010a000e00063d010a3f0101d002bf01892647670103ad7901b424010c0000002c02e6271f01e302df0301c358030a0025000a0e01010800810400083701000000030005040104040900010700810800100101060f015b02000004045a040209000501010004044d040100000800
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],63,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 164 0x481c01f204781a029e0208000000018701b302be05011d0a783902c41d500c0000003803ed0701940201a801ae01c108000000077c01d503300c0802012a525d0e02d80102104600092a0107e8443402ab2001e7028701d303a80d0a000000090302c12b4101af75286302200010320102c301a06c01d16c07018147450433010c00000010019e02b85962433901af01d86d0a23000f13010107008104000f0101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨37,2,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 187 0x292444d0601b0220190093f0c00056901019501cc014a02ca2701c9050800000001bb1f2e3c1b7c01410601d90a000000042601f048300c0603019a55342127480184090202120000003900075a01987a2f48120c04023706019a6d028638060110000000303302ec01ae42019301db01b424010a26000d370103bd028e74040191028e019201c33b2d04010c13000710010c0a010108008104000f01010057021a018d080402026030351e0d1a12030101100553020300001b00
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨37,1,true⟩,⟨41,2,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],95,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 226 0x3893301cb7c58057f080a0006120169029e0101d83001db7b01fe040d00056a0103d95a67028946019004241e030a0000002001cb0e4703bf0c420703fe4801d8490c22001101980102fc028b03e70301a90501dc293001f64e010c1300080101050401040409000901b7019d2e01a8018307a80c01120005270104c601ae6c4b16038c69028b080d0007170104ef4d02b80201db029202df4f02010a1000092c0129341e42019502b301b9051f010a000f0008060101080200060801010700810400110101006502583c01c70709040201925808303b55010e0561020300001a00
      (by decide) ⟨47, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨37,2,false⟩,⟨41,1,true⟩,⟨47,1,false⟩,⟨59,1,false⟩],103,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 218 0x60a0109390105040104040900058301e904019e7101901f01cc31050a0000004f04b77902de5201ce4201f50c010a000000040401042d000a21014e02e703e00401a102fd6801a71a1b6c011100054b010600810300097301e902941402213c542b02d511232501cc0d0e0000002904cc040201910c039e0543019502a0490c00000048135a018801bb5301028d01df1e28030c00000001b7059803f501ac01d001eb018902084e000d370101f501d305881528019c01be1a080e00091c01039f03d34202af07058101b02a6c01de54130c1300140101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨37,1,true⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],95,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block59 (.nil))
      12 217 0x41801c9204817423a040a000554012d018e1d1a0425180c080202019060773d0803021200000001de27790101de0303fe20224701010c00000002bc01c5251102f10701010837000d4f017e04ae4b2a080192781602010a00000078038f2f04b302db01982d090f040a000000211104be019001810b02670489030a00000001aa5001b75a367a1a03ac58390a42000d590148280219154008540e0190028e130c0f00093d012002d202c524120c03032901b601d1019001d84701011000180007060108100105040104040900010700810800130101000100
      (by decide) ⟨47, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],61,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block58 (.cons rankNineBridge3FiveOnlycomponent_153Block61 (.cons rankNineBridge3FiveOnlycomponent_153Block60 (.nil))))
      15 394 0x1972f1702e10401d6028b02b727019859090c0000000e01df018a03a61701801a0b080000006f05049202f77001ff37028501cc250a3600055501094b01e44b02bc01d804df3201e102b603a40d0a00000002e64a03e33404cf390188520282018a2425000501c10108c5180104020256080b05af018201de06030e00000001021800080a010108008104000a01a9016d0201ca01fd01bb02ff31534a3a01010a056b02785f02827d100402022e2d7d01904801c4140110050400000000670260110f080402024e42411f019e22010e056502019a7b3710495802cc020e010a0561020554000801bd015f0401000001873018100402020a7c0a261056050e0000002808233601020184210800000001b20458020252320c018507043200052d01631b12750a1346263001830a0c000d5d01324f02a81960019e3a3301b101840c010c0000004a019c7b43019c02ad0e01bd1237220008160102e701b57f1f0902d001cc0a02010a0f0009170103971801810c4001cc02cf0283080e001a010100040451040100000800
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block53 (.cons rankNineBridge3FiveOnlycomponent_153Block50 (.cons rankNineBridge3FiveOnlycomponent_153Block49 (.cons rankNineBridge3FiveOnlycomponent_153Block56 (.nil)))))
      16 181 0x302c16c1c080c04011a121c4a01b322018002c46c34020114000000018e02be038751012b03b4071102ae01a7010c0000006903ec0549230103b302c10b620a4000073201072801c84a03fa14019203e6019902cc010e000a3b010f65010106008104000501010b5f0103dc02b701947903f10d50028509010f000a1901057a029601e901dd03de01a85a11020a10000a1f018602c0035d5902e6182a1e786b020c0f000e010105040104040903000c0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_153Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],63,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 240 0x14e0189037618117b040a000537011c680b6f077f08019b0800000061036b1802990b0101080000001f08018e2101cf2604070800000053642f018010222f27180133000c01ae010c01b401093e01052e01463e3e019024120c03022e38012a123601b41e0501011400000002833501563b47480d01a34828010c29000c0101050401040409000801d3265501bd0802024c018c5301c90193020e0000002401aa04af146b7661670601270008270107860309687a6204a04b021c0a0000006f01bb02db38019973028e01a266070a2000050101090c010801000a0c0101070081040013010100040447040100000800
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨37,1,true⟩,⟨41,2,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],95,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 295 0x654c08653401be4c3048190a000000675262182b0201da01ce0a1a00061001960148340302a37b090c0a000601b001e10712482418060303110c734848018d02010112140016010105040104040900019301917001ac296701ab4d42770a00000002b201bd07019e0401bb061d01972202010c280007160101d75a01c6126e01a901917416570e000a019701039f48211b080201d1203e370401d90c0000000a018c05b10303ac0436365b400197130c00000004d7096c6c293201b801c10190010a00000001864401887f06040201b201d35b60019030010e00000002fc02a07401f40287780302085d000f3101028701ce775b0499050f37080c0009160104f3110203e7354a47426b070a0d00160101006502110c71170260304917310a0561020300001400
      (by decide) ⟨47, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block66 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨37,2,false⟩,⟨41,1,true⟩,⟨47,1,false⟩,⟨53,1,false⟩],103,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 246 0x61101476601d55a02a6450609000c019c0105040104040900018001c03411019203b05d1b0e081200063501610299018a04333201ff06705018010f00055401b501f7010390310404030800000001dc0c245404020202cd7301be02010c1e000d430151038b0a0204021429680701983c01f6130e000000039a3d2f01b4131802bd0e2b1809130c00000003d5018101bf039c2501b54b010836000f6601170101fe543101f04703018d490a0000006e480190146d45010202e86f63071f0008180101e8592756593d01860183472501d8010c1100091f0136028901f63e0c040e0804886c01d8010c00000004041600130101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block67 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨37,1,true⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],95,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block65 (.nil))
      12 167 0x4026311f1d02024b401540210c00000001600633396d5d03080000002601bd2b0604020190012f312f010c00002d000822019001d4182271151207018f2e02010c00000002cd473643764b061a000717010199018046020e01ca6d23080836030c10000b4d01029a0604019c03c80c01904701010e000814010e690301f4505201cb071d040c00091f010504010404090003a61e067201a4481d01ef46030a1200180101000100
      (by decide) ⟨47, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block68 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨37,1,true⟩,⟨41,2,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],115,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 291 0x1e101d85d02ac5803ea1d01bb46030a100005250130184f02d23702fe02c76c01d90a000000343601ac6009665f30019c0c18011f0005018d019704a60c19029c01b46701a127183001b424010e14000d01e101040409004978026d01b101ab038207cc01d13b023501010e00000005ee6e01a301902e77028d05bd02010a2b000c018e010a0180018302019402de6a0901f82e01b80602010a057f0203000001d8581d6c780201957063029c03020c00000001b102d51401d301d8795f1236010a3900083f01ec02a80101db02c8574002a523370a000000510305b24c5703a101c809732202010c00000002c503ac2d0602dc01d01a038936010a35000801010910010107008104040900010800810c00110101007d02000004047c040200000c00
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block69 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨37,2,false⟩,⟨41,1,true⟩,⟨47,1,false⟩,⟨53,1,false⟩],127,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 283 0x4040900076701ec01da3c02c901a104e70800000002de019d5f01bc029a040204a701c22f1830029e030e00000006bf4e1804911b01b118234801d93c000b0183010701e6010108008104000b6f0185021f02df01800c02026b01eb081210161a01910e05018302040191029919146560115502ca30010c0504000002930c01d81a02940e0284140b273b00067e0102ec029c0b442302bf01b7061a010e00053f01c301df04550a0299032b049502a10a0f000c5b0186028101aa666440018e02b9080000004d04db01ad018d7d02c701c9102e0b0a00000001eb03aa01c30209060303cd4f019a74019011020e00000004c5029b019212422a02f21f01b10c02010c4d000c0101050801040409000107008108000f0101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block70 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],95,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block68 (.cons rankNineBridge3FiveOnlycomponent_153Block69 (.nil)))
      13 239 0x40402c13102e901ae01900c0e02db03bc02ff600d0c1600060a010700810300062a0101910203000530019004020005360104040900241503a803ab300504976c01eb1b3e010c15001301be0101870401000000007f02000004047e0402000001e24201cc30357502c23a16050a00000002d724040204020f40018201fc4301c0240d0e0000003a03a63224120906552e048801905a018e26100101011251000d1a011c069d04b6021446507401020a0d000f3a01790201000002c637018204b901c001b601f4011d01d8241113010e00000001f00a47557c01b3028702c5082b0016010100040473040100000800
      (by decide) ⟨47, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block71 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],63,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block64 (.nil))
      12 165 0x42a35046a070101d840090a000000217347287e2c37190800000053086b35600902016c4e01f6010c29000c71019531350c04016c010369261a623501011000000001a1043301ad6101d81d65072000093b011d552502012865031a3301d3018f01010e0000004d270190125b01b101c51743040a00000001ba3101c602a001a32a0d040c010a340013240101a46f01d00101a2602701b1337a01010c1100140101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_153Block72 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩],55,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block63 (.cons rankNineBridge3FiveOnlycomponent_153Block62 (.cons rankNineBridge3FiveOnlycomponent_153Block57 (.nil))))
      14 137 0x4015801b90b01060000000195347701313b1101d6101c250d0c000000421f1003bd01d001ee091608000000039b01167b019024040c110301b4180c010e000000049f0701c116276b01eb3d704d000d390164561e05018b2406030201a02101c002ff020e13000d2a016136245501e701ab01980801010a0e000b0f01010500810400130101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block73 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨79,1,false⟩,⟨83,1,false⟩],85,0⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 223 0x7702028b520403ae632c41090a00000048018b01b807010201cd2a0a69029c0301010e00000002a501d6326201a31c5f3018790a00000002fa23029801cb0c01fd02d51602d206034800054e011a11039d01c7019f01de61028002a10f00051b0104040200056601ba01c601c401a260028501f34c0296070a0012000e6c01038645012a2d02db01018f0b19240e00052a016301e81810040201c33417146030563b0e00000003b301c702bb090703fb063801f9018a09010c27000b24010102b001a801a9230d01d205018c0301010c0000000108008119000d0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block74 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨73,2,true⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 104 0x618012501d5018e029e3c3425019001901767130c0000000016000c5b01dc01b001d94702018f351f35070a0e00084501ee684d7d0c04641401f201b41e0501010e11000b0101102c01220c0685046d03e14d6c5a130a0d000b0f010106008104000f0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block75 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block74 (.nil))
      14 146 0x40400800106008108000b260108010008260109019a011171010e6b015b0201000001e702cb06393301b502c2190c010a00000002d722080c0c04018f163c4e3b4801b4250e00000004b526022401aa0902f701987901d90a0000001d05c3030c06030101a302ef301901a502010e0053000c10010106008104000601010609015702010300050101050401040408000400
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block76 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨71,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 250 0x1e109181b2d018f494c440b000512011c02bf01a5513a4801900901870d00054001167901d501bc1d02c4018401a707130f00050183019e1d018401d60302a10188324e5c03010c11000a018c019202dc3501ef01810d4878180c000525010901ad01d5050401df029c20307c0c010c00000001f00543512c0c02a403df03010a002300100190012c5d02885e4102a34601cd0c0c0005120107029d515702038d018801cd12010e000553010600810300071a01ca03b1065e727e03a601d503010a0e000c1c01906c01bb03b21c751f01b0080c000f2c0101d9266402a15803c501a5019c03020a0011000806010108008104000f0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block77 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨37,1,true⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨71,1,false⟩],87,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 260 0x1a80e37161004021c01d627097810090e000000039b047f05019e01011d591701010c0000001f1801e42002a25e02010800000065039c241602fe1102a013080000003201ff77390804bf0119084e000f01cf016601d803b50e019702c90401b801f80f0005270101bd270b791202ae03c701de02ab130a00000003f502a402b6029901c401cb42251222000513010498038103da02be6201e1010e16010a10000d410102b92c01d60202cb01916401ef0f1e03020c000000010300811900081b01048a470c045101b7049220284901d10501010e000015000c1a019603892303c603e801b102e405080e000b18010107008100050005040104040903000e0101000100
      (by decide) ⟨43, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block78 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨71,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block77 (.nil))
      13 259 0x2e96a02aa01a92403b00142019e570c010c00000003f42f0c460202a103a1019a040123000501ae0107008103000601de0109006e06ae01f37001d5028001b302c401ac01990a0000001800080190010a63016302145901e103e20298730902080561020300007901f5283023127102ea4801d90a000000483e019a018e01d2044003ec1601d04c050c0000000805b0080e601802da02ba01cc47000510017501e503d9630569390602010a0d00090101051c01d702af02b9019401c301ef4866660d0a0000000108008100000000010600810404092200070101061c015d020f02de1e1002021e01c53b06018a010c05590203160005010100040457040100000800
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block79 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block75 (.cons rankNineBridge3FiveOnlycomponent_153Block73 (.nil)))
      15 102 0x2f503f22d02a44d04c702020800000001901d131004020201db01d56c244803018d2010100402010101162b000b350105ce5f3101bf019001d4038d01b7029c050a00000004041700090e0102008103000b1801080100161801010300810400170101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_153Block80 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨37,1,true⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 235 0x2a3211156f2f2f320800000004373f027b17303001230b17000539015a01d10c06040230018b2a0b301137120601100000006001d20406030301915f335a03010c00000001a36208030102026a765e01020c36000f0189015201c9473001ef3f0b018f01900d0005440102bc0401bc553517024001e5070a000000010600811500065301330a0490019001803301ab02f24d1f4e1f0c0000006202826f01b80803df018001a101c0010a0000000605d82008060202d11c4501ed0101c060010e0000005502c502a4070297483b3c19494c001421013201e16b411b01a502967b600d0a0e00140101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block81 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨37,1,true⟩,⟨41,1,true⟩,⟨43,1,false⟩,⟨67,1,false⟩],95,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 189 0x1bd018e28028d1b394d0802010a0000000292018f0d2901997a08010800000001af720186094802c64a01b0029701080131000e690170028317041b420c08020202a0602a66301100052b0156048201866a604404d00184018a370a00000005850e0c24120c040202a01301c50933029a12011028000b1e010ab802db019a28402901b206c71901c60f040c13000d340102c9018c01d103030a52018e01bb019b029f020c140006010105040104040900010800810800110101000100
      (by decide) ⟨47, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block82 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨37,2,false⟩,⟨41,1,true⟩,⟨43,1,false⟩,⟨67,1,false⟩],101,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 300 0x1c51702c74c025f67134202eb040e00054c0103970602152a4702ec1539010c000501fa01d634483c1a0419143603df40090c00000001d549770c060303019601a9291701b851010e0000000196028501903601be42123c200a060137001201e4017f262a2601a963090602ec01b3511b01d86d0e1300080101050401040409003802b801bf01d006026802ed01b3450193010c00000045721003ac01cf0186058801fb492800052c0148120c03031601cf124d01cd0b039e070503020101120000005903cf01e0018003ab6d3101e30c010a29000b5d0101e003d9267105e06201ac4218010a00000004041400083e0103a6019501800c5a3724049f01cc0d0a00110008060101070081000000004801a801c9038e7201a22a02ef029d02c601d86d0c1d00160101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block83 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨37,1,true⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩],95,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block81 (.nil))
      11 171 0x6ea6302a42102dc3e7e6f0800000070018002b810496375029707021c00054001d332067702c7511e010800000001050f000a6b010b5b0105040104040900028602d2100d02370b03a8038b251200053101972702c4231351059302f106010a00000011000523010301000823012803a201e734058c483a7b1f050a000000010813000608010107008104000f010100650201d2053d4a0201ac3a0c315f2e030c05610203000000001a00
      (by decide) ⟨47, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block84 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block80 (.nil))
      11 187 0x573010040202157b03440101a22e0701011000000002d60a400401902c3f02ab0e0602030c0000001d029301910803a8010b01ba12010a0000000903a301ab0301b301916c0194321101010c00000001fa01850206029b0101cd54085c000501010747018502b313029e038005060000002c01d4060c03032d01c47748741d0c1c000d2e0104aa2d01bf018b3e34029f01d8402d0a10000d0a010108008104000f010100550201a02e0e0193585708010805530203000000001600
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block85 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩],69,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block84 (.cons rankNineBridge3FiveOnlycomponent_153Block83 (.cons rankNineBridge3FiveOnlycomponent_153Block82 (.nil))))
      16 358 0x3f0410501c13803f901cb0b010d000501d80161028802910e301004022e7f02853118470298060201120000006805d106600302010401b202ec6d02c42a000501bf01b347571501d903af496c6d19090d000501ac0110084101800f30090704021d01d134795f4801d840040201021600000001051f000c018f0103af01d84818080202295101ca01d87701c5591b011000000002f401bf711f30100402026b02aa1b01305f01d246070101140000006c01a11231171806040201eb5901d802a61e4b150b0212004d000c01a1010198028b01e9039e3c3101e55d02010a00000004a601cf01906b05f1026c0e0804ce24010c00000001032a00106f016b0202a96f0c1001d40226049848010a05670201be1977300c04040202031501c001901731520f630c060102160504000000006502048018296b090b0605610203000000005f4600050d015e04020000000051020000040450040200000108008116000f0101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block86 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 124 0x1070081040009650105170101eb0926220666030f01cc6c6d01b324010e1200050101072201dc29028f01ad0906018501c2571502cc5b09010e0000000107190008410102bd5f2d0620744e656c039a16010c0f000e0101050401040409005a0198553f1805c301fa0501010a0000000108008119000f0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block87 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨37,1,true⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 142 0x18f6d018d01820b01e51201bd6c250a1000074c0101900298040c02914d085e165a020e0005770104ec1c110301e001c37d2001840d0e000e1901153e3f104e1d02804748490a0c00070101082401000002cc02a86c12039c03b76503080f001230010504010404090001e803890c0401bc07018401d702ab1306010c17000b0f01010700810400110101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_153Block88 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨37,2,false⟩,⟨41,1,true⟩,⟨43,1,false⟩,⟨61,1,false⟩],97,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 199 0x195c1f2101c577029b1e020b00062601ab045a04670601e70529010a0c000548010000000002dc2b020201d305696e01010a00000001ee3d20080402019d557a140221000918011502c2563b018c03b80c019a1a12120f000c5c010504010404090001fb0c0a02d022018103e35d7d250a00000005ce120c031d1a028133486c6c01b412130e00000002db034544022203d83d2f0468380005130101f00101026f02f1600e01a60b01010c10000f1e012401d303d61e4e2e03df7b01b2270a0f00160101000100
      (by decide) ⟨48, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block89 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨37,2,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩],109,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 220 0x40401cb02e66c01b3018c01b402018c04fe585f0d02b80d0e19000501010501c9018901000501da0101880402000001c41301ef05aa01da0184019043030316000871017003e7019030100402024b1b019c018c2201903f01d904020102141b000d4f010d7e01051e017f040100004502a2039213060201a2039e481b01b90202010e190007170101e105c847380e1202b101af02f0010a000000040400000404090001071d000c2f017f0201000047420205ae1603d401b6018c241018010c16000b08010108008104000d01010077020000040476040200000c00
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block90 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block89 (.nil))
      14 213 0x2d50301cf150202d15f0103ab050a0f0007019c0102c401a0018601f3028006c101ce330f2c0a0000002d018405a7039503ec2701e001d824250a00000001022b00080a01010700810400080f017d020103000e01820175024b3001a62f0c08020201e9073004018c010e057102223e73642e0201f0070b7e30010c050400001066482609335b029a6828083500052601660501ef01dc516f0401080b00092801374171355b0201c42e1e120190010c0000005c02026501097f120e6208090c1f000506010618011501010004046d040100000800
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block91 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩],63,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block90 (.cons rankNineBridge3FiveOnlycomponent_153Block87 (.cons rankNineBridge3FiveOnlycomponent_153Block88 (.nil))))
      15 282 0xa03842201b9018b01b32c02be080e0005270109005003bd0a0a1c1b01ac01eb6c0e00064b018e123618018902bc01927810090d000601b601053d01c002a06b01b4180602020201cf1e018401ab22029e051600083b0101b602cc028f01ec3a01bc01ac36366d0a00000001080081180006210101df4b01b41807010201877801b36c234901d40401150006740110018b0167027b4001dc53087f3e0a1c7002030c056502184629095d01a768019f04010a052100052801610201000001f9183f0183255714490800000034141401b9647050543c310a1f00071a0100003a68630c0802027a0f3730304807050d101300053001000003a3252324120906032001e61a482d21661211021217001601010004045b040100000800
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block92 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩],63,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block91 (.cons rankNineBridge3FiveOnlycomponent_153Block86 (.nil)))
      14 206 0xc04018c2e33035801040a000501bb010711018e515c03019401b1600d0d000501aa01a62258580804e601bc02080b000a0185018d6914018801a60d06024b01dc0b02d81000100193012b104901c33d4e0201080000004066466b24180802010191735b0e202401100000003501850201911320110101d801d90a00000003d91c3b1a1b1d0302019101916b250c000000203530340201014e21514001f807020e57000d2d0101d83f1d3001461d1002bd010a00000001c0030201180701a61307018936130c2000180101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block93 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 172 0xa01c801092601081c01c701e1029079272302fd3401140d000d0198010504010404090023019a3f2402b401dd08038c200301010c00000001d902f5321c04802d320e0800000003b001a355172402c203ae5603010a36000c5301a3068b120603034e047814633a6803b92c021000000003d7081f039301cb018e4b01e10184270a00000004042c000a190103a57e3b1248028001c204db09010a0f000d11010107008104000f0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block94 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨37,1,true⟩,⟨41,2,false⟩,⟨43,1,false⟩,⟨59,1,false⟩],103,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 221 0xb0101050401040409000c01bb3c4e2224019301d104677112000501cd0101a302c16c01a4523301874801900e0006018101992f3d0630240c0301ee27260c1f01ad6613100000005601b94403b02c2e236f0f032200074401083e010f01e94c05951d191d05030a0c000f7901794804d07d01983c040108000000656502ff743302830c6c14590a1b0007340102d503bd1d5f157a02b1029f25010a0000000201fc0186180604020f038c1548236d3c0b0210000000010700812d000a20015f04f40e0502c20302cf01b50c0303010c00000004041600130101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block95 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨37,2,false⟩,⟨41,1,true⟩,⟨43,1,false⟩,⟨59,1,false⟩],103,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 211 0x1c437257906060301db48074130180f00053c0104040900493801d23408020201d801c01404010c000000461e02c73501b068387378192300052501c06801d01a0286742b21441e121206010e0000003f028b02972d1017190557052000052e01e001ed018f1f01a2733d11080c000f7101763202cd018f01992101857d0d0d000511010180038924424102e8311e4e010a000000370a01a82b5003a1232413131d000a16010201b701d849437a1a1434490a0d00091c0103e5040c7102b41901bd0308000000010800811300110101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_153Block96 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨37,1,true⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩],97,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block94 (.nil))
      13 288 0x460531401bc2b018501cc0a0c00050299014701a7230d2e4353500c1001800d000513016a2a3d01cc01873b01a4101e04020e000501920101802601c14b7b7e01a20a000501900110683e7f0101c77104040a00110196016502125f1a5934603001810b050a05020000385e033e04477d5c041b00056a017d2f11230a300183210800000001a0550c01c01510271517000a3a01214d01ef0c08020211481f48300184080401100000007f107c1001da3c0e25065d06010c00000034724e1c01fb1f0201083100091501681360107e15018f5a06010a0c001159011201ce3f0624481601e9018a2a1b0e000a3801050401040409004f03d20602b3110301b10640030a120009190103b01412060a03ad686c1b3401800a0c10001a0101000100
      (by decide) ⟨48, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block97 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨37,1,true⟩,⟨41,2,false⟩,⟨43,1,false⟩,⟨59,1,false⟩],117,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 196 0x404090048584a0499020201fd02bb08301801d90c00000001071a0006019e010a01a601040401850401000002950198665f7101f6100508000000216c04974e120801de48018f4306010c2700075a0112390d01c60606040401db029c472701d5250e000000023a018b31531d18741e01c02f020c00000004bd01b40a0e06035801d0018b040183092801864e2301011200000002f7018c04590f0c7c02a001b8090a53000a0101070e010107008104040900010800810c00110101007d020100000600
      (by decide) ⟨58, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block98 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨37,2,false⟩,⟨41,1,true⟩,⟨43,1,false⟩,⟨59,1,false⟩],127,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 267 0x404090003c202c66b0702c6262b01d701be1b0a00000004ff7d485b612003bf3602ef0c240008170106cb01ce5338028303e301d95a10030a10000901bb010e01d90104040187040100000199019601814c0b3101d05302930b0a000000038e0190300c06041d01bd0190480168024d1a040102120000003801c0466d01e01e5f062a40000532015102d501960a01b7603401a8028402f2020d0c000015000c4601dd0190543c3101da03019a08010a00000006e505a601b51601bb200b1e02a6070299220005160102cd02a702bb0198051b02ed6502ad0c12010c13000b2d01010700810404090005c303f51601f20194063102b8029a0501010c000000010400812200130101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block99 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨37,1,true⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩],117,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block97 (.nil))
      13 167 0x4f301c502ac1c4e450e01fd1201910a00000002e225018f120c04192d01946d23201c01de06011028000848018502a9123a01aa01f201d701c606060f0006280104fb14020278357601955801a73d0d0c0000000189059702c43b0201a603a40c241e0623000f4b010107008104040907000d37017d0201000001942301c001a8028e028b380106010a00000001be1f0901b9019902e07c0a01c50a09010c2a00140101000100
      (by decide) ⟨58, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block100 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩],63,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block96 (.cons rankNineBridge3FiveOnlycomponent_153Block95 (.cons rankNineBridge3FiveOnlycomponent_153Block99 (.cons rankNineBridge3FiveOnlycomponent_153Block98 (.nil)))))
      15 448 0x1f0405a6029d01c303c501c8106c029f21110007180106c802ca6c110188477c02aa0302c302c00512000c02cb01056d01930401000004040900038101e5020202197801b42e01ab204801c014041d0005180104bf01c8074818060428029d0c62660503aa06011000000001081a00061d010a9001900c2e0c303e05f22a430a0e000b01ef010b01e101890100050e0101880200060d017f0100050d017e0402000000007508000502a1017404020000018c029b04422a1003a31b4e065a0d140005270197772212018003028a05010b00063901d601d50c01d4018c01b001db1e012612130c00000003bc3001d42c7001b750780c012200051201ea0d02019a2402fa060c01b2030a00000001ab029b02ad430185381f020800000021000c51010282506d141c019b38796c01d90a0000000a01b67801eb027001f8018750020a0000005503d24001d701a03201eb0281028e0f27010c36000b0f01010700810400060101064c016d024501f83d018501cb1c214b08010a056b020c5001bf24320602a47008010a2000062401670202130702b21818500e02010a05650238514e0804024c462d361d110c050420000501010061020000040460040200000c00
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block101 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩],61,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block100 (.cons rankNineBridge3FiveOnlycomponent_153Block93 (.nil)))
      14 299 0x4325630104302d306820070b0005019e01331c2a3b3a01923160080000000801873f34036120101b31380d0c0000001f100b01d606040101600181073701012e00054201bb301602164b1c482c310a000c0184010801cb0147040100003b018666534d23060000004f3e0c240c0802010a3f0190271f030e00000001df5223016c152801801b016b010c32000b3f013807390802014957314e01020c00000047029e01bf4c6213018330019c3101c0010c0000006c01c801c178540d0b02c73a03810a34000601010e3701a301cd07028504010101a202b8152a6906010e00000002049501300302150b018301a26a380182210e29000d22010107008101070081080005010105040104040903000e0101003f02110f1008040201011d033d031804030210050200001800
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block102 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩],71,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 207 0x201042b020d040578010a000601a801342c2d150301022e1a16600b0005019801546e0d37232d2a0700051a0107042f250501b90202080000001767132201a50803010817001201010e1f01071101014b0289151f04240109000b6c010504010404090001ea01a70c3132240501ff25010a0000005d5417105e7d03028d22030a000000060302016c01803c4b2a1201010c3200091701111401ce4e01b80c1401d205020a0e000914013b2a08671601ea01a2370a000c19010797522601fe03029901ce01a2080e00160101000100
      (by decide) ⟨35, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block103 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨37,1,true⟩,⟨41,2,false⟩,⟨43,1,false⟩,⟨53,1,false⟩],117,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 230 0xa01cf0105019001ba1b682602a4018e01900e000511011803f6531e01bf6d0c6c01d8010a0e00086001e801c9033c720d0283028c01d86a02010c110008120108008103000e01a8010187020000040401860402000001d17c0e1207020201be3030601a0005490147180604021a69552d1c1d660c010e0f000737010202cc5e01eb330103010800000003e768034301e5190301be0185021c00053801a805651e02e5095f0199040202010c0f000f450104040900040409002523081f01f1029604810306010a0000000185048c0c039d134f01dd0d0826001c01010004047d040100000800
      (by decide) ⟨58, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_153Block104 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨37,2,false⟩,⟨41,1,true⟩,⟨43,1,false⟩,⟨53,1,false⟩],129,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 173 0x39f01d21c60485c019101de0800000f0005019801029d3b5302556c018221041b01bd0e0005670169092f326e02e24f7a5b030b00082e0102e5038604070a02e301a8020181575a130c1200071501456c01a33c056001d41502a1130d000d5a01092e01018904010000480b01ee043d48511c018c0202010c0000000901e101b70e472a4e100823000920010404040409000404090001b702f602b932021d019d1306010a1900120101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block105 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨37,1,true⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩],117,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block103 (.nil))
      13 118 0x2910c173601a329075c040b000524012c0e01ff5401af01b8013611020a0e00082a015d03b41a2a065c02020900051301121201d603c001fa02c602930a03010a10000d22010404090004040900010800810c000501010f230104047d0401000002e224490201e712100206010a14000e0101000100
      (by decide) ⟨58, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block106 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨37,1,true⟩,⟨41,1,true⟩,⟨43,2,false⟩,⟨53,1,false⟩],149,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 202 0x603f1019024120c040d02f510204d434801a82e0102120000002a04ed120c0802300195019a2301902a0601bc020101011200000002ed03cd7b4d0f30700818010a00000002a901853b73240424120c0303b3018d0301fc2302105b00070101052e01c308040f122701db7401ab4801b4250c10000831010e5701ad04010000000003a201db7448032e01cb02822c029824010c1900060101050401040409002a029514018c5a0282018a48686c04010c150005090101030081040011010100040401a1040100000900
      (by decide) ⟨74, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block107 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨37,1,true⟩,⟨41,2,false⟩,⟨43,1,false⟩,⟨53,1,false⟩],149,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 243 0x2019d01ed0255654d4003d102dc0a030c000000010200811800054401c10100064401c00402000004ff06018701c01d01e21201f00182030a00000002a603e43501a102c67d01df0d0827000b7101010700810400073601b30100063601b20402000002b701fc0190241806040202a932552538331201c646010101141f00083701087301af0100067301ae0402030006190105d63024060303164c01be01b3070602ff020e130008010105040104040900029e029f019543019e01aa202212150a1400051c0103c60d0c01d501019303ad02b32f070a0000000108008117001101010001a3020000040401a2040200000e00
      (by decide) ⟨74, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block108 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨37,2,false⟩,⟨41,1,true⟩,⟨43,1,true⟩,⟨53,1,false⟩],167,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 224 0x403a501cb0106040201da02ad2712212701d90e000000059e200804024f01863102880401940a420f01011000000001c3058501ca0904a30401f42d1b7464010c000000029e0d01a001bc04903e02010851000843010801000833010404090003a003893101a7300c06046303df78600e3a7c019806040102140000000104008125000d5d01083801b3020000040401b204020000018550615f5101a201870601a47d0a00000003e4080402020d6428270190302c0194010e00003200061501945401b9018e2401be02b67248010a0f000509010103008104000d0101000100
      (by decide) ⟨83, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block109 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨37,2,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩],149,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block108 (.nil))
      12 334 0x40400800400075f01cb010005028f0104008002fc0390028e100402020191370e7901f101d802e007021000000002d201d2301004021d028702e66c244801a0300403010112000000560bde2301936b0192484612094600053c010e01b001c7040100001c13048725755d7002bd01e16c02c40115000701b1018f6101b50803af019e0a0606010d000c01b0010901ae01b901000601ae01b80402000008cb3701ee039c1b3c02ac30110006490101b102ec03ff0c08020202e503b32a1801d20a01010110000000058f01a801b1019c3b02a32202180129000a1c01028b01d802b2019302e8018002f101880a030a1300090101054301c50401000004e902ba0a02c32601901a0901ed02556d0c1700051301038040533402fb03b1211e03040a0e00060c0107008100000500071101b70100061101b6040203000501010001a7020000040401a6040200000e00
      (by decide) ⟨74, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block110 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩],117,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block109 (.cons rankNineBridge3FiveOnlycomponent_153Block107 (.cons rankNineBridge3FiveOnlycomponent_153Block106 (.nil))))
      15 163 0x3000504010404090002d96c5601bc0201bc02030810000e0191019f0100060191019e040200005f0189602e5c01967a1a2c010a0000001406313b372701962060210a2100074b01570180044a723c300177190a0c00065001ed243d542502fe0c0108000000763810480c09200d03b6019701d1190c00000002e12001c0450804019002d002a05c04010c32001c010100019502000004040194040200000e00
      (by decide) ⟨58, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block111 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩],71,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block102 (.nil))
      13 229 0x322e01900220290f0701bf0b000520014f01892d0702210c63018c050a000000180185082e1b01a7012d021b00050e011f3072102e6230662a010a0b000b018201047e01d102306201be1a460b0005018901650e01954f021d3b3a4801cc0c010c00000061046301a05401cb0101081d000a5001ae35020190014d3001a101010a000000335e7d2409030317665e02ec3b09010e2000092001028e01e41050361b12060301880201ba02d301c00901101700070101091f019f03b223029802ca03a1735a18030a0f000f0c0101080081040013010100530200000404520402000000000e00
      (by decide) ⟨35, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_153Block112 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩],55,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block111 (.cons rankNineBridge3FiveOnlycomponent_153Block110 (.cons rankNineBridge3FiveOnlycomponent_153Block105 (.cons rankNineBridge3FiveOnlycomponent_153Block104 (.nil)))))
      16 235 0x558019f04010000019e019f6902da03018e03de3c01a0030a00000002c7013203018d0288511a01880702bd010c000000010600813200051f01c72c3c4203dc028e1c0614010a0d00065a01070081030006010105780195040100002d01e9016f01b301a51a01f00800000001d53339481806040201d8026a6c0184024c040102122b0007190108893b6202b801e002e2516b6c01b420050c000000150006340101b51e042a160a019f5e44019302c202010e12000d0101050f018b0100060f018a0100060f01018102000004040180040200000d00080b01750401030005010100040447040100000800
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block113 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨37,2,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],87,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 176 0x2830172c1c1808026e791b018c2002020110000000683c6b1806046b0301b50b235f02010e00000001b85f018a430101cf0f0402a0018d03010c00000001ec524001cf019302970305014a000640010a18018c01b33b2854018d1f01a60d070d000b24019d05344f03b5521025080000000425183401951d03932e08010a1a00090d0101070200111c0105040104040900010800810800130101005b02314708450546471108010a0559020300001400
      (by decide) ⟨43, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block114 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨37,1,true⟩,⟨41,1,true⟩,⟨43,1,false⟩,⟨47,1,false⟩],101,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 197 0x214b472c022c0a2c01bf020a000000019a6b0c1d370c3b1e38300a0000006d4534240601904f3505080a0000000838081601ef702101083700120101050401040409002b2e6c19354a7e6b48010a00000006fc24019f2c2f7706000000342b0b3c01c001db202f262e02010c2d00091e01018f7601e001101209060301d84801fa071e01011015000b3f01311648018f4502c91976080b00072901157301dd0d6f01d802fa01080000003d290189094901925112060301d803802d040e2200180101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block115 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],87,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block114 (.nil))
      14 380 0x28d01ae0702af3d75296b01a202c431640b030e140007180102f26a52019f1e01eb01a803960101a3100014019a0175040100001b01a63c413a1d01c301d602110006019a01c609193a3d220e0c060429670248019030120401021400000001b7029036018b1977361308000000303801c908040263101f01a847020c0000000a01af6b03018201c0212045000e01c3010a3701e41e4901a0361201d6030a00000002a46d3055054e553b3c0d0a1d000901010a01d3016d0401000001ef018f3f1c4c4f0601cb0d010a00000001cf018205020a3c01927a01a0070a000000068d038324019b04053f02851b0306010c39000b4d012f01d201dd165d184801080000000201da01456b6f4b766f3206010c000000315101d5392d060301d86c0401c34832040e0000004002bd02ce01b7018b17019b020842000d01010836016d027304052503652d7818010a056b02018a195e07018f13322e28090a0567021201af5f0b7015282642010a05062e0007010100040465040100000800
      (by decide) ⟨43, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block116 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨37,1,true⟩,⟨41,1,true⟩,⟨43,2,false⟩,⟨47,1,false⟩],163,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 133 0x10800810400054501d1040100006e019b3c30180c080201d64c3030093f140201021200000001917601840190034276684947573a0c00002f0006420108008103000d4c01bf040100002a303a7f124a01b801af081000080101050401040409000701e51b01bd6d234603080f0005090101070081040013010100040401b1040100000900
      (by decide) ⟨81, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block117 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨37,1,true⟩,⟨41,2,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],163,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 263 0x4040200074a01d70401000001d9070006029e01d8040200005c01a30c03030188754701a732650302020e000000470c049f01804203a41c01816f1128000501ca01107001c50100053b01b47f285302f23548019015340c00053a018d039a01d86001d301b237392d0601d5040c0000000107008119000b3501d301000535018e2c34624a68019c2c04010a0000000180721545480e580285018c49031d000d3501057101c10401000002b21301b6390a4950043d3001a81300051001525a307a1b45612f24020a010c0d000c010105040104040900029b461e7745053c400f490a10000510013b4a01bd0a03c2122401080b001201010001b3020000040401b2040200000e00
      (by decide) ⟨81, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block118 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨37,2,false⟩,⟨41,1,true⟩,⟨43,1,false⟩,⟨47,1,false⟩],183,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 242 0x404010400810600060101073001dd04010000010600810900051101df0100061101de04020300073c01cb0100065901ca040200000500054f01d9040100004b01e603bb7d4a3648483c0d0a000000019301f3018b1703ac01ec3a07082300081d01e6583f5a01ee02d860600c3f12040c0f00080101063801c7020000040401c604020000346c019b0c018601c30185240619000729010701aa76470c060401af2b2a01a20b01010e120005120101f5227701d81977232302010a0d00052f01029c3c120906030b02b9476e236902020e000000105974018060100806027701897f014501bb7f0101122a001a0101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block119 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨37,1,true⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],163,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block117 (.cons rankNineBridge3FiveOnlycomponent_153Block116 (.nil)))
      12 113 0x38074001db350a5202020c00050e0147514e431b4c7f1503010a0b000914012c36260b01f05501a719080000000e000d1e01050101080c0101ad04010400050101050401040409003a1c01a40c060402026e203030240d0e1400050f017f1301a33d25020403080a00140101000100
      (by decide) ⟨81, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_153Block120 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨37,1,true⟩,⟨41,1,true⟩,⟨43,1,false⟩,⟨47,1,false⟩],229,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 200 0x40401bd614e57019e2702cd01f108000000018a2802b40c6d250903eb4a1e00056201010800810400093701a50100060d01a40402000002a70700062a01a60402000003e15f737501b956192f01af0e02030c15000d29010285020300052401840402000005c77e7a03bb01dd1b1501ba06010a0000000018000b1c01029d0401000500135001051901fd0401030005010109380101ff020000040401fe0402000c000d1b0101f902c7087901b8028d01a11a0800000000120005040104040903000c0101000100
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block121 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨37,2,false⟩,⟨41,1,true⟩,⟨43,1,false⟩,⟨47,1,false⟩],273,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 217 0x6a71f7c01851814413b068f01990c3d0c11000601d5010300810300056c01f10100066c01f00100066c01000000000400055c01bf04010000040404040900063803884d0380300801a80f020a1900095b01018504a3038703c558293f018f310e00057e0102de5c4203e805bb5e060a000801010e4101b50100064101b404020005390109007048018d0203f8346f7d0c3b01010c1100093e0105f00905a3067b3b0101080000000e000a2e0102b7020000040402b60402000001e9023801f90c03ef4d0202010a1b00050901010800810400090101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block122 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨37,1,true⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],229,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block120 (.nil))
      12 271 0x59301ff4544025e34207303f502c4250c000000038e020d702c06e4491c02c70521000801f80103f801fa02dc180802058501954b0601cf3414010e15001201e401df0401000004041b147302fe0c1004c9028e0289250a000000010800811d000601c0010900010300810007000a7001b30100061b01b2040200051301010500810400095501a90100061101a8040200000105008102ab020c00057d01aa04020000029b01d51901852871063001c0010a0000000501a901d9220499492021000510013a1501b402ed0601d601da01080d0009300102c92745691d7702024201be01c002b807020e00000001d703b101cd4a01ab0283476101bd040a270016010100040402870401000000000b00
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block123 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],87,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block119 (.cons rankNineBridge3FiveOnlycomponent_153Block118 (.cons rankNineBridge3FiveOnlycomponent_153Block122 (.cons rankNineBridge3FiveOnlycomponent_153Block121 (.nil)))))
      16 355 0x404008002d401f701f8040204c20501ab28480601f22817000501b401301004020201821101c602af283e2a420601d801101500084d01a0021135039d2e0287103b01d540090c10000601eb010301000601eb01093a01f701000653012d01ad02ac0201d802b92f4901894f0a0000000014000b01b40102c5020300050c01c401000a01da0102910401040005019901e501000601bf01e404020300072d01fd0100062d013d02e0019c030301a002903602c421047c01010e1400050c01090000000400096701e50401000004041b66018002cd02ce4c01a848781602010c00000002c725039f41030301b202ea6c5f782a0005230103c816029c02fa233f01c461080000000c02fa2837024b02b76001ba065f020c2000090101061201092d01df04010000010800810900051301e1040100000500071d01cd0100061d01cc0402000000000700051101b7040103000501010001a3020000040401a2040200000e00
      (by decide) ⟨43, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block124 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩],45,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block112 (.cons rankNineBridge3FiveOnlycomponent_153Block101 (.cons rankNineBridge3FiveOnlycomponent_153Block92 (.cons rankNineBridge3FiveOnlycomponent_153Block85 (.cons rankNineBridge3FiveOnlycomponent_153Block79 (.cons rankNineBridge3FiveOnlycomponent_153Block78 (.cons rankNineBridge3FiveOnlycomponent_153Block76 (.cons rankNineBridge3FiveOnlycomponent_153Block123 (.cons rankNineBridge3FiveOnlycomponent_153Block115 (.cons rankNineBridge3FiveOnlycomponent_153Block113 (.nil)))))))))))
      23 234 0x4e377e0c660106000000180c030502022e02050a215f01010e0000004602172e134d4b4825620927000d01c9017147018f770a576561060d0a0c001701d401570200000404560402000040391c6f0755010201010a000000039405018504201701a14908000000735438180b404501f10800000003971e3e3d01874543090800000005ee720c0191392d01ab03084f000b4c0102c5047523200501ac1101020a0000005b574d02d3084e01010800000001c70603141b5d4c01d9082800091901018f02ce122c0903b74023140f03010c10001522014b020a2f201e522947010805020d00190101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block125 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩],43,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block124 (.cons rankNineBridge3FiveOnlycomponent_153Block47 (.cons rankNineBridge3FiveOnlycomponent_153Block39 (.cons rankNineBridge3FiveOnlycomponent_153Block72 (.cons rankNineBridge3FiveOnlycomponent_153Block71 (.cons rankNineBridge3FiveOnlycomponent_153Block70 (.cons rankNineBridge3FiveOnlycomponent_153Block67 (.cons rankNineBridge3FiveOnlycomponent_153Block66 (.nil)))))))))
      21 342 0x34018e0f3a40381402e801d80c00052301237d3901b0027901cb6301a62f0a030c00000002ed4b02ec66453e1608061e00051101544301d30631028601e50963010a0e000b02a7014203b5013e02e801860a4006030d00052201c26e313f0401d902db4c02030c000501be0105a113256a04fe028b4312010a00000001070081000016001001d9016d0201b0226b1a301004021901c1755b08010e056b02784e01b70e3c2c02a61402010a0524000501a40167022901846401ad3e09300108056502250f4639120c12019060310a0561020520000a76015f04010300086b013f04010300065d012e6201901e600288200194080000006c6f01cd02900c66200c03020a0000003102b14a7818580d1602b501910a0000000902b23e780c0604023353019a6030246c0110000000018001b801a9106702c304323a5501010c570009150104040200060a010108008104001d0101000100
      (by decide) ⟨21, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block126 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩],39,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block11 (.cons rankNineBridge3FiveOnlycomponent_153Block10 (.cons rankNineBridge3FiveOnlycomponent_153Block9 (.cons rankNineBridge3FiveOnlycomponent_153Block5 (.nil)))))
      20 139 0x1ac02a602c81f0302ba436003d40e041000051501602502942902ba01a75a05d1019a0701010c00000007d504f331028a01f202a5573008000000010628000a6e013a01b202c3018f01a001fc02fd029f211611000a18016e01ed57120501f35105a503ab1f0e000c190102df355207376b02eb02fb3c020a000f001e22010108008104001d0101000100
      (by decide) ⟨19, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block127 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 172 0x1f03f70402024b4701ee1f3e1c370e030e0000001d01b2093d018a04025401b26401d84008010e00000002c901f01101f06901d8460308000000018e0402053359696e01ba6401020c0000000281030194143002018e01c810490a5b000d6c0109e305ef019e5901c802a0530296029e490a000000063d04c701dd3503be7c01d848010a2400071f01040401030081000008000a0801121c01010702000a06010108008104000f0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_153Block128 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩],69,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block127 (.nil))
      12 219 0x18b02230762021d6c02a6020a00000001ec67018a01a9333c029017011d0005500104994271211e04023704896d5f0c48010e00000001eb03c27c02d75901d836104a0a3e010c00000002bc02e32002b6018a6c01c001083600091701076003e702e95c0e4903b012010a0e000b01840102874301c202912a040201d27201d86c79019534020110000000049574491b36240c034a2901d41401c402e515300302010114000000038e3a1b484d02c01001a301ef3244000a19011804b002940135038202865801e8050a1000170e010108008104000d0101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block129 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block128 (.nil))
      15 122 0x4040200060801081f0105710108010005710108010011710106060104040800040408000191018a01f604be6c07b501cb2c3c050a000000019105e6252502f5049e03b301a1363501010c0000001001d23203ee690301d901d503ac066c02c50c00000001034a00061001080601010600810400150101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block130 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨71,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 87 0x6002c36802d802b6122101cf01d403011000053001058001902e7b038501a20f6168010a0000000103140008240102c1390195061601fc27690207ca04010c1100091601010802000e1001010700810400110101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block131 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩],75,0⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 321 0x332101c87c02020901876030015f1a170e00000002018a32196802821e401e1f0005029a01084901cc7b083573785f320a0000003e280194305702e7430402010a00000001853e42051801840190190281070a00000067730196061701923801d0083d00080101086d01926c286c392e01dd019d03dc0d0a0000000401cb5102df6006040203b02b2f120196018a23021000000002db01d201bd0d070f029e01ba02c421033b000501a50103e11901fe022303980187605a0601823f0c00000005ad091201840903c0018064029409240008170102981303cd020202fd01897a02bc450a10000f66017801c803d10c3603e62527566c6a030c000000607f6a02bf01bf02c172786001b4230223000c330101920d01854607cd6b5201f201a0030a0000001502e202a601f101a001e2028c01a001019d06010c2800120101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block132 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 307 0x1d702c20802644004020261386102c602a10e00000074038501fc4f76028401c101a7302400054c0101dd028b059203a9363b0b030800000001a301a8491801cb09018401c401fb028818010c2400052501c42e0239059816195040300b000601e201aa4b018f01e901ff4401e71103020a0000001605c1059a01fb01a849061d001301d60102bf02bc1802a501b404d551730d00067001694303ae01e956049e01fc1d018b0d0a00000008bc0498029a2a785e019f01bf5c01d06b022500057501d50293022b039e01c9018503480d000d340105049206028f48120c040202c40201b2246c6e01d7100000002c01830494066501a103e801dd01010a2900090101062c010c32010702bd02c403ef304002f704b401f96b01010c0014000a0e01010700810000010800810a00130101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block133 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨67,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 256 0x5c1b019c601701ba4f1e121e120d000512015a2f4135140201ab210e3c019c0d00052f01740901817a5a7201f00d080000006c65240c6008018e0294180006620102d70a031779445001434206010c0e000e01a201ad01d40e277801bb019e49080000000f02a00c034206040201b701b101cc0d0c0000003a505d080305dd18290194040a00000003ea01a23801c4019b02f04c4206014200056d01fc02c45601ab01b401b702a42e020e00083b010c1c01a569201e0101d301f70d040501d86d0c10000b1901048d04cd671902cc51124e54010a000f000e320102803f5802c00502a001ef0704020a000000040414000c08010108008104000d0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block134 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨67,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 283 0x3e4f7e01880402587a2001902f020c00000001b903d702ff0449018802ce0c3e16022200062a01d201a95f2a024f01fc01f56c019022030c0000000685240c018e02901f01cb0201953e0324000501a60102bb1701c13203cc720600000072018103e26d0105e401e021081a000f01d60104c601ca040201a0414a02953301cf0c130c0000000d0802a7019203a50b0381250822001132010a049402a2150480240903a80800000001b7018e02b805bc01dd02ba040101010a210013680103ba02d31c01c901c4019501805c3016021100051701110187018a02e601d801d80193590402fd1b010c00000004041900072701b302826c019c7d02d80185019a02a0250a0000000107008118000e0c010108008104000f0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block135 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨67,1,false⟩],69,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block133 (.cons rankNineBridge3FiveOnlycomponent_153Block134 (.nil)))
      13 238 0x35028004020b01c7180801902010010c000000697d2d3402a1342a20011d00061001e56232086f1b4b4508000701a50101d80e01ad2469018604050800000002fa3e01aa167a5602da3103020f040c00000003c001a13778019b7459310800000004043300120199014f02000004044e04020000181a681b3002019230044c0e030c0000005a01ed01b459135b04022600050e01c102b33a431e540a030800000001f3075c0173350a03f836130a1a000b42017c420408018a10156b0190010a0000003b3c03901f03972c3c6d081b00091c0101e4020702ed120602c70f15361201a236010e1300160101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_153Block136 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],79,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 234 0x27506901a00c1b060b08000000055d01aa0b0201820c02602807020c00000001a50c08021606463005660d190c000000075e5e019237190c280c3a000501c0013601e2093f2401ae05020a000e5201620901b0181004020801ba1f117814030101100000006b01d40c0802677a100142420d0c000000058c03a349084e01e53f018620290a00000006d401bb3116701b018f310845000d430101f601a91d452e486a036a020a00000001ca4401b512034a0508081b00071b012b03941c140712060301d81c500e2c01d433041014000d1d013006b001ef08018102cb02d63402010a1000160101000100
      (by decide) ⟨39, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block137 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],97,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 270 0x28101c601815b01c4405f320800000004ea01c10d48536c0c0108000000019803c401ce02b9090206000000018502a11a039d7b0f5001f130010a3b000f01f6015501ce018d0c3c01ba1e03b765250a00000001ca2b02c81e0402ea3a0e56124c250c000000010527000801be010b02cc01be125e01be6a2a0190490a0f0007010105019201b3019b191808020201a03a01d63c54480706018324180802010216000000058f034b5f02c502c805019835260a00000007dd06035303d30201f35f01ba2b243f000e3701eb2c3202a902ba02d4480190242202010c11000a1c01d704f56c1f0497526020018c0236010c1000090101070601081001050401040409000107008108000f0101000100
      (by decide) ⟨48, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block138 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨23,2,false⟩,⟨31,2,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],101,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 209 0x19f2001d801d85f3e0c380187490a000000266c038b01c95748483101a7011f00051001d137257c4a1d700103aa0a000601aa01d51e2a028d02d201a9018e3218010a000000124203ec5f494102cb0d08000000028901aa3401b601e3019b0201082e001a01010504010404090003ef0603831b05aa100401080000007305c25c01a903800b03a72505032100053701080100073d01b305ce12683301bc01c5421401ee66070c1100092f0105ba01dc240191028c01896201d866070a1100070e010a08010107008104000f0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block139 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],79,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block137 (.cons rankNineBridge3FiveOnlycomponent_153Block138 (.nil)))
      13 264 0x4f02d8236d301004020203b0612f3d0b01018c3317010114000000028604a71f0601fc0289180191018e020a000000019c01ad4867018b024807a9083c000501bf010843010586038d235901c503163146030a00000053615b01ac01d81802e402ad01cf1f0005320177070297331505d2073e01db201c0d0c00000001040081001800083201f21205f001a91706c90202df51010a000000078101785f481008060402fb028f01c4142d0297660502122a00070b010107008104000601010630016b02315e3d0140602008040202a2015f30018008040301011405670202d124125f01c11a1001f50805042a00060b0104046504010500050101005d02000004045c040200000c00
      (by decide) ⟨39, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block140 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],61,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 164 0x10704000801a301060601040409000404090056029b2404070396566d24010a00000005d1684c018e01da04957126080000006701ac170f029b01db520b01b401a00a000000180e3702a055163502c002fd040a49000d4e01028e03029a02e91c01944b250800000029532403990f037068244801a001a301010e2200071f015402cc08010601a401a3492503a501090c1100151201010800810400110101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block141 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block135 (.cons rankNineBridge3FiveOnlycomponent_153Block132 (.cons rankNineBridge3FiveOnlycomponent_153Block131 (.cons rankNineBridge3FiveOnlycomponent_153Block130 (.nil)))))
      17 204 0x60601040402000717010500810000010407000901c8010701af010600810000050006060104040800040408005c1f019c30306503be4e1200053b01d00c028310040202063b0197464a029804030210000000018401b67701aa02ce016c6308010a00000001af01e603bc019d02840201350005100101b4018801df513b3301ed01080d000d510102dd01ce01e0028101e201a902070197390a0000001502b95703f30b1918060404c201d802b212250e2900060a01030081000005000c08010108008104001b0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block142 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨47,1,false⟩],49,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block129 (.cons rankNineBridge3FiveOnlycomponent_153Block141 (.cons rankNineBridge3FiveOnlycomponent_153Block140 (.cons rankNineBridge3FiveOnlycomponent_153Block139 (.cons rankNineBridge3FiveOnlycomponent_153Block136 (.nil))))))
      17 268 0x1dc3c1730291f0196029a483c0c0e0005370102d8015211028f1a0a2460790c00054001917b383f0a021302d5482a1e0345010e000000048209030192350c01831248543c010c000025000a3d018704651f436a4a02c002806d0a000000028e5d0604021301c55c106c012f3c402a03100000000104f502800201cb01be050208003400092001b50602dc161e040202c401d11b34250c000000010615000b5e010700810004000b6e0157022b5c20070104020f5330141e5c01010110055302584730200804020b57301749032e0e0504000000002b000627014f040103000912010300810000010400810900081d01010800810000000008000606010404070004040707000a0101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block143 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 155 0x7c102ed1901e76f028001cb01e5018b490a0000000b261e04bc02b20f03e31203b1272300054401f302826604026a2702e20c01d201fb010c00000002b503bc034609019302ba02e3410d0a0025000b5001ba04910a3701a501bb1501de01cc0d0f00051401e502e80291049101b61504cd3148010a00000001040081000001031b000c0a01070e010801000c0e010106008104000f0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_153Block144 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩],75,0⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 276 0x561101d8340973584c018e030a00000050022701d605018d550b0190310a000000360501da0509302202a04b160a000000018a0302800c0802021b752d33136d3f0101100000002502f219331e0c261c01f9190a0000005702b1030e704d1901b4186200050f010c01e41e673423297e02010a0c000a0101080195018d01c401ca06020c0c02d0100180480f00057c0103f501ec50524902e701d813019201a00a0000002d79038f01bb01c03d02874e3101c501a26b372700052201010500810400054c01e601fc01d201f0090603886101a6019e01a00101010e16000b390111029e04af5c02cd01ac071312010a0000006a04c4255f0f0301da02b202b02301010c2300070b010108008104000d0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block145 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 218 0x4e3203e50801b7028e7b3b0b0c000512016105f708341601d802a5019f78030a00000021040904d63c54300c06040203b0019064741020120401010116000000586b018002a001d5029f01e34101b96106010c0000004204906a0601fb04b10801080000000404560008230103893402cd03a902b401be040308000000010813000a6101084f010c5501064a06f902b80704a36a01d846270a0000000604e10101d5283a4301b907ac750a0000001504a109e47e01aa01b701f9180c010a00000001033900081001010600810000010800810a00130101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block146 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩,⟨73,1,false⟩],75,0⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 261 0x19501602050301a801f40c0b0005200112081d01b7540c02d02206090a00000001b13e0f51256b0e1b01f5030a00000021100287040258364a79172b0006019301771f1a0193420303019223234801840a030e0000002847700201c0019928020820000f01940102a6019052029904018b7a1708000000090289019a7b019f7201cb0d481d00055301296202a01629090302cb65018f010e000b740125028102c27601ce048678019d0f0101a0020c000000722001a6771b512808029801d848240005450104d75746048a1a3731460190010a0000000e2502bf01f72201b602e87601a9020a000023000f1f012804e101b621059322024447031b010c10000e0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block147 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 142 0x4039e7a1b463801c602c4480301d5010c000000050c0402ad02ed01f002ef481e01df0a00000003ef1e5235028b024a6e03b601f2462402010e00000003d3058206055b01e41c3b01ed010a000000010500810000550007260196018603bd660c08020201c8580190563a02940c0110000000040401031d00130a01080100080a010107008104000b0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block148 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩],69,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block146 (.nil))
      12 278 0xe01b4016b01a70f010108000000771d7b04024d7530243c2f020c0000000e1f2201cd01900184430401c1252c00053801e63a0703a3351216020c0a0005280113019402930289101256260800000e000a01ca01b5131817205e01cf019b0a0006230101a40e01f90302b3352721031f5c130c000000280f391001c50701a11818010a200008019201827501ef112b0a1a0180201f010d000565013703a54d030302f9072a0601910d00101d015703a8600301a3356c02c103010a0e000f6c016c02a1038a3e019901cf01a001ae482001040c000000049e02c2019a01ab513f6e029001020a010c0000000d019a028d02a95170018c02db0289250a003d000914010700810300100c01010800810400130101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block149 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩],69,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block148 (.cons rankNineBridge3FiveOnlycomponent_153Block147 (.nil)))
      15 329 0x6a02930802055901d00b67110a00000002df084901456d244a42050a00000019574f01880e01bb01bf0503010a0000003c573b491c02a7161b08000000019e2902e61b067e01ed0a0301cb454c000501ef014e03cc167001850f4e01c0111c01030c10001101e9012301f90202950b03203d1d010e050c0000004c5101c3191a7810040202a2491701bf020e00000001a105a408151604bd0199025d3630070c000000196f01b303e85a0c03031902a801db6c1901f5241310000000029703af01dd6c2403f52401086100091d0101bf5b3b01b12409060302c801d470019c6e370e14000b4d0102d94201e601c40203d501892a157b48010c00000001cc0386029701b3033a0803030589018f486601a8120110000000059d02ab374b02a85a02c61601903312040c42000b0d01040402000c0101060f014f02000004044e04020900050101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block150 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block149 (.cons rankNineBridge3FiveOnlycomponent_153Block145 (.cons rankNineBridge3FiveOnlycomponent_153Block144 (.cons rankNineBridge3FiveOnlycomponent_153Block143 (.nil)))))
      17 192 0x235d7801b801da01d936019f01ba1f0a0000005901f9019c4006019702fd2808010a0000001d01a85f182e2f1a7b500b01010c00000003e91a02dd072402d40a030800000013039201d801d51c01d86720370253000556018501ac0804020c7e3801905a662c03020e11000f5a012d05a6653705d5303d0c0800000005f2241806045c01996f4e226e02940c010e00000005283f5c03ba0801d6058801b0290a0000000105008100003b00050801070100060801010800810400190101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block151 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 123 0x4040000010506000806010e018901060e010a100101050200095b010401000a630106060104040700040407000908e15101b903f7696917039b010a0000000704f6049306aa029d2001b0070800000003c13503c101e803019707af019610250a00000001030081000045000c0801010800810400150101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_153Block152 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 239 0x1910f01f81d01d301e55e02be070e000501c101144f3c6e425f30018008090a00000005a601bc02a201f74903d50600000005860286320b01f101d301be0295010a2e0005018f01862201b501ca0704029301b47b02a10a100007140102be029602c2018b16061102080d00090101072301b302ee710275040602039001b04801d404010e1300055b010103008104000757010801000e5d01049c38019403cc04d602d9382e0203011000052a01019704995502f45a201b07a302c4010a0000000202c301c301e402c402a204ae1001d70148010c0000000404000000003000080601010600810400110101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block153 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨73,1,false⟩],83,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 300 0x65b02cf600e3d79571d190a0000001e05029b2401926a07391f020a0000003d03c6018722322d0a0a04012b0005100102020c03010180600a01b70a00000002bb01b8180c06034c4e290190220e01ad070c011024000f01e5016e0304dc0202e82e1a01d810704c0d0f000501a901911b028001b602f901c3240a1a0d000512017e01a304a302db01e250705a0c010a0000000199280402020801b508180902aa3001b8090e00000002d832531d01b5018b2c640188090a3700060101086801a94f02b7014201f40c040202d42701a16c01d86b02100000005101fc6802be030333167d7e01d86c02c4010e000000010631000a380102ec04ac018b281e7a61028d028e02c448010c000000038b02c4019801de712203b101d9082500070b010103008104000f0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block154 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 329 0x6101fa06021b2b756875190a0000003b01f2211b08040201c230018807020c00000002d00301aa019d6f028a6623012f0005120102c42e070190480801987c02ec0d00054e0101b6530808020184019e0f5101be0e000c4e0105986c1209060302a001901d7314019e402f0e13000f32014d2205f12f029c01e201d94e0c010a0000004c4c03bf1201bd01ee039a6c660402010c23000a01010601af01d803a31a01a401d101ec791c400f01010c0000002b4f02d93c0a3c2b0404940a02be070c000000019502e86006030302c52843076501f5113f0e00000044296c02bc1803a401a401910800000066620284016804f547450858000d5a01029e2f01b4029e04a801c5550281290e0a0000001e02bb03d701800c0302c712019001d8018a7e05020e2a000b2301715f3d01fb01b56a01951106a86d0a0f00050901010800810400110101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block155 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨71,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 227 0x1201915201b0020195018b5101ae09181000053f012d01aa0e02e8310202b90d6c4a424a01020e000000613e3701a901b418060401da6c6c762c12242700055601396a03cf01b5480183092a6c4824010f000c018b0102d46b084801d801d832460c0d0a000000717a2e6d02c365210901010a1d000631019301a848051b100c060302c801fb484801840c0110000000039425019201aa01db70133508010a270009160103bb2202e101e501b7050101080d000d200107039e3f01a2019906030302ed7601c102a60c1300050101090c010801000a0c010106008104000d0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block156 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨31,2,false⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨71,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 215 0x4f301004024d2c6159374a0189054601021000000001b301807d01c70a024b01f301ea184801d602010e00000001d804bb02d4677a4d1401c00b020a000000029e01f67739030194028402ab5d3a06010c000000029703a901601904ac0288432e030a0000005704f30402021903e701c0370d642f68020e78000f6901078e3e02c75c019e4a0c02a30f040e00061e010a440102a104932203b01e6501e54305010a000000010800811600050a01040100061e0107140105040104040900010600810000010700810e001301010004045d040100000800
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block157 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨71,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block156 (.nil))
      11 213 0x1f301ec184b305d02940c2e0c000501be0101a001d901d2540187018d406f2e3f04100006019601875202ee0406040201d801904a506224010e00000042261e018d7e01c3210304fc0d2200053e01c97c1101812001a03001bc04010d000e7001267d7401e00c01f05401fa020c000525012a4e019f141602ad3b2601ae070a00000002a00297019c01f202963001c018180121000c3001038804ad067e5e03ab04019101a30f01010c00000001ce23039c01cc7104a801813710030a25000f13010106008104000f010100040455040100000800
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block158 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block152 (.cons rankNineBridge3FiveOnlycomponent_153Block154 (.cons rankNineBridge3FiveOnlycomponent_153Block153 (.nil))))
      14 145 0x1de02b202d06f722c02b2495001890a000000010800811700052701030100087601700585018a2808020273048c0901d802c46c010e0000001700074f0106008104040906000b4c015b0201f004690c1d7001862404010a0559020b01973201c81d0e02a76210010a0504000000005302580604512b20334b04010a054f02033700060a01010700810400150101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block159 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨31,2,false⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨67,1,false⟩],79,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 297 0x2fb0e5e02029e1a01e40a0c0d0d00055e018f6437019301bb5b01cc0d080000000c01ea790c2d1303c86c01cc0d0a000000069768028409263126020800000002dd01ab026501b564018501f5083c000e54010624014a02a3723e274701080005380102ad01a15204102401be7801c01602011000054301f16f060303081301ed01b63a01d8010c000000081a01ee4402b74b0f1506010a20000a0101052c0101ea5604130b0503b41001a102bb0a0c00000001fc7f0187120c0402a464280201921901ff070e00000001e7070f04b10826038c6c1a010a00000003f5511d180a601810060202a067292201fe60280601021453000701010c10010107008104000b010100550202b9373101a0051121170d050a0553020702040b600135018001010a050400002300
      (by decide) ⟨39, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_153Block160 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨31,2,false⟩,⟨43,1,true⟩,⟨53,1,false⟩,⟨67,1,false⟩],101,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 290 0x291020201851817019b5f60200905021000055d0175028e4d064a7b5f1801be01d602010c0000000d02f60198061602019d02f27920000501d70174606d01ad0196171101b1080000006d0e7302f10e06024503bb01cb2d090c0000001c2102a20804020201f001c03801a74001010e35000501011001c2013102b001d55d1202c80c01bd01b60286100009018a010504010404090007ad01b503c00c07177401d84b04be0a0000006001db02874f06041f04a302970a0a000000040400002d000c5f011302c401b601d962038b0702eb07a4020a000000098c04a00d01c00102be291908000000506a0104c30180049d01cc090331000511010e02b901800c07bf1e5a3d0c010a0e000701010508010801000608010107008104000f0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block161 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨67,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 252 0x55019c028708337c01e51c60042c0e0005019901018501d501d80387290f156c31180a00000002a2029e7d142301b402851c080000000d02a802d6034f01ad01fc620286010a32000d01d20103ab0301920b150401851c01eb01910f00051201fd0901d4234e02c8019e7d120c00057c010595234a2002fb6801c001080c000c50010801000a0185013d0a700902df0643187701d848010c00000003be486b6902c801a1028d2608000000048e090d0901c2241806035803eb6a6e484401d60502120000003c00092501ae0901fc019f01f1018904984c02e8010a110005010106120107010108100105040104040900010700810800110101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block162 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨67,1,false⟩],79,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block159 (.nil))
      12 219 0x5e1c018201019c0194080a000501d001084601a14c2f112f09080a00050f01561023123c0c01c03a260a0005250127731d152b1e0202a109000c01a501416901910a0281262b2e02010c00054f019a25380e0201a92f113751241c0c00000002c902a916036901d96b2b0a0c01851321000c5001034247022701fa426a71030a000000018401e46b0c12028e3201dc23020a00000002c0231624070102022502ab303030010e000000141802ab550c020282400180112d030c45000b17013b02c70195030396080a01080c000d1101010800810400110101000100
      (by decide) ⟨39, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block163 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨67,1,false⟩],69,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block162 (.cons rankNineBridge3FiveOnlycomponent_153Block161 (.cons rankNineBridge3FiveOnlycomponent_153Block160 (.nil))))
      16 256 0x5302ab01019101bd0203be01804a01c0181100052501676e018603916c02be029502fa080000003601f501834e1c03b3214a038c180c200005340103b93a04cb160202f105933c38090a0f00080101085f01d8019a0803910803f6019b0701c003051000054501018204af028603cd019629127e01a80d0a11000b350105a901b71802ab03d705cb01820c04010a0000002f02fa6101bc01f20c76068e02e81410010c2600070b01010702000c57016b025c2201b403ad018e4a42019402010a05670201ce01d85c01db028101c744050805042400080b016504010300061e0104045b0401000000004f02000004044e04020000020500811800090101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block164 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block163 (.cons rankNineBridge3FiveOnlycomponent_153Block158 (.cons rankNineBridge3FiveOnlycomponent_153Block157 (.cons rankNineBridge3FiveOnlycomponent_153Block155 (.nil)))))
      18 162 0x4a019a241801d1470801080000007511019c7f50093704c1080000001403d7046701b80325236a6c02010c00000001bf14170284030301fd4b5e0a482424010e40000925015901cc02ab2c7537471302d0070a000000030290366c7f076b0398081c000b2a017f5403de1e01885703a91c080000004e038501b0152401be05a26001a41d0a1f000d01010c19014b021d032b40181110010805020d000b0101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block165 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],63,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 322 0x18e041318370e01903108000000623c01984951121302080000000216022606018c040a018801fc2429000601f301df651b5f337b1f0c08090008028d01a0245b0a203001ce2e080a000d61012a6004061545464a2c050a0000001401eb624601910175018e1d010a0000002d24407301986d02ae16028e35012d00064601cd028a5a731902ec4405080000002301c030240604460f55180a01fe482e01021021000d41011f03f201af01a00302a601870b01c22f01b4120005520101da03ea482412090602a301904501bf64450201011016000b58010a60012401a201f001be024b236c02b01468050c000000644702d85504b903da3174093303010c00000002cf03c1375a019b0184019f55505a10030c00000004043e00080c010101000b0c0102080081040009010100450236180311114260401e030a0543020300001400
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block166 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 160 0x1c401ae1c0672335d61080000005801e55f06070901dc6701cf016a030c0000003901921517028f66035d01ea6c1a01ac12010e34000715010c5101cf640901f45001e95b010d000c6a0102c003d1495601203c2508000000010610000a5c0112540103c8457401cf06049f01ac0f0b0444370c11000a0101050401040409000803c002991603e1013c028e34030a13000b0f01010700810400110101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block167 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨31,2,false⟩,⟨43,1,true⟩,⟨53,1,false⟩,⟨59,1,false⟩],103,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 222 0x2f04e6032f0e31150408000000040409007d02b402024d01d148012901a20c1f000501cd0102e112360964029b472946030a00000068285a02cc01967b018401a503040a0000004c720401c3162401e12b00052b015801a10e0201d13639019c240c000f2c0102c32603e201b91301921c030800000032565002ef2c02bc02bd03d103010a1f000d6001744a02a9080201a001ca3a0509266604010e00000001ba0b040201a9175454513f42070c24000818019d039b240d02b73b05720192010a0e0009190101e403dc7503e7102542320f556c010c1000140101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_153Block168 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨31,2,false⟩,⟨43,1,true⟩,⟨53,1,false⟩,⟨59,1,false⟩],127,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 329 0x502d601f101e001b025028d0c04024904c701d001d6617a0e000000029702f503825301b704bc039a02080000000305d20602b4039501f901a802a10800000006a76301b802954c03ab0184029c044b000512011303eb3801c4441d05d76c02a0010a0f000d01a80102af03c061038b048401aa01d1019402010a12000801010501ce010701bc01850217573e0297060289018809080501830201d201dd0f2102b11c2340075930010c0504000001ea0448690c01d7018e4b494748340005120104bf16020902df502a0a2f0f5e010c00000001b001860204049b093103ba02f5200005460103b62977500804024401be26019a40019d153e0f01011217000d52011204f609018701ac40028c0b0005210104b8786d3b1c01af02f5029808010a00000001ca4d03d601a331591301081e000b17010107008104040900010800810c000f0101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block169 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],113,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 231 0x2b7315d02c202018503bd61306b23020c0000001701c701dc4902a601c3038301fc242300057601010802000637014107ed01813664283801a202c3020e000a01b901038703cf02f0028b0901e04801850199030a0013000808010501810107008104040906000d6d0177025401be2c294401e832018f08050200005b080301a75901874501a4201e00055d01028b0f352f020f1b01c6300101830d0c0000000d640301f90604177b233d724805020e00000004018c180c06030352125c0190477914041203020101143d000d1d0101f705eb0194024603dd04954503010a1000120101000100
      (by decide) ⟨56, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block170 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],93,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block166 (.cons rankNineBridge3FiveOnlycomponent_153Block167 (.nil)))
      12 294 0x1a80190027c14018b090193770e020f00050186011c01d3035118481808021601c46c01e8382002010212000000028a75544818060429733e6c650701d701011000000002dd01c821033102877801904848256c0c0000006804d70389662a3e01d40c020150001045011b7701b00841040202a24848018e030c0000003a3304cf30044702af7203d4080a010c00000001d72c02ad02c8038133180101950e0a360011018e016d0201bc4f01900806018701890a29680a056b02235435530621026d4a019037120c0504240006450104046704010000018078214d0c4610480811000510010185663b011902a506161a010a0000003601f31801b1102f7d1408000000542b7b0353780d0501060a2900091401623101e616028a3f4f03080b00100101000100
      (by decide) ⟨46, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block171 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],61,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block165 (.cons rankNineBridge3FiveOnlycomponent_153Block170 (.cons rankNineBridge3FiveOnlycomponent_153Block169 (.cons rankNineBridge3FiveOnlycomponent_153Block168 (.nil)))))
      16 244 0x2e901a2029402b701ac0307b515080010000c06010645010b47018f04010000040409002403de02f9240402da22028c01ce5224010c00000002a5028f0f038d02cd01ab029e610c012e000801a6010107008100000000080008260101870401000000007f0900050d017e0100060d01710200000404700402090006420104045d040100000196084701910b3e460208000000286d0201b22201016c03693324156d0e00000001b81948120c0302180f331347256c48230101123c000712010c1202cc01fd424c0125080b000d1d012101a302ce01e30e03db03b2190c100a1000180101003f0261071637300506050200000e00
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block172 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩],55,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block171 (.cons rankNineBridge3FiveOnlycomponent_153Block164 (.nil)))
      15 58 0x4040404040006060101060200092b010c0a010508010501000e0801010800810400050101071401060601040408000404080700060101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block173 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨31,2,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨83,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 302 0x3a82a1a0601df029101994a335404010c000000690c3c18080723029e01d84814102f01ae432002010101140000004f03ba2401e501cc01b301882468553e000525019604b35b02ef0d01a00402f3390d00056601048001a90901c702fe1b205d11090a00000002d968019a018601d802ea02950a0821000501010b6b01ab02a97f2803c902a22c0130190d000524018f02a624059501b31801c316080000000802c502907f07e601cf4f029a06010a00000001042500055901040100062101055501a80c0602c62601b048246771223812010e11000c6201062401070100052a01050401040409000bba4a094c05eb7107a202ec016d0a0014000830010a2a0106028f2603853001d301dc2b1d01c401a00202010e001600050801080100060801010600810400110101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block174 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block173 (.nil))
      12 310 0x4cb0a019f211801c601d0190c00050f01f0732158028c02a71e130800000001c102e2490901cf01900f2118702030181f0005580105b101ab01aa76028901846c01970a0f031100051401049f06018f5a310602f502825e43480f000501ac010ba70201cd4a058b6e5f09080c00091f0167038f01990193060187019b2f01ef01d83c0804010e000018000f01c0016102018701fc053c01f036013c0c010a05020000791c04ac290e053318181e00052f0111024601bd3902e81d04080000002301a101ed019001296106080000000503bf01be02851d142e02a109010a2c000d62016002ff0101eb01d1018f24696f0a1a010c00000001935d01e2240e02fc0405e60c010a2300060a01030100130a010800810000050005080106008100000000010700810404090e000e01010059020100000600
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block175 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 166 0x6b501b6019103c701bb05302301b41946031400051601ee01f3029001f81e01964201d0040103100005150103c44a1f018002d7606002a605e21008010c00000001a604c30c6002b96302e401ab01d10525000e450102c901f6561f01c903f77f1403020a0f0008310103008103000c1e0105c9028b019e4402ef039201c10e2402c50a12000f24010107008101060081080005010105040104040903000e0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_153Block176 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 255 0x32083311372e473001900a00051101710102da02890b2d1b0288180c00053d011101f2018c443c06040a02981e2a01903f0a0e000000019c5501f706030308019d7b4104034801910e000000250e3501b75f02953d018e020139000543018801a0050e0223029b024f69080d000f018301025703aa0c0402019a3e6c601001d301010e00000002e83d0801aa030b03ed652b040a00000001a501ee02c81d01a15f5d050800000067704d124a020202a0550467610c440011580146019402ef062805d001f81308000000380401a601c803b604f935162f3736010c21000f260103ea6c0117301808020201885201d66c02b10f020102121700120101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block177 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 179 0x2a5440201cd1803f801c60101cb0d0a00000002e701cb09010201cf1f02d24825361b1a490e00000003c6019f26039e4101b60803083800054301095d01d803090e029b2902b601080b000740017f03d82f331501df02d10a78018a24010c0000004a4e01926503d0018b3709973a0f0a23000532010000068a0b02e501b06a01ed562f01010a11000b01010720010600810300091a010504010404090001050600080a010107008104000f0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block178 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨31,2,false⟩,⟨43,1,true⟩,⟨47,1,false⟩,⟨79,1,false⟩],103,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 253 0x701e60103a4028103d301d204018606060d000c01c901050401040409000183501b10019f028d603c080215039d01904801d4020201120000002a01a356181203b0420403b207018902a13100057701ba01a60190300c060367029537018a064801cc060302021200000004980191301967048b7501ad132800055a0102d27602b84401d503c3048b090a070a10000f79014001de01ba0901c801d0180a049e03aa06010c00000003a5065715029f0c035a03c503aa05020c00000002c97a4001cb020209068a4d010a38000901010519018d01aa028801f01b01c102e6029f08000000040414000508010701000608010104008104000f0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block179 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block177 (.cons rankNineBridge3FiveOnlycomponent_153Block178 (.nil)))
      12 397 0x570202db2e02f404a8652a01a80d000502f9016f4a4602c402b3080202029e2601805803ac050e000000241702d001d84818060402c64d2832316c02b80a0102120000000108008100003700052d01934605f47003dd05ce01cc3e1e110a000000516d03af01ce5321019a038a029b02a122000a01e70101060081040008019d016d0245296c01b901bb1004020201d80190240188750e056b0201d60a018e4d4a12776d422a0a0527000501af016701000501eb01660402000001f201b7018e02023a02b2121c080c01910c000000710383251d2d3104bd140425000557012004921906042602c41f29793b23010f0005280101fa02b33301d501932503203a01920c1000056c01280402024931505234301601a208010e10000d6d01485b361072018c02029202b00c0005100102f0040233029538301977010a0000000302da018f02ad02c56f1f5d51130a00000004042400082b01039b7e5b02836f3e0413792424010c00000002c601d8101002a2019103d501b742020a2300140101005d02000004045c040200000c00
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block180 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨31,2,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩],87,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 255 0x18d018b121d018101850180010800000001b301a6047101a6570a06021d000501b70134103c1401c508020201904801914303020e120009570155018a018402a13b57390b4107010e00053e01624b1808024b018f125a6d230a019e0d0e000000260a01983802811b03401601db7e01a224010e0000007601b63278018c4201c82566050190010c3b00090101051b01980291075b14020202e86e1f4b010c0f0008080105440112520105ed0f3a018a4e029901cc1e4e010a0f00080101050401040409000605eb7f03f173114b2001010a00120008060101080200060801010600810400130101005f027738530184064426200e030a0559020300001500
      (by decide) ⟨43, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block181 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨47,1,false⟩,⟨73,1,false⟩],103,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 286 0x61401038927382d5e1d01d801b60a310a0e000a0101050401040409007502de0a019f1801ca0137592e021200061501800180029506045901c95b0501ba06010c00000001a4181f03ca1c0e1801080000005901db5e2202d62a027f2c000c3d01029702b51201e40f681e01ba46030a0000001401b31d01b301f103d50188161501210005019d01aa018601e83f03de190805080c000d72013201ae402e0201ba675f0101c00a0000000292019801a848033402d971029a3f06040c00000004aa0c01a502db0e7401f00f0833000b32014e7805a93602d701da035d02c4010a0000000387028764360c040201b6019001ac063a0e02a10e27000d26014f204601e601c53836078410150a00000001060081010800811900130101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block182 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩],103,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block181 (.nil))
      13 311 0x7e02f0390211402703c60a000721018b693d756e02e6028e130800000002b4683401e94001d10601d0021b00055f0101ef01ea1002ef7902ff02910f45040f000e730178019201b401f701820e6a5d02fb01d847021200054101b801f10701891901b306040203d070019c0184010e00000063059601aa01cf0191063001b8250006420150101c03d304019f4502eb01d84801d8100005420101cb5d7c3701bd01c405ca06040d000f6f010502e3063d05d002ea362e080c00055401530e019002f1486c01d102ef01ed3201010c0000000c0484019301b50f02bb01e86837028e0a0000001a4e7001d001c354080202a201bc04604601d604011000000001a604b21501d9287f6002a060010a5100160101006d02704801ec01924e426f2208056b023a42029b01b65201a20104080504000000002300
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block183 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block175 (.cons rankNineBridge3FiveOnlycomponent_153Block174 (.cons rankNineBridge3FiveOnlycomponent_153Block179 (.cons rankNineBridge3FiveOnlycomponent_153Block176 (.nil)))))
      15 262 0x3a0901ae655f2c081c0c0a0005100102974b018005027e2701080b00055d014b0190770802026f690183272a0301010e00000001b101800e144301cb0901880800000001e92d51460a4803d70e06070a31000b470103b401ec1c01b93319605509020a0000007e3e0a02890f2f0804c003010a1e00091e013601d6032501ae1b120601db24486c01a92e01011015000c01010c7101d741039202a802b2274348244601860d0c00000002f4593f682c01b203b06301b5742423000513012b03fa3701a702c070273e086803010c10000a2f01ff048703ee02a703018f344824130a0000003603fc01a00c01d95f0c3d570e6c02fb0c23000b0f01010800810400190101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_153Block184 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨31,2,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨71,1,false⟩],105,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 232 0x2b02ed2602c1571c01fe02040c0005120103a6356c0201de095f01bc0188010a0f00084d01db2102bf01ee37028c3f2803b5020a000000018301b203ab5a0c03019c0297214b6c60660c06011000000003c902cf4f3a02a204018c01dc18010a3b0011019b0101ca0186706e0c04fa0d021101b90a00000029019601c10103c501ec02fd130820000b1c0104930c2a0602fb028d05072e028802010c000000010800811800071b01c96303b37b05c10b13480c190a0d000d330102de243a01d802c501a103e701d86b6e0a00000004b77e0a028d7a140e0206bf21019001910c2600160101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block185 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨71,1,false⟩],89,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 238 0x254842018d4642080800050d010a194a02018e106001080000004951042b0a292a018e0817000501c3012a0e193441131b02a3080000001c01c2560195174c02130800001a000d018b0102e51311180204042401b94548400801840604010212000000040391474803687402de03040a0000002001810202113002b32f0d310a36000b48017601a30c6c7a24570701840d0c00084b016001f9120b01044f6801951e1101b512010e0000000602a54824120c02010301d44c251a090190491029000d33017d01f4018a01a97548242103010a0e0009180101070081000000070005040104040903000c0101000100
      (by decide) ⟨44, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block186 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨71,1,false⟩],107,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 353 0x94e01b104a001be2d4a1a08000000522f0103990458020197029901b41d0006130102e86655320296173d48019024240e000501ae0114584b01fd11080204902c050a0000003e6132113d01d80c5704b11b000f73010106008104000862017102271a01d3018c1901c501aa3108056d0207530184141c01e9685708010a0504000002991851575b01ab212c00060e018d1c1b57781f02cd0800056c0101e375314b01905f0d0c08000000482e4a029f2103b06c4e0619000f6101037801cb2002480674407e02010c0000000101904601810401b02001d0301e000534014806060187014d01904801d5040a000000059b44018b01c901e937181c00053f0102d902ff11029c01ce01ab2b02400e00135b01431103e43801e00a5a018610310a00000022495d13652b039d010800000004042000082a017c029701f501db691c6301a1240d00051301028503019b2601b9019d05813612010a1000160101000100
      (by decide) ⟨53, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block187 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨71,1,false⟩],89,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block186 (.nil))
      13 375 0x404245104a564028507fc6c02a0071508011200080192010502d70187021b03d6028904aa6f0188574008010a050183027601ca3903c20a03f501de018904010a050400006a0903fe4b0f0206e0481f060a00000003912602c47602aa730204fb01e54620070c00000004e96541636a01fe2f2d01f33017020c000000250184018f0c7101b202e5602401c10a00000001da7d03d806024801aa0199556001c0610c0186000d01d4011e03fd038402c51c028d02df020800000001071300057c0106008103000c01b2017f040100004801b802b66b160c05886c24490a00000005ff0a040304024301a402d93201d61602010e00000003ef1901eb040c060303029002b001d802a0470240000550010401000a2801028b3502c1019101d5026201be01903018010c1300093601010702000a30017d02010000703a01a001b30392040c04027803a43602d6250e00000001031e000608010108008104000f0101000404770401000000006b02000004046a040200001500
      (by decide) ⟨44, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block188 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 160 0x3d23f01ee5d02133f182602a30d00054901bc47182a1e3a1f0b02cb0a00053901161e0202fd2d183012090601db6c02b209060201011200000001824766075c224d02ee48190a000000451804427a0d029401d6603400054a0101c701a63f600286100962080c000e3d019c01f312030364665670028c045d03010e11000f1c010507a0234702b66701722f020a000e000e12010108008104000d0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block189 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block183 (.cons rankNineBridge3FiveOnlycomponent_153Block180 (.cons rankNineBridge3FiveOnlycomponent_153Block182 (.nil))))
      15 252 0x193019906c430029703de049b390d2710000735010600810300052d0181027201a40e01e601b402e91f1118010a057f02030000049625029d01ee03e20197620104010a27000f2a017902010000038f0701cc020203cb039839019c4305010c17000a01810107008103000c018b01730100050d0172010006019401670100050187016604020000131802b5540c0e50030e000646010602dd0195450e1a200a0e0b00054b01135b01d3301e5d01b33d15040a000000019b0a336002021e01e220211c000c2b0161141c11565921400809000917010103a8127201ea3e182601e6010a0e000f0101060f015702000004045604020900050101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block190 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 252 0x5f2d070192140542032d0a00051e01021262602e4001ba2908000000310301d3021901b7153401971900055401048b018a01a410174d3a68546e0a0000002e01bd0a019f01f116160308000000200007018a018b01f5123a4e53487f01980a0c00101d0102f81b4b01e30108aa242c01010a0e000f0199016f0201d801dd020d01a31d040c000510011e04890b270d03d91c4824010a0000002f1301cb11028f21010202aa01cf018f200005120103c527026148191602920e4404010c00000004040000001700133601059c01f36801835d01801e028801dc031000051201c701019f0603ea09475f02ad070a000000010400811500150101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block191 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩],105,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 190 0x151a2902944a02a23117483b312004010e000000028c01bb460604024801d84804444847020e26000715010f02b25318018503f1356d360c000b7d01028802e25060090283029c0190532b1b1c0c00000001d101cb543a02377b4101f301eb0a0000004701ed603018120406028e6e60441c019c2203103b0011550101f10701cf4402995b01852721040a00000001080081000000002e069b092803a5702602eb0126000f1c011d2e01a101d233038102fc2511010a0f00140101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_153Block192 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩],97,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block191 (.nil))
      11 287 0x4a052c180a47018027300a000501c10124018d08024d4d56110800000041720f01815a131e06080000002c56180c0604620415175d0318160201102b000b5b011201c80f740602025901953030310c0000005e029401d8111e3e41121c00055b0123018026019001900144030a3e0d00053b012201ad018406030301b52344442d240c000000018a651b5401e601bd061d000d64014c723950160262018e562e0c0c00054901711502bb1b5c7a16010800000002c974150180170c6636180119000c68014e0802910c040192482c2e7805020c00000002811103030190482105185248010c21001001010b2c0101b101ac640951028901e007080d0007140103b355018e644a262f1f6b1c0a0d000a01010504010404090300080101000100
      (by decide) ⟨48, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block193 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨43,2,false⟩,⟨47,1,false⟩,⟨67,1,false⟩],117,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 328 0x2fe02b102e73002b44a0600000002a901c601964502826b03a208041c000501bd014c4e02855401a81004024b02b7019001c0121d011400065b01c302c6064f03a901b1224d24250a0000000180018904e14d0288680e0210091f000e01e7010404090004e6038c070c6802cb038303b70800000001d803e42e250202058404512a15480d01a724280005019e010106008104000f01aa018302019702f701c402013101d61908057f020300004a02b76d4b2c01e103832508000000038109340a3d0191019b01d70101320008670102990402250196018001e11b51017d019036010e00000001b25603ca01ba029f02e848010800000007b012028b290a4002b201b05e0f0a00000004e2302408020202811f01b80860233e5f60011000000003bd0280020d0d03f30202cb04030a60000f16010107008104040907000e0101007d020100000600
      (by decide) ⟨58, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block194 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨31,2,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩],117,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 314 0x404008001a24902ba038b68019c0e01e155058802c2030c000000058e039c02a904a11a31040c01c712062b00052e010aad03a7039a02290387651201a5019401904602010e00000002a4019d02847e2d02ce04c95c461604010c2b000f010105330197040100006c01c801a2029a1c02aa019a3e3c02f202010c00000001081d000561010601000961018f01000601b7018e0402000003e505800802027001bf03e92e6701993b0c0000002c0c038701dc08f5211a010800000001ce05ef080202019201ec0402fe0b3101e45f020e3e000c660103008103000635010756018d025e02fa0289301e01d501010805018b020188490302a5221001b002d739010a05018902052600052b0107008100040006040104090004ea04632d018d385b018d49030a11000e010100018502000004040184040200000e00
      (by decide) ⟨58, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block195 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩],97,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block192 (.nil))
      12 359 0x1c029801840902019e7e04031401c1490c0000001901cc312c02c60f5d028c01a94324230005120103ce6f0202a1234b21640f630c000601b901029401bb01870f155602b501f7060e0005580108058c02a8711102c33509080000000010000c7a010700810300086b0171022c01a62b0a0f312a02be47020a056d0225019c730402d710160308050400002a2201a83c0a1702872f312c000535012a12018a4001840a0202029e0e0a790c0000005801a301810f4a5b350181470f0a00000001ad01b8030802a21d214503013100054b01087401dd2b3d02795b0c10305e020b00054f0104ad16029d01b522145d690800000003ae01af1e18019202f2600306040a0000007a028462601201a6497f1a01a70a2f000d4d016d5c210201e840026f02c3018f01010c0000001303dd13043402b6393667030a2000072001018209696c480e040309040201d825476c6c48120c0401021619001401010004046b0401000000000a00
      (by decide) ⟨48, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block196 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩],69,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block190 (.cons rankNineBridge3FiveOnlycomponent_153Block195 (.cons rankNineBridge3FiveOnlycomponent_153Block194 (.cons rankNineBridge3FiveOnlycomponent_153Block193 (.nil)))))
      15 276 0x67b7c282a4201840a02038001c00e00065c01c103e40184040201c4018a028e743001b40b01010e000017000721010701c901ac02a34f120c0402018002f85b01c54602010e000000010818000a2001083501b55501a8792402058801b4240f0006680102008103001601c401040475040100000000610200000404600402000014332a30480b01e71f01110a0000001f7532630b3b173108000000530194070c07114c01d53900054901ef0c32312d3e0702181918010c00000001a32c250727145b01840c1b00050e01213c660262205b1510010a0010450101e5182e7402b6254d0108000000018f0a4b460330291301eb018f01a1020c1f0009170103de0a453845223903af01d00a0a0e00160101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block197 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],63,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 51 0x404008004040404010600810c001939010633011c010113170101080081040012010100010006060104040800040408000800
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block198 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],83,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 321 0x5f0191018b676c02be02f10208000000018f2a46686a019248393302c51d000801cd01305501d42c03bc01a201bb01880800000003a502c448120c040201c309786c01d61b01ad12011027000d01f60102b501a036059e01f00b018901b8018f0d06010c14000916010107008100050005040104040903000b68015b0226206c0262111f260b5708010c0559024030672c0d0453303f4c05010c050400000194433007361d2e07012d00051f013b222f37592f31487403010b00054e014c1057301b01950a5a0c0a00050f012867240e0a113801a7300a000d57012a3401f4312002019227674a24180c010e00000001b302de630601cd0e426a1701b736230005140101842c01ec076001cf661a0381540c010c000000352b018901a3019801de6002f30d012300101d013305e40b682002b75d02bb08020a0e00140101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block199 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨43,2,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],119,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 218 0x1001d30125018b01d82a1e2418080202262101d9480190440201010114000000028f029301992e01e403020108290008100107008103000c018a010187020a0502bc01b801ba16020108050183024c02028b01db1e33035c01010a050400006b067a0e01da4b12330a2519010c00000069029c271b0199141048018f020a00000003f9760d4a0e20183c0c50000b4e016c01cb1808021567021420283060242302100000000c46019c0338530201d81401c522000d2201050401040409003f031202856901d8732f36010a11001601010004047f040100000800
      (by decide) ⟨59, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_153Block200 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨31,2,false⟩,⟨43,1,true⟩,⟨47,1,false⟩,⟨59,1,false⟩],135,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 159 0x2c01f602ed01c83a2b6b0d080000000c038801a802961e34481900097d016a01c801810e1a5402029c4c01912f0c0c010e13000b7c010701f301f51002b40639028b01d87c124a6c010e14000901010c1001018f04010400090101050401040409000299080e01b60f01da0600000003a101b0092e2501921801081d0007150126019702b36c244b14048b18070a0e00070b01010800810400110101000100
      (by decide) ⟨67, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block201 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],119,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block199 (.nil))
      14 120 0x1847443935577101a216030a00000001980b05019b5801e0362b081b00086d01c1019715083a01c779030800000004ac6103990286018248330852040a1d0012010105040104040900010806001434017d02010000141626019f018a040201d87a0f2b1e06010e1700070b01010700810400110101000100
      (by decide) ⟨59, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block202 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨47,1,false⟩,⟨59,1,false⟩],153,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 259 0x6e27018203b8122e1a080387038948010c11000901e80104040903000c01e801af0401000002f6310411310301ad7d13300190130005120138240702de24194728786001a00d000513010396781f02bb0c4d5d033001840c010c10000b25015e038f2604024c5d47484830018f01010e11000612010301000b7801066601a3020200057301a204020000202302f27d07291802a94801c6121300061401cf01d34b30494301c00401b127180e0005300101bd0901b4120c034d018e01904e226848010e13000923017601fb1b0d01c801d27701f70e3901010c1100050901010800810005000d2001040401a3040100004f501e177c01860191070813000c0101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block203 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨31,2,false⟩,⟨43,1,true⟩,⟨47,1,false⟩,⟨59,1,false⟩],179,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 319 0x1d50200067b01d4040200003103f11801d25d01d903ad2267490a00000001e9191002d90401c004805b04713001c10c00000002d003a8253501a208038003dc01a4010a3d000b01e0011301d81601a601cf01d802e001e04801902f1702140005019a01010402000557010700810004000801dc01c3020200055201c20402000001ee01a006ad01b16b026d01d76c13000501b801164f02e3019702ad04aa48010c00087d0124018b039802a202d804ab0d51080e0007019701060191010a660101c30401000001d608013f01920c0706b506130a0000001a01af01872501bc0201ae01a43010019f09082a000515016b20275038040202018201be4001b010010e000000039d7d6001f301b9044f018a0822001201010504010404090001d101bf01881801d903f6482128010a1400070b010108008104000f0101000100
      (by decide) ⟨89, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block204 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],153,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block202 (.nil))
      12 301 0x3c702c82a6706b332234340090a00000004bf01981001d00403b503bf019331010a22000a01db01c1010006018a01c0040200006202875c03fb02ab215d070800000072019c02c13802b72d01f10193180123001447010d01de01b1040100006f1e577703ca02c802c7028b36010a0000001b04891c2501af4c039b01a50902980a00002900050c010601a9010900010800810600055101b302020005019801b204020000347c03834b02960701f40823020a00000002db3101921401870194044a01d83c0c010c00000072028d3b3c02022001a002804001c92f08010e3e000b4301018e039001c73c060402236e018f01d841076801942301011200000002af0102b20405063d03e26c0b4c5201891101011000000001070081380013010100040401a50401000000000b00
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block205 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block201 (.cons rankNineBridge3FiveOnlycomponent_153Block200 (.cons rankNineBridge3FiveOnlycomponent_153Block204 (.cons rankNineBridge3FiveOnlycomponent_153Block203 (.nil)))))
      16 359 0x4040080000001d90800064b01d804020005430100802143415a028702ac2a03a17b038c22030c0000001f095f05aa0194487701a901d37d182500060295010401000a0295010701c301c70100061b01c601000b02a101b3040103000501a80199010006028601980402000001ec01a302fc402c4818080203c101c96c6c01ac2b021000000079018403b402a601800204c802a0246a0230000501ab010b2d01a7040100007c0601d71101d403bb02ba02be05020a15000701880108018a010901a5019b040100006b029f01b41808020201d82610365c6b7c01011000000001e001eb01bd01b10444405001d8010a2c00085e018b6002b01808022501b555176c6d6b010e000000058e01e201cf01ab0401d502e96d082300085201b54401b502025b1901cd0101a203e6010c00000001080081180005160107008103000a0101081f010193020300050c019204020300080e0101870401040007010100040477040100000800
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block206 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],61,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block205 (.cons rankNineBridge3FiveOnlycomponent_153Block198 (.nil)))
      15 233 0x40453040100003475051447530b03080000001718480e0f1f2430301e00050e01270f351721102b056009000501c1013e0e24204c080c010809000b49014d2e0b029139540702080000000d01d608092c01ce15190800000002018e0e630c5c0d036c045c01d212010e000000019c626004021f41176501980c010c3e000d21017901ae7f1109060354232b01a201a37b0b1b011014000d4b0101d301ab0124046c3f019906670a000000420397303c2409060301a201ad513c0a01a30e2400091a0102ae02c302a1018f5601dc01cf7e09010a11001c01010049020000040448040200000c00
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block207 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],103,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 272 0x2c12801a32f01b369060c0005019c0103ba01071d02a76a194e3f0a0c000b02870105040104040900028401850e533d6f018a0324100005380103e3473601c24b6e01e92508000000484901804d018b2418060401d4061202028c4801100000002f01db01e30832301801f0300134000557019401870a0601ad1501f374090808010c10000f019a01040402e402b701bc02ed01823e600108000000010715000548010a3801b9018a02bf41019901c201822a41020a000000029c1e01d301c32701951e19080000005402bd5a321b5c029011082e00093901010500810400082c0102a232018b0b01996c67040202c4049c010c00000001d4028352516d3303a101c8754f0a2400180101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_153Block208 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],83,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 218 0x1856441240c019a1b01fc080000006f6901ca13533f0c2101c8251b00082d0128029759090a13593d090224010c000010000801a701c02101a2061f7e1702dd0183070a0e000915011507c66902c701f64877370b0009570105040104040903000d01820104045b040100004f19043f023002137c020a000000172309020904180d01901f00053e014701830d49101e0b02080000001d4e302e026722080816000b3b012e321e08018e065101ca08000000028f40072704160c1824010a1a00071601028c05331649101f0184356903010c0f00120101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block209 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨43,2,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],155,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 304 0x53018101d701d002ca01930601f7018c10000601e10108008100005a6c5602b551150403cf173801d86d0c000017000701c6010b02a701c30401000000000c5101915421034a6302cb48474a0c16000a6d010569016e01af7a01940190444847390e02010c100006120105008100000500177b01054801dd1b01d4041f01b20301dd04f1050d0f000514010303980501952401f7464d01d84503010c11000b019a01090038029c019e02b87f0601891f01b3070a1200051d0102b202e50201a203a9351f02ac01be010a0000000107008118000c580101b5020300055801b404020000030d2d01ca060402553b4876081246020110000000272e01853e48241806030301904823254824180b010114310007130131018b5801a0028b31244d080c0010010100040401a7040100000900
      (by decide) ⟨77, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block210 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨31,2,false⟩,⟨43,1,true⟩,⟨47,1,false⟩,⟨53,1,false⟩],183,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 241 0x4040200070c01e90401030009018401d7040100007c0191018201840c4b01f81f4e1a51260c00000001b24f4a2402de461a010800000001bb01b90478084801a63801da010a00000002f4018a060e01e96c05246c490a47000b2d0102a53c4801a501821928761a490a0000000108008115000a4d0104040903000b0101054801c5040100002101c56c48120c0401da2b2d141f02a4020e000000401d0f2504851303b0019001c95601010c2b000943010404040409050007350101c7020000040401c60402000001b2522860019607019c780819000515014b0c06040205062a5b4801b22501010e10000e0101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block211 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],155,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block209 (.nil))
      12 165 0x3b302001a535360c044d018c01830e487e1201101400080101050401040409000108008108000b7701b1040100006e08623101a14c58060201100006130102982a340201ab032220018a070a0e000a0101062001a5020200053c01a4040200002401a90a4601902c16143a01910a130005170101f84702350c0402019c201c01c61101010e12000f2201040401a50401000002dd01b62d132f7e08590813000e0101000100
      (by decide) ⟨77, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block212 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨43,2,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],213,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 269 0x1e54a0199018b029702f603ec0195672301010c1400060284010300810300054301af0100060d01ae01000501aa01a70100065301a6040200004801bc412c06019c03f7030800000003b61004018b3c1003e9400180023e010c25000a1d019e02c9195a01ed01e001c829080000000011000c4a018b0100064a018a0402000542010080480a039904018c03b9028c01d437220212000646010600810300056e01b22d02840c01b001bb1f03d6029e030a10000b5001028d0203000529018c0402000002fc36018b46018c123c4b01d502c424010c000000010800811e00081f010404028504010000672601830f630c2d243001b807020c17000c01010001f1020000040401f0040200000e00
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block213 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,3,false⟩,⟨23,2,false⟩,⟨31,2,false⟩,⟨43,1,true⟩,⟨47,1,false⟩,⟨53,1,false⟩],271,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 250 0x40403d42f515d02084504fa532401fa030c0000001f05fd440701a9706302cf76019c019c02a10c00002a00063d0104008103000901d901e10401000001ca01d74b02ac01d503807a2812010a1500062001b104815d184d03906703f43e0604010c100005090101030081040006450102d702030005019701d604020000020201c5060188019528721a342f020c00000003a6196c2c0b01e702a26030010a00000026019e01930c0806935a430e030a37000d3c01676b039402b104a101f6018809080000000e02e201bb01c00e220804020219018302e401c04001af410806010101162f000b180109010014010100040402b1040100000900
      (by decide) ⟨135, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block214 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨31,2,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],213,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block213 (.nil))
      12 280 0x40404040400072101ed0100062101ec0402000005000604010080040409050009670102bd02030005019001bc04020000040400804602a002a10401c804028402bc0401d447020c00000002870288019901920f155d0194182d000512015002eb03ee6d0101d901d848240d00056f0102e237225c02026702f9029919490103020e12000d2c010900019703be0180480c09018a03832a6001c0010c15000509010104008104000f7901b30100050e010300810300056b01ab0401000001816a72223d414f01ec0410000510010601ad02ad61404f070702010a0000000397441801ea0a7401891f60190a1e0009210103d31b0199651603a9033402840701010c000000010800811800130101000404028f040100000900
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block215 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],155,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block214 (.cons rankNineBridge3FiveOnlycomponent_153Block212 (.nil)))
      13 202 0x103008104000531019f040100001301d13901fc2e3f03bf142001b818010c0017000806010108008104000638010285020006540184040203000b018e01ff0100062c01fe04020000029f0e01be4701b92004334d1f01010c15000a0101066201eb0100066201ea04020300084d0102810200054f010280040200006c6202c302c601e402ad2707080000001d2c02b501e602bd01e71601080000002600112d01eb0401030008210109010005100101e7020300051401e6040203000d010100040401d5040100000900
      (by decide) ⟨77, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_153Block216 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],83,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block208 (.cons rankNineBridge3FiveOnlycomponent_153Block207 (.nil)))
      14 256 0x1070081040006680175025c0283042f313048080188490a05710201ea01bf0401b80104173d01811802010c050400003a6501ab019f431e3a0184013300052d01029c600270256401af070a000501a601ca1001f42e02c90706010800000002cd210602294c091201f0010a1b000b500101cf03b035022a154a02160b00061001f07b15192f184e028218010a00000001ac019b01e309060301d87f028d061e1f0005130101b342021301ad420b2601ad5e02010c10000801010f3d0104046d040100006901ac6e350c1c392629090a000000421012265801c14f110800000001c70101a7173623440d082e000e010100630200000404620402000000000e00
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block217 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],55,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block206 (.cons rankNineBridge3FiveOnlycomponent_153Block197 (.cons rankNineBridge3FiveOnlycomponent_153Block196 (.cons rankNineBridge3FiveOnlycomponent_153Block189 (.cons rankNineBridge3FiveOnlycomponent_153Block188 (.cons rankNineBridge3FiveOnlycomponent_153Block187 (.cons rankNineBridge3FiveOnlycomponent_153Block185 (.cons rankNineBridge3FiveOnlycomponent_153Block184 (.nil)))))))))
      24 147 0x1104813801ca0b0206000000029404026b203718181e4230010c00000001a60f13019201a95201b501082a00092f0108028a2601905203c001c203030d0009170105da093201982e01a602ef01b40c010a10000d1f01039b02dc1b140199029701b83e27031b760c12000c010105040104040903000710016302000004046204020900080d0104045904010500110101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block218 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩],45,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block172 (.cons rankNineBridge3FiveOnlycomponent_153Block151 (.cons rankNineBridge3FiveOnlycomponent_153Block150 (.cons rankNineBridge3FiveOnlycomponent_153Block217 (.cons rankNineBridge3FiveOnlycomponent_153Block216 (.cons rankNineBridge3FiveOnlycomponent_153Block215 (.cons rankNineBridge3FiveOnlycomponent_153Block211 (.cons rankNineBridge3FiveOnlycomponent_153Block210 (.nil)))))))))
      20 171 0x52101f30401000005ea05fa1f4721694e3636010a120008018c01ef0100064d01ee04020000010800810900092c01db04010300055b0180010800810500071801dd040100040005018001090100090101050f01c904010300051101b70100061101b604020300072e019b0200000404019a04020a00080b015304010300080801082d010e17010104008104000d26010105008104000815010606010404080004040807000e0101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block219 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩],33,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_153Block126 (.cons rankNineBridge3FiveOnlycomponent_153Block125 (.cons rankNineBridge3FiveOnlycomponent_153Block38 (.cons rankNineBridge3FiveOnlycomponent_153Block37 (.cons rankNineBridge3FiveOnlycomponent_153Block19 (.cons rankNineBridge3FiveOnlycomponent_153Block18 (.cons rankNineBridge3FiveOnlycomponent_153Block15 (.nil))))))))
      23 39 0xc0601010800810400081d01010700810107008108000501010504010404090300220101000100
      (by decide) ⟨16, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_153Block220 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,false⟩,⟨13,1,false⟩],25,6⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩],29,5⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩],39,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩],43,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,false⟩,⟨13,1,false⟩],21,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons hcut01 (.cons hcut02 (.cons rankNineBridge3FiveOnlycomponent_153Block219 (.cons hcut03 (.cons hcut04 (.cons rankNineBridge3FiveOnlycomponent_153Block218 (.cons rankNineBridge3FiveOnlycomponent_153Block142 (.nil))))))))
      28 92 0x15809be8b31dac83019fe10c000914010f928298d419c2810196ce0b000916010bf5d693b517d5cc0191c61fc3040500890504051400091901010302000a06010104008104000c1901060601040408000404080700240101000100
      (by decide) ⟨10, rfl⟩ (by decide +kernel)
end

theorem rankNineBridge3FiveOnlycomponent_153_closed (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,false⟩,⟨13,1,false⟩],25,6⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩],29,5⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩],39,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩],43,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,false⟩,⟨13,1,false⟩],21,6⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankNineBridge3FiveOnlycomponent_153Block220 hcut01 hcut02 hcut03 hcut04)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  change (rawFangClosedBelow [(3, 1, true), (5, 1, false), (13, 1, false)] 25 6 (10 ^ 21) ∧
    rawFangClosedBelow [(3, 1, true), (5, 2, false), (13, 1, false), (23, 1, false)] 29 5 (10 ^ 21) ∧
    rawFangClosedBelow [(3, 1, true), (5, 1, true), (13, 1, false), (23, 1, false), (31, 1, false), (37, 1, false)] 39 3 (10 ^ 21) ∧
    rawFangClosedBelow [(3, 1, true), (5, 1, true), (13, 1, false), (23, 1, false), (31, 1, false), (41, 1, false)] 43 3 (10 ^ 21)) → rawFangClosedBelow [(3, 1, true), (5, 1, false), (13, 1, false)] 21 6 (10 ^ 21)
  intro hcuts
  rcases hcuts with ⟨hraw01, hraw02, hraw03, hraw04⟩
  have hcut01 := box_closedBelow_iff_raw.mpr hraw01
  have hcut02 := box_closedBelow_iff_raw.mpr hraw02
  have hcut03 := box_closedBelow_iff_raw.mpr hraw03
  have hcut04 := box_closedBelow_iff_raw.mpr hraw04
  exact box_closedBelow_iff_raw.mp (rankNineBridge3FiveOnlycomponent_153_closed hcut01 hcut02 hcut03 hcut04)
