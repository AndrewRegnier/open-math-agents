import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1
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
  private theorem rankEight1155Head1201component_15Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1283,1,true⟩],1881,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2232 0xee12b8f098613c8e6f2ae8508f2c685b7eb06c2f7d0e4d702fbc281e7f901e3dae7beaf77a3b08eb1369bdbd7ff20c3ea9b990aebf8deb30ab6e49de909e1bccdb303bcf6dfa303a0beef9101bed7bb8f71cba955000a0a89019d85ff088bbbf507000901b50193f6a35e86932cb1e11e93831383850c8dc912000701b501ddaf02000801b501e101001a01b501fd0100050a8901ef02000eed2b9b098613d8dbcfc1c108f9e3e9faef06c89ec595eb02fdf6cdfea501e593fbcbe37884aeb9fd36c7e6c8f320dea3f8c50af4e1a8970abfa1cad509e9b4cb9703bfe0c3c703a391c3dd01bff2c1c372a7d8a558000901af01aa9ef3089285f107000901af0194eec75e86932cd5ed1e93831392c10c97b512000701af01dee302000601af01210eed03001a01af01ee01000502f201e702000ef32ba1098608fdb2dc9cb106caf1ffaeb502ff90f489bb01e5f0c5d2bd78b4edcfe336ddec81ad20ebc0e79b0af995cd890ac3c0a18b09edb0ca8903c195b5d903a4baee8301c0c084dd72d5ef51000a04a101b0ebad0895aaef07000a01c301aad95e86932ce7f31e9383139a9f0c9cab11000701c301dfbd02000801c301f301001a01c301e601020000110d062134040709081819010c12000704b70110df02000ef92ba70986098181cebdf306cdc5b9c6ff0380ab9a94d101e6cd8fd99778e5ace5c936f3f1b9e720f8ddd5f10afdc9f1fb0ac7def7c109f1acc8fb03c2caa7eb03a5e498a901c18dc7f7738486d153000901af01b7b7e70898cfed07000901af0195e6eb5e86932cf9f91e938313a1fd0ca1a112000701af01e09702000701af010ef902001a01af01de01000501af01c902000f8b2bb90986098beea5a2b906d5bfe890dd0383fa8cb69301e8e2ededa579f6eaa6fb37b681e39521a0b4a1f30b8ae6e0d10ad4bafae33a000601af01c6e8fea104000601af01c2f691c55afbb2ed08000901af01cb9d9508a2bee707000a01af019ba15e86932db08b1e938313b9970e001401af018b01001a01af01c80102000010c702000f8d2bbb0986098d88cbadcf06d6b0fbc3cb0384adc3e4c501e981dbefc37a86ffae9d37bdaea0d321a4e8c6e50b8ca2ecf70ad5efecf540000601d801c7a5a4a704000601d801c38ffda35b87babb08000901d801cdb6d308a3cb9107000901d80197afa75e86932db68d1e938313bbe10f001401d8018d01001a01d801c601020000640e0132030f09182405070603100e00000016160a1401120615021207180c0408011028000a0cf1010f9d2bcb09860996dafc86ff06ddba96dabb0387c8fed7d501eaf8cc81b37b88a7e8ad37f8928cc321c88aedf50b9883cfa70ae196fe8537000701ac0187d4d703000701ac01dedb935be7f7ab07000901ac01df82c308acade107000a01ac01cfd75e86932de69d1e938313d0b10e001401ac019d01001a01ac01b301000603fb019f2bcd09860997f5a2929506deabaa8da90387fcb6868701eb97ba83d17b98bcefcf37ffbeca8121ccbf92e70b99bfdbcd0ae2cbf09736000601a901cbc3fadd04000601a901c4f8c6f15bf3fef908000901a901e19c8108adba8b07000901a90198e3dd5e86932dec9f1e938313d2fb0f001201a901200f9f03001a01a901b101000503ef019902000fb52be3098606e887ffbce3038cb29784ad01edeaf49c9b7ccaa4bfc538d0a7eeab21fcfea8cd0ba9d4e2ef0af291d7dd34000601a601d0db9d9f04000701a60194e7fb5cf8d2d307000801a60110f9b4ab08b9c1d908000a01a601c09f5e86932eaeb51e938313efa90e001401a601b501001a01a6019801020000000fbb2be9098606eadbb9d5ad038dccbd8fc301eec7bea2f57cfae3d5ab38e6ada6e5228a9b97a30bae8987e10af6b0ae9337000601a001d2908fb104000601a001c7e2ab955d9ce9bd08000901a0018080e508bce6d707000901a0019afcb15e86932ec0bb1e938313f7870f001201a0011f0fbb03001a01a0019101010000000fc32bf10986038f9a9ac98b01efc2f6abed7dbbb7f2b33983df9cdd229becaaeb0bb3f9b8f90afc83f6db31000601a301d481a7c904000601a301c8c9da8d5dcd87f508000901a30188e6dd08c197ff07000901a3019bccc95e86932ed8c31e93831481af0f001401a301c301001a01a3018901010000108302000fc92bf709860390b4c0d4a101f09fc0b2c77debf788993999e4d59722a98999c10bb8adddeb0b80a2cd9134000601a301d5b699db04000701a301979da75df19edf07000901a3018fb39708c4bcfd07000a01a30188db5e86932eeac91e938314898d0e001401a301c901001901a301108202000501a301ff02000fcd2bfb098603919bafb18501f0dd9cb7837e8ca196dd39a8bdd09322b1f1e3a50bbba5f6b70b838cb1b52e000701a301aee5e703000701a301caf4e35e89adfb07000901a30193e69308c6d5d107000a01a301b0e75e86932ef6cd1e9383148ea10e001401a301cd01001a01a301fe01000501a301fd02000fcf2bfd09860391cee6dfb701f0fc8ab9a17e9cb69dff39afea8dd122b6a688970bbce282dd0b84c1a3c72e0006019d01d6eb8bed029af0bf9301c9e4e0c15e95b5c9120005019d01dbd7991195ffd108c7e1fb03d69edf0f0006019d01c4ed5e86932efccf1e93831490eb0e0012019d011e0fcf03001a019d01fc010005019d01f902000fd32c81098601f1b9e6bddd7ebce0acc339bec388cd22bf8ed1fb0bbfda9ba90b87ab87eb280006019701d7e3d7f9029b88ceaf01ca98b7fd5eadc4e5120005019701ddefed119ab2cd08c9facf03d6c6eb0f00050197019cecf95e86932f88d31e93831495ff0f00120197011d0fd303001a019701f8010200000ff102000fdb2c8909867efdb4c9cb39dbf4fec522d0dfe5c30bc5caccc10b8cfed0b306d0d1bdb903d9d4f091029c99a9d701caffe6f55edde39d38c9d9b719eb83e511a398c508ceabf703d8b7b3029a92b9019dbd915e86932fa0db1e938314a0a70c8c950683e702dee901d2bf6ea1328f1e891c0fdb0a8309b10983038101e701a5694d372321150f0b07050301130ff0010200000107008101a000390101000100
      (by decide) ⟨940, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_15Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1283,1,true⟩],1779,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_15Block0 (.nil))
      27 2186 0x5060301052a167907131d040e070e00000005010c050112020e56180c04050101021023000a0686010df72aa509861ee4b4ffd1d512bc9fe697b308b2d4a2e7dd06948accdd9102e69c8bcd9f01d6f7a0c7f970cad48da73396a69da91eda96f7ff0a9e87d2d509ebf0fcaf099bae8bd503a3fafee503898faec701b3fded9972c4b9ed5b000901bb01aeaceb03000e01bb01cfe55e869329f2f708001a01bb01f701001a01bb019d01010000129702000dfb2aa909861eeda0c1cea112c1c6dac8c708b588eefe890695ecf3c2ed02e782faaa8301d7b4fcccb570eafe9beb33a4ff98a51ee2ffc1e30aa0ffeba109eedae0d3099e80e0a103a4f3caf1038a80a08b01b4b1c4d572e5abd964000901b801b3869f03000d01b8018bf7f15e869329fefb09001a01b801fb01001a01b801060dae010dfd2aab09861ef1d6a2ccc712c49a94e19108b6a395899f0696de86f5db02e7b6b1d8b501d7d3eaced370fb93a38d33acabd5e31ee7b3e6d50aa2bbf7c709f08fd2e5099faa8ac703a5aff0f7038ab8d8ed01b4cbb0b372f5e4cf5b00090ac101b5b202000e05f5018c8bf75e86932a84fd1e9383128b0e000b0da801d20100070da801220dfd03001901b501120100070da801892ab709861f8c98e8c2ab12d48ef1f4cd08bdc0f9cca3069c84fba6ef02e9eafdeee101d98cfedc8771dc91ced933d8b6c6d71f81edc4810aaba4c1ab09f8ccffd109a7a288ab03a899d59b038d8badb901b5e6b6e76ca680e138dd86bf5e000501d501bca4d703000e01d501849b54d5932aa9891291cd0c8c950685ef02dee901d387170008038e018901001a01d501ff0101000009021b0c24090f3b0701020211000607c2012f0e020a1818033c09010a0b000b07b401932ac1098612e1b094efbf08c3c4b8849106a0badca59502ebec92d6db01daa7a4e79d72acfaf38333fd94fa8d1f97f2fcbb0ab2d0fee909ffd5baab09adf0dbe903aac793b9038fa5c9a301b6e7d1bd6cf2fcdb3985af8558000501b601c7a48d03000d01b6018de8b954d5932ac793129ebf0c8c95068a9502dee901d49d18000601b901200e9303001a01b901ef010103000704a001dd02000e9f2acd098612f1a4f282fb08cae29cc79506a5e1d0d6a902eea0deed8701dbe0b8f4d1738df99ecf34a99feb811fb2acd9e70abbb9c8cd0a8892e79709b5e8d9cd03adb0f7dd0391f89def01b882d7f16dcfab8739b5dfd95c000501b201d4bd8103000d01b2018ee0dd5e86932aeb9f1e938312adfb0c8c95068fa902dee901d5d11b000801b2019f01001a01b201dc01000607b301a72ad5098612fbf2dae5a308cfcbb4f3ed06a9a69ea1e102efeebca6cf01dcdbf0fdc973cecdbbd734c6d1e0f91fc3fdedaf0ac1a9f9e50a8de6afdf09bb8e82e503afa28ff50393da80f701b8ea86e96e8cf4cf39d6809158000501b501dda2f903000d01b5018fb0f55e86932b83a71e938312b8a30c8c950692e102dee901d6c91b000801b501a701001a01b501cf01000504cc01b902000eb72ae5098613918eaca9f308d99de5cd9d06b0afb9b8d102f389f799df01ded2e18fb974cff5f5e73581b5cce91fe7a094bf0acd8adc950a998dc0ef09c5d8d59503b384c0a503979dc78701bab8e4d96f8887df3a96c1815c000501b901eeeee903000d01b90190d1a55e86932bb3b71e938312ccf30f000a01b901d8b902000801b901b701001a01b901b8010200000107008111a502000ec52af3098613a3d6c3d5f908e1d5f09bb706b6c7c19cd302f5f1fadebd01e0aae39f8b75c189a8d535b4ecfb9b20868e96dd0ad7afb29f0aa2ffdfed09cef9fd9f03b6aacacf039aa8d4b501bbedd6eb6ff3e8bd62000801de010ffea19b04000d01de0191ddcf5e86932bddc51e938312def90f000b01de018b01000801de01c501001a01de01a40102000017070303051115051830150302130301100000001202041e0a0906251d180c0b01010e28000a0784010ecb2af9098613abd0f29fd708e5a4e2bcf906b99afbb59d02f78ca0e9d301e187ada5e575f1c8bebb35caf2b3d52093ab85b30adbe3d7910aa79eb6a309d2f5fc9103b7dfbce1039bd1fedb01bcbb9a8570a1ffd355000901b50184edd503000e01b50199e15e86932befcb1e938312e6d70e000a01b501dae502000801b501cb01001a01b5019b01010000119702000ecf2afd098613b0f7e6d0eb08e7d9aed3a506bafda29af902f7f38fc6b701e1c589aaa17691f2ccff35d9cbaed1209c93cf970adedbefdd0aaa889ac709d5c8d0dd03b8d888ed039cc2f09f01bceef1c170c0e4b75e000901b20189a0d103000e01b201c1ed5e86932bfbcf1e938312ebeb0e000b01b201a101000801b201cf01001a01b2019601020000000ed12aff098613b3cba0e9b508e8f3d4debb06bbeeb5cde702f8a6c6f4e901e1e3f7acbf76a287d4a135e0f7ec8f20a0c7f4890ae097fc830aabbd8cd909d6f1fb8303b994aef3039cfba98101bd88dd9f70d096e95b000901b2018bba8f03000e01b201d5f35e86932c81d11e938312eeb50e000b01b201bf01000801b201d101001a01b2019301000601b201d52b83098613b8f2959ac908eba8a0f4e706bdd0dcb3c302f98db5d1cd01e2a1d3b0fb76c2b1e2e535efd0e78b20a9b0bded0ae39094cf0aaea6f0fd09d9c4cfcf03ba8cfaff039dec9ac501bdbcb4db70eefbcd54000901b2018fed8b03000d01b20192fdff5e86932c8dd51e938312f3c90f000a01b201dbfb02000801b201d501001a01b2018d01000501b2010ed72b85098613bbc5cfb39308ecc2c6fffd06bec1efe6b102f9c0ecffff01e2c0c1b39976d2c6ea8735f6fda4c920ade4e2df0ae4cca0f50aafdbe38f09daedf9f503bac9a185039ea4d3a701bdd6a0b970feadff38c9d9b719dbd799109286c9088ac3d103d69edf029a92b9019392855e86932c93d71e938312f6930c8c950683e702dee901dc996ea1328f1e89210ed70a8309b10983038101e701a5694d372321150f0b0705030113118b010101af00330101000100
      (by decide) ⟨889, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_15Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1283,1,true⟩],1639,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_15Block1 (.nil))
      31 2395 0x30303010102184815490218182a0602160112000000160007109d0100149f02000cf929a709861ccdfaa1bcfb119596948afd07e6dbc3a7f305dcb286d8ff02ccf3ebe2d101c7df8dbb9768d0a5c3c92fc7b3fbe71cc4b8e3f109c1bdcbfb0992ece5c108c882a2fb0386a4a1eb02edabb6a901db9a86ff6ab8b7e360000501b801a8a5c903001101b80181e0eb54d59326f7f917aeaf0c000701b801ab9902000b01b801f901001a01b8019e01000501b8019102000cff29ad09861cdb9bc4b7ed119d90c2d4db07eaaab5c9b505df85c0f1c902ce8e91ede701c8bbd7c1f16980e4d9af2fddb9b4a11cd1d5d2c709c5f1f0ed09978bbbf708cbfea1ed0387d993fd02eed4e0cf01dbffd3c96ae9e2c55e000501b801b6e7af03001201b8019cfd54d5932789ff17b9990b000701b801acdf02000a01b8010cff02001a01b8019001000501b8018702000d8329b109861ce48786b4b911a2b7b785ef07ecdf81dfe105e0e7e7d7a502cef580cacb01c8f9b3c6ad69a18ee7f32fec92af9d1cdabe9cab09c8ea89b90999f5a09b08ced0f6b90388d1e08902efc5d29301dcc3b1a56b8ad4b15e000501b801c0bdf303001201b801c58954d59327968317c0b50b000701b801ade302000b01b8018301001a01b8018601020000148302000d8529b309861ce8bce7b2df11a58af19eb907edf9a7eaf705e1d8fb8a9302cfa8b7f8fd01c998a1c8cb69b1a3ef952ff3beecdb1cdef2c19d09caa695df099baa92ad08cffaa0df03898e868f02effe8af501dce5a0936b9b8da738c9d9b71fc5a9950fb7818f70000d01b50182d98f54d593279c8517c4830c000601b50103aea503000b01b5018501001901b501148201020000000d9d29cb09861d9dc1f39ea711c4f4abc5b107fcb4f0f0ff05eca6e3ecbb02d491d0a5d501cc8ac9e3b36af3a0c6ad30cbd4cec31d93e5fbf509dbf7a9a709aca4ec8508dfea9ca7038ee1ced702f5a3b48d01aaf2fd936ce0b8af38fbd4b166000501b801c4d19903000e01b801c9d754d59327e49d17efab0b001401b8019d01001a01b801cb01000504d101c302000da129cf09861da6adb59af311ca9b9ff6c507fee9bd87ab05ee898ad29702d4f8bf82b901ccc8a5e7ef6b93cad4f130daadc9bf1d9ccec5d909deefc1f309af8ed0a908e2bcf0f3038fda9ae302f694a5d101aba6d4cf6d81aa9b398cf1c562000501b801c9aacd03000d01b80184f1e354d59327f0a117f6c70c001401b801a101001a01b801c201000504d401bf02000da329d109861daae396999911cceeda8f8f088083e392c105eefa9e858502d5abf6b0eb01cce793ea8d6ba3dfdc9330e1da86fd1da182eacb09e0abce9909b0c3c2bb08e3e69b99039096c0e902f6ccdeb301abc0c0ad6d91e3913995c08f62000501e101cbd7a703000e01e10185e954d59327f6a317fa950b001401e101a301001a01e101be01000504d7011504190414150318100802020e030101021200000012011701052b161f1f0a01020c22000a0d94010dad29db09861dc0effb90d711da8ffd8a81088687a1caaf05f3afff83ab02d7ad8b98e501ce81b9f5a36bf4c980bd3186b8bab31db788a38509e7d88bd709b7cbfd9508eab4eed70392c3ff8702f8e6fa9d01acc1db836de3ffdf39c0c9815f000501b801d7b6e903000d01b80185ea8754d5932894ad188c9b0c001201bb01210dad03001a01bb01a901010000139102000db929e709861ddbb2c186bb11ea84da9dbd088da5868db305f8d6f3b4bf02d9e1d7af9101cfbace82d76cd5c7ac8931b2c3aba71dd1c280b109f0c0d5bb09c089aa8108f2acecbb0395ade3ab02fbb9cee901addce1b76ec6d5a339f4a0bd68000501bb01e5c38503000e01bb01e2ab5e869328b8b908001a01bb01b901001a01bb019001020000138d02000dbb29e909861ddfe8a284e111ecd894b687088ebfac98c905f9c886e7ad02da958eddc301cfd9bc84f56ce5dcb3ab31b9efe8e51dd5f6a5a309f1fce1e109c1be9c9308f3d696e10395ea89b102fbf287cb01adf6cd956ed78e9939fcef8768000501bb01e7efdf03000d01bb0186f6b15e869328bebb09001a01bb01bb01001901bb01138c0102000012f902000dc529f309861df5f586fc9f11f9f9b7b0f90894c2ead0b705fdfde7e5d302dc96a3c5bd01d0f3e2908b6db6c5d7d531dece9c9b1debfbdddd09f9a99f9f09c8c6d6ed08faa4ea9f039897c7cf02fe8ca3b501aef7e7eb6fa9aae765000901bc01f3cfa103000d01bc0187dacf5e869328dcc509001a01bc01c501001a01bc01f801000a04b301cd29fb09861e87cc8af5b71284c7a093a10899ac82fd8f0681c2b5b18b02dde480ff8501d1ef9a99836df799f4dd31fc8092931dfdccf1a509ff99d0b709ce9a9fb508ffca93b7039a88dfe702ffee86bd01afdf96e36feb8ebf5a000801bc010ffd828904000e01bc01aae75e869328f4cd08001a01bc01cd01001a01bc01e9010103000802f701d32a8109861e94edadf0a9128cc1cedcff089cfaf59ed1068495efc9d502defea78a9b01d2cbe49fdd6ea7d98ac3329285cacd1e8ae9dffb0a83cdf5a909d2b8f5eb0983c692a9039bbdd1f9038197b0e301b0acd9fd709cb9a15a000901bb0184889703000d01bb0188e6f95e86932986d309001a01bb01d301001a01bb01dd0101000012d302000dd92a8709861ea28ed0eb9b1294bbfda6dd08a0c9e7c0930686e9a9e29f02e098cd95b101d3a8aea6b76ed898a0a932a88b83871e9886ced10a88829a9b09d6d7cca10987c2919b039cf2c48b0382c0db8901b0fa9d9770cde48364000901bc018b8ea503000e01bc01a38b5e86932998d908001a01bc01d901001a01bc01d20102000001070081000ddf2a8d09861eafaff3e68d129cb6abf0bb08a498d9e1d50689bce3fae902e1b2f3a0c701d484f8ad916f88d7b68f32be90bbc11ea5a3bda70a8cb6bf8d09daf6a2d7098bbe908d039ea7b69d0383ea85af01b1c7e0b170ff8ee565000901b8019294b303000d01b80189df9d5e869329aadf09001a01b801df01001a01b801c701000501b8010df12a9f09861ed793dcd6e312b4a5b7cdd508af85b0c69b0691b792c4c702e581e5c28901d69ad6c19f709a94f7c13380a0e4ef1eccfa89a90a99d3ade309e7d2a5f90997b28ce303a2c68cd30387e684a101b3b0a9ff72938f8b38c9d9b719dbd79910a7a6dd088ac3d103d69edf029a92b9018b93d35e869329e0f11e9383128bb50c8c950683e702dee901d2bf6ea1328f1e89220df10a8309b10983038101e701a5694d372321150f0b070503011312a7010101b5003b0101000100
      (by decide) ⟨819, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_15Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1283,1,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_15Block2 (.nil))
      20 1736 0xd0d08103016260c11080a00000d000801d401eb02000caf28dd09861baab59cfbfd10b386aafdcb0bdba98cb59107ba8ec28ac505bbd7b8ff9902be84ebae9701bee9a6e8c163fa9ab6df2db7c698f11ba1aa8ef7098b8e84fd08dec7e6a706d0d1bdb902f4eda28d029af0bf930195cab7db4d9385cb28b4d29514ab999109fcb6f50592ab8502dc8efd7bfb8d6fcc8d2599af1e938316a8e90187000701d501988f02000b01d501af01001a01d501ea010200000105011715040e0266110930020a0c011016000801d301c102000cbd28eb09861bc9adc3f08710c5cec2a9d10be8caafb08307c2c6ccd8df05c1efc0e39b02c0eceef2f501c0c1a8f89364ebade9cd2deafdc7a31bc09891950995b2db8708e8ba85a508a0aaae8702f893acb702e08e8fad01d3a2899b66cb8c8f64000501d3019793cd03001101d30187b754d59325c3bd16c28b0b000701d3019bdd02000b01d301bd01001a01d301c00102000043011814041813030410010203010e14000804df01b502000cc128ef09861bd29985ecd310caf5b6dae50becafa789ff07c4fb98ef8b05c3d1e7c8f702c1d3ddcfd901c0ff84fccf658bd7f8912df9d6c29f1bc980daf90998aaf3d308eba3e9c908a2fd82d302f98bf8c302e0ff80f101d3e5e6f766ebfdfb64000501ba01a0ea9103001101ba01afc354d59325cfc116c9a70b000701ba019ce102000b01ba01c101001a01ba01b401020000000cc728f509861bdfbaa8e7c510d2efe5a4c30bf286dad0f907c8ca8b90cd05c6a5a1e1c102c2ee83daef01c1dbcf83a965bc978df72e8fdbfad91bd69dc9cf099cdf98c508efc2bfff08a6f981c502fac0ead502e2a8ab9701d4cbb3c1679da8dd67000501d401afabf703001101d401ebd554d59325e1c716d4910b000801d401a701000b01d401c701001a01d401a3010100000c010301010613260a71051a120204191016000b03b401c928f709861be3f089e5eb10d5c39fbd8d0bf3f996bdf707c9e4b19be305c796b594af02c3a1bb89a101c1fabd85c765ccac95992e9788b8971bdad1eec1099e9ba4eb08f0f7b29108a8a2abeb02fafd90db02e2e0e3f901d4eda2af67ade1d360000501d101b4979903001001d1017dffdb54d59325e7c916d7df0c000701d1019ee902000b01d101c901001a01d1019d0101000019352902051715080e01050111000803c601159302000ccd28fb09861becdbcbe2b710daea93eea10bf7de8e97f307cc98fdb28f05c8f8dbfa8b02c488a9e68501c2b8998a8365ecd6a3dd2ea5e1b3931be3bab8a509a193bdb708f3e196b508aaf580b702fbf5dce702e3d1d5bd01d5b1808b67ced3bf65000501e301bdeddd03001101e301a7e754d59325f3cd16defb0b000701e3019fed02000b01e301cd01001a01e30192010200000304021007018c1e0a0e1b0f070c00000004160806120905221701181205020e25000b01e201d3298109861bf9fceedda910e2e4c2b7ff0bfdb5c1deed07cfe7efd3d105cbcc9692d502c5a2cff19b01c394e390dd669d95b9c32ebbe6ebcd1bf0d7a6fb09a5c7e2a908f7ffeceb08aef0ffa902fdaacef902e4faffe301d696ccd567fffea160000501e201ccafc303001101e201e3f954d5932685d316e9e50b000801e201b301000b01e201d301001901e2011581010100001c022f07200901120a140d0902010e0000000221172604011206200405080c25000a04b0010cd5298309861bfeb2cfdbcf10e5b7fcd0c90bffa7fdcbeb07d18295dee705ccbda9c5c302c5d6879fcd01c3b3d192fb66adaac0e52ec393a98b1bf58bcbed09a783eecf08f9b4defd08b09aa9cf02fde6f4ff02e5b3b8c501d6b8bbc36890b79761000501ba01d19ae503001001ba017ef7ff54d593268bd516edb30c000701ba01a1f502000b01ba01d501001a01ba01fb01000601ba01db298909861c8bd3f2d6c110edb2ab9aa70c84ffb192e507d4d18880a905cf90e3de8d02c6f0adaae301c4909b99d566dde9d6cb2ed998e1c51c82a8bac309abb893c108fdd3b5b308b496a8c102ff9be79102e6dce2eb01d79e888d68c1e1f960000501b401dfdccb03001001b4017fb49154d593269ddb16f89d0c000701b501a3bb02000901b501220cdb03001a01b501eb01000501b5010ce5299309861ca1e0d7cdff10fad3ce959907dad4c6b89705d3c6c4dcb302c8f1c292dd01c5aac1a4eb67aed2faf52efdf794fb1c98adf2fd09b2e4d0ff0984dbf08d08bae4fbff0381c9a5af02e8f6fed501d8c7b2b36993fec738c9d9b71ef7f4f50fb7818f088ac3d103d69edf029a92b9018098af54d59326bbe5178aa30c8c950683e703a68501d2bf6ea1328f1e89210ce50a8309b10983038101e701a5694d372321150f0b070503011314d1010101b200250101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_15Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1283,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_15Block3 (.nil))
      31 3074 0x18e5020004000601d40119cdb5abd1910faeb9cdb0d70afccddbebf506fdebd1dbf9058fbdef909d03d499f3f9a724000601b0010298f5f8e2b106000601aa017fd8c2c3ff05000501a5013bcbb8d2f705006101a001260bcb03001a038201e4010cbd024ce8a082f3b30bcb27f9098602a9f99b9ed301b2e2a9f8e55dd1fdcbbb2ac89696d519c4f3dab308c1d19e910897f39ba302dda6b3e102c6fcebdb01d1ca9f87018c90f7a745ee8aad1fe0cac31386dff509fdb8ab5a000501e201c690917490e16cdadb22eccb1e938314f4ad12000701e20195c102000501e20139f71e891d0bcb07001a038201b20104000018d3020009000601e40119d6a0edcddd0fb3e0c1e1eb0b80b2d3c5f10780a09df2a50591a095f5f903d5bbc6c1fb24000601c0010299d6f78dfd06000601ba01018084cdb4f306000501b4013be081ff8b05001401af0107d7c997dd05000505ef010a01a5010505ea014301a001290bcf03001a02f001d201000502f00182e2c8e9970bcf27fd098602aae089fbb701b3a085fda15df2a7d9ff2ad6ef91d119cddca49708c4c9b6dd089adcffc702de9effed02c7eddd9f01d292ccdb018cc1a7fb468699c91febc5e7138da9f10a80f1af54000601d00180dd74b8ed6d809f22f8cf1e938314fbc911000701d00196cd02000601d0018b1e891d0bcf06001a02f001a9010400000006000601d50119dad6cecc830fb6b3fbfab50b82a58fb2ef0781bac3fdbb059291a9a8e703d68cafe6a524000601b101029a87b6a3e306000601ab0101809ad2edad06000501a5013beaa6d59505006101a001260bd103001a02f501c9010cab024d9083ebe4890bd127ff098602ab93c1a9e901b3bef3ffbf5e82bce1a12ade9bcf8f19d290c98908c685c383089c91f1d902dedba5f302c8a6968101d2b6e3c5018cd9c0a54692a1971ff183b91390ceef0a82cdf15a000501d501c7b98374ccf36d938122fed11e938314ff9712000701d501979302000601d501951e891d0bd106001a02f501a401000502f5010601da0119e3c290c8cf0fbbdaf0abc90b868a878ceb0783ef9093e70593f3d08ec303d7ae82aef924000601b601029ae8b4cfaf06000601b0010180c6dddea106000501aa013bfef081a905001401a50107dbc596cf05004d01a001270bd503001a02fa01b7010c9f024daac6b1d9ed0bd52883098602abfab086cd01b3fcd083fb5ea2e6efe52aecf4ca8b19daf992ed08c8fddbcf089efbd5fd36000601d501dfd3f1ff04000701da0189f0f946aab0b31ffbfedd139798eb0a8686f513000501da01c8a9cf74f4ff6db8c5238ad51e93831586b312000701da01989f02000601da01a91e891d0bd506001a02f4019b01000502f4010601df0119f0e3b3c3c10fc3d59ef5a70b8be1bad3e50787be82b5a90596c78aa78d03d9a0be9bf702ad94d691e3029bf9f290e130000601af01018188ee87cf06000501a9013c9dde83c705001401a40107dfc195c105000b019f01cac0b1eb040043019a012801001b019a01189d010c91024dd2aa9acac30bdb2889098601b4d99a8ad55ed3a685cb2b82fa82c519e89681c308cdb280c108a39aacb331000601d001e188e49104000601d0018dd2b9f746cec79d208cb7d313a187e50a8b9cbb14000501d001c9d2c175b1916df0eb239cdb1e938315919d12000701d00199f102000501d0013ac71e891c0bdb07001901d0010c8e02000502df010601d5011a8ba5f9b9a50fd3c9fc88e30b9790a1e1d9078edbe6f8ad059bedfed8a103dd85b5f5f302afc9a2a88f029e9ced93c501b692ae988901828d8edaab5fb4a4b1973cdbba8883460061018f01260be703001a02da01eb010bfb024ea1f1ecabef0be7289509862baf84f3b91a82cfdeef08d69acaa508abd7d99f25000601cb01e3f2c8b504000601cb018ee3cbf34796f4f120ada9bf13b4e5d90a95c7c714000501cb01cca4a576a9b56ee1b723c0e71e938315a6f112000701cb019d9502000601cb01831e891a0be706001901cb010bf501030000000bf328a109861aa5e8bfaf890fe3bed99c9f0ba2bf88efcd0795f9cbbbb105a194f389b503e0eaadcfef02b1fdeebebb02a0bfe896a901b7cbc2a5bd018391afad876095a2dce32bdb8fe4ad1a9d89bc9b08df83948908b495868b62000601c501e6dcacd904000601c5018ff4ddef47dfa2c520ce9bab13c8c3cd0a9ff2d314000501c501cef68977a1d96fd28323e4f31e938315bcc512000701c501a0b902000601c501bf1e89250bf306001a01c501bb01000504de010bfb28a909861ab7bfc3a8a10fee8cc1fec70baa88f8a3c5079ae2e3e88905a4d9c0d4ed03e3add2e19702b3cbcbf88302a281e4edc101b8c6faaeb560d5f6f9eb2bf8c1daa51aaedacfe308e4f3c5a108b9e8ced355000601c201e8cdc4f104000601c2019ac5e6d504000901c201d5d7c50aa6e4db07000501c201d0d7a177f1f1709d8b23fcfb1e938315cafd12000701c201a2d102000501c2013be71e89240bfb07001901c201179d02000504d801f102000c8728b509861ad282899e850ffe819f92830bb5b7dfb1b907a280c8ab8d05aa80b5868103e792cabb9302b680988eaf01ba808ebbe961b6f5a5b72ca4cccb991ac994ad8f08eddc8f8508c2a5fbbf52000601d701ebb7a99504000601d7019be0ed8904000901d701e9b5b90ab18fe707000501d701d3a98578ea956ce39524a1871e938315e0d112000701d701a5f502000601d701a31e89230c8706001a01d701f0010200001f0104120b12010412170330110813000c06a2018d28bb09861adfa3ac98f71085fbcddbe10bbb8f92f8b307a5cfbacccf05acd3ef9ecb03e98586a89102b79abe99c501badcd8c2c361e7b4bb9d2cbad283d31ad6b19be508f290b3f708c6c4d1f54e000601bf01ecec9ba704000701bf01aeb0a303000901bf01f3a4b30ab6a5ad07000501bf01d4d1f779a6a76d99a724b38d1e938315ebbb12000701bf01a7c702000601bf01c11e89230c8d06001a01bf01db010006069c019128bf09861ae88eee95c3108ba2c28cf50bbef48ad2af07a88486e2fb05aeb69684a703eaa6d8f0e502b881acf6a901bb9ab4c6ff6287dec9e12cc9aafecf1adf99e5c908f588ccc308c9aeb6994e000601c201ede4e7b304000601c2019ce28703000904dd0113f9eeaf0ab9de07000604dd01d5c2c379ceb36dbdb324bf911e938315f2d712000701c201a8d302000601c201d51e89230c9106001a01c201cd0101000016b902000c9728c509861af5b09190b510939cf0d6d30bc4cbbe99a907abd2f984bd05b189d09cf103ec9994dde302b99bd381bf01bbf6fecdd962b89ddfc72cdfb0b7891aecb6d49f08f9bcf1b508cdcd8ccf58000601bc01ef99d9c504000601bc019dafcaf904000901bc0183dda90abef3f707000501bc01d6ebb57a8ac56df3c524d1971e938315fdc112000701bc01aaa502000501bc013cf31e89230c9707001a01bc01b801020000169f02000c9f28cd09861b87879589cd109dead9b8fb0bcc95adcda107b0bc91b19505b4ce9de8a902bae9b0bb8701bcf2b6d6d162f8f1fccf2cfce2ad811afe87e7e708ffada2cd08d3a0d59752000601df01f18af1dd04000601df019e96f9f104000901df0190f1a10ac5e5ff07000501df01d8cccd7adadd6ebbdd24e99f1e9383168bf912000701df01acbd02000601df019b1e89220c9f06001a01df019e01020000222c01171b02191506160a0000001b0313171c180101052b0c02010a0e22000a02f9010ca328d109861b8ff2d7869910a391cdea8f0bcffaa5a79d07b2f0ddc7c105b6b0c4ce8502bbd09f97eb01bdb092db8d63999c8b932d8bbba7fd1b86f0b1cb0982a5bb9908d68ab9bb49000601b901f283bde904000601b90194b9a5df04000901b90197bb9d09f2e0b107000501b901d9bd997b82e96edfe924f5a31e938316939512000701b901adc902000601b901af1e89220ca306001901b901169102000501b9010cab28d909861ba1c9daffb110addfb6ccb70bd7c494db9507b7d9f5f49905b9f59299bd02bd9dfcd1b301beabcae48563d9f0a89b2da8ed9df51b98c1c593098895ecb108dbde828306d0d1bdb902f3f4d681029af0bf9301959a87874d9385cb28b4d29514a4cf9509f99a890592ab8502db9eb17bd3816fa881258dab1e938316a1cd0c8c950683e703afe101d2bf6ea13dd71e89220cab0a8309b10983038101e701a5694d372321150f0b070503011315f7010101b600390101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_15Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1283,1,true⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_15Block4 (.nil))
      23 2865 0x2c03030543290709020205070c00061d9a010d031811010501300f0914040c0a02011011000b1ffa011b87020004000601ec0118d1d49080e90ee498f080bf0ac7c8d080ad12000c01da0103c2c2f0808f06000601d401028ea890808906000601ce017aefaa97a705000501c90139abb5e8df05001401c40107aff1a2e9050005098b010a01ba0105098b010501b50101bce3ba95050005098b013d01ab012b01001b01ab011b86010dc50249f4fcb082bb0b9327c1098606dc8ba7a39104f6ddd08095029ed98d8bdb01ac82a1ba9d5a8db0808328fab8dd8d18c9bbd1bb0898bec5e907f0aa9fab02d08e8ab902bad0b6a301c9d59fef52000501d1019cb5a51ec78ccb12aad4ad08fed28104aedd9d02b9e7e96fdfb968cda321c4931e9383148fa526000801d1019901000601d101df1e891f0b9306001a02fc01c3010400001afb020009000601d30118d689f0ff8f0ee6ecaa99890ac9bb8bedab12000c01c10103c393d9a4b906000601bb01028ed8cf95ef06000601b5017b85afcfe105000501b00139b5dabee905006001ab01260b9503001a02fd01fa010dc5024a829dd2fdad0b9527c3098606dda5cdaea704f7cee3b383029f8cc4ba8d01aca18fbcbb5a9dc587a52981e59acb18cdeff6ad0899fad28f07f1df91bd02d0cab0bf02bb88ef8501c9f9b6d951000501d201a8bcf31eccca9d12adf9ab0980a0b704afc1bb02baa08f6ff3bf68e08521ca951e93831492f326000701d20186df02000601d201e91e891f0b9506001a02fd01bd01040300070dc9010601d30118def5b2fbdb0eec939eca9d0acda083c7a712000c01c10103c4b5abed8d06000601bb01028fb9cdc1bb06000601b5017bb1bac0d505000501b00139caa3eafd05006001ab01260b9903001a048001e3010db9024a9ce098f3910b9927c7098606dfda99c4d304f9b18a98df029ff3b396f101acdeebc0f75abdef95e92990be95c718d6d8c091089cf2eadb07f4c8f5e102d1c2fccb02bbf9e0c901cac1e4ad510005048001c0cc8f1ed7c5c112b4c3a70983bda304b189f702bb90db709bcb6985c921d6991e9383149a8f26000702d50187eb02000502d50137fd1e891f0b9907001a048001b101000516e3010602da0118ec96d5f6cd0ef48dcd93fb0ad2f7b78ea112000c02c80103c6a7e7da8b06000602c2010290cb8b82ed06000602bc017bf3caea8305000502b70139e991ed9b05001402b20107b7e9a0cd05000507bb010a02a801029af0bf9305000502a30101beaed3a901a9dd8ca50191a18af10187fce013000510b6015cb7fba556c3e0874d9385cb43e4e2f93fba9be338c9d9b730b5d8fb2da9cad928b4d2951ee7feb71d86cefd1cebf5ad1b98f9cf19dbd799189fcaf312beb2a111a7939b0fb7818f0d9aa3f30caea0810b82dc9d09d7c4ff0988a8c5088ac3d10694e68b05e2b1890592ab8504b3b6d1048fb5ab03d69edf78002501ab01460b9f03001a02f701c1010da1024ac4c481e3e70b9f27cd098606e3a98be69504fc84c4b1a902a18dd9a28701adbbb5c7d15aeeaeabcf29a6c3ce8118e3f5aee708a1a78fcd07f8e7cc9702d2f7eedd02bda38aef01cbaea8eb799df6bf43e4e2f91ee7feb712beb2a10988a8c504b3b6d102bcb9cd70d7dd69bdef21e89f1e938314a4f97c000701cc0189bd02000601cc019b1e891f0b9f06001a02f701a0010300001a97020009000601ce0118fdedd9efe50efedbb5f6a30adac1a6c29912000c01bc0103c8eb8cebb306000601b60102928d87da8506000601b0017ccbe0cbeb05006501ab01250ba703001a03c70196010d9d024af9c98dcfaf0ba727d5098606e892a492ed04ffc991fce102a2dbb6dbcf01aeb6edd0c95baf82c8d729c3f5c3f918f5c6c2af08a797c0e507febb94df02d4e986f502bf84edf701ccbf8493510005029c019581b11efdf4ff12cbc699098ee29d04b6c7c902be9ae571a7f56a88f72280a71e938314b3b1260007029c018bd5020006029c01c31e891f0ba706001a03c1018b0104000018040218050c062c2316090c0c00000012030102100817011814040f2013010203011228000718016501120a0408012f0217191a0d0504011011000a0cb9010601dd011986d99becb10f8482aaa7b70adea69e9c9506eac6f0a99918000601c50103ca8cdfb48706000601bf010292ee8685d106000601b9017cf7ebbcdf05000501b4013aa6edf1d705001401af0107bfe19eb106d0d1bdb90a004c01a5012801001b01a5011a81010d83024b948bd3c5930bab27d909860581abb8e2bd02a3c2a5b8b301aef4c9d5855bcfacd79b29d2cebef518feaf8c9308aa8fd9b10881a4f98302d5e1d38102bff5dfbb01cd87b1e74c000501f001ad90cd1f88f0a312d290950991ff8904b8908502bf8bb171d0816aaebb228cab1e938314bacd26000701f0018ce102000601f001d71e891e0bab06001901f0010d80010300000e1d13301107180703090102010214000606880101070081000019f702000a000601d801198b8efcead70f86d5e4c0810ae098da899306ebe196b4af18000601c00103caddc8d8b106000601ba0102939ec59bb706000601b4017d8df0f59905000501af013ab192c7e105001401aa0107c18ac8d705004c01a501270bad03001a02f301f6010cff024ba1acf6c0850bad27db098605829ccc95ab02a3f5dce6e501af93b7d7a35bdfc1debd29d9fafcb31982e3b18508abcbe5d70882d9eb9502d69df98702c0ae989d01cdabc8d14b000501ce01b9989b1f8eadf512d5b5930993cdbf04b8f4a302bfc3d771e4876ac19d2292ad1e938314be9b26000701ce018da702000601ce01e11e891e0bad06001a02f301fb010400000006000601d3011998b09fe5c90f8ed09389df0ae5f08dd08d06efb088d5f118000601bb0103ccd084c5af06000601b5010294b082dce906000601af017dd0819ec705000501aa013ad080c9ff05006001a501260bb303001a038c01d7010cf9024bc990dfb0db0bb327e109860584f086adf502a59082f1fb01aff081ddfd5c9080f4a329f080b4ed1990809fdb08b0808ac90886f8c1cb02d7d2eb9902c1d7c2c301ce988d8f799df6bf44ddaf851f9ee6eb12dfa48d0998b8e104bba0fd02c0ecc972a0996af9c322a4b31e938314c98576000701e7018ef902000501e70138ff1e891e0bb307001a038c01eb0103000006122b02010e020a180302010f040e140007039c01199d020004000601d30119b2f2e5dbad0f9ec4f09d9b0af19ef4de8106f6cded98f518000601bb0103d0b4fc9fab06000601b5010296d2fddfcd06000601af017ed4a1f1a305000501aa013b8ddccebb05006001a5012601001b01a501199c010cd3024c98d8b192870bbf27ed0986058a96fadf8902a7c4cf88a701b1a995ebb15cf0ff9fef2a9c8ba5e119aab9fd8708b8e8d4ad088fb5eeb702dabccfbd02c4aa978f01cff1968b799df6bf40eeeb831fbfd8d711d8b4bb09a28fa504bffab102c3bead7398bd6bea8f22c8bf1e938314ded977000701f701929d02000601f701bb1e891e0bbf06001a039701ce0104000004210807141007092c0c010a01010e0000000409035d060b0a0313110c010c24000a02f6010601d40119c8ffcad2eb0fabe693988d0afadb9ffef706fcd1abd0e3058eccdbddaf03d3c98ad4fd24000601b0010298c5b9cccb06000601aa017fc2bd8bc505000501a5013bc193fced05006101a0012601001b01a00118ed010cbd024cdafedff8c10bc927f7098602a9c5e3f0a101b2c3bbf6c75dc1e8c4992ac0e9d99719c0bfb5c108c09591eb0896bea99102dcea8ddb02c6c4b2f901d1a6889d018bf8defd45e282df1fdb8cf11383baf709fbdbe90592ab8502c5d7eb73fcdb6cc7f922e6c91e938314f0df0c8c950683e70394fb01d2bf6ea139ed1e891d0bc90a8309b10983038101e701a5694d372321150f0b07050301130cb6010301a400250101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_15Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1283,1,true⟩],1363,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_15Block5 (.nil))
      17 1906 0x1404050f0301180e221205011b11010410000603ba013e020402021503301304011304011002060e0a011415000d14b0011ea3020004000601d30117cd87b2b3f506000601cd010a8edeccbae906000c01c70103afca99bea306000601c1010282f9a8f29506000601bb0175da86f9db05000501b60136f6e9d2b305006001b1012601001b01b1011ea2010f9d0246e796979bdf0ad7278509860e94d19e9f9306b7f6b0d3fd04dc9b8a8ab10292d2909bff01a4e4bcf79956a8b8a687279e82a8c917c59afedf07ecb3d4f507c5f7bf8f02c1fd958502adb38fa701c197f38358000503fb01b2d1811da2d3af11c7fee908cea1ad04979e9902accef56b8685649aa7208fd71e938313a38126000702bb01f5e502000602bb01b31c93200ad706001902bb010f91010400000602041405011505300e0a220208030216000b07ad010602b50117daa8d5aee706000602af010a94b68081e306000c02a90103b1bcd5aba106000602a30102848ae6b3c7060006029d01769c97a3890500050298013795d7d4d1050014029301078c95ace705000507ad010a028901050ab6010502840101b5d188fb0500060ab6018acca7d30181debda1799df6bf5899a4ef52c7e1954d9385cb40d6e7eb3cc5d8a938c9d9b72e99b7f12b9fbf8b28b4d2951db38ca51bdc87f71bc2cb8719f9a5ed19dbd79945003101c001390add03001a03c101f30102040304100a06060327250b10120e011005478efa808cb50add278b09860e9ccbcce8f106bbc5a2f5bf04deeec4a2fb0293ecb6a79501a5c186fdf356d8f7bbed27b487e18317d2b7edb507f0e7f9e707ca9695c502c3b2879702aedcb9cd01c284b7c1799df6bf40d6e7eb1db38ca511d1ede308d38ccf0499caf302adf7e76bc29764d2cd20a1dd1e938313adeb01910007028101f7b7020006028101d11c93200add06001a03b201f90103000014060404022f01182b04010b15050b011016000603b7010401030d071e0513181818020a08050f000a039c011db7020004000601d30117ebffd9a7ff06000601cd010a9bffefb5db06000c01c70103b3fffabcc906000601c1010285cce38adf06000601bb0176f4ad84f105000501b60137beeaacf905006001b1012601001b01b1011db6010ee10247c3ff8bf7fd0ae5279309860ea799b5cb9906c0aebba29704e2b391eeb30295ba93e0dd01a6bcbf86eb5799cbd8f527d1b9d6fb17e48980fd07f6d8aaff07cfe9de8d02c5a39faf02b0be9cd501c39592e958000501f2018786a31dc982ed11df81db08d9c6a7049cdbeb02afd8ff6c92af659dd520b9e51e938313bca326000701f201f9cf02000501f20135f91e89200ae507001a03a301db010400000a0d0316022b02021906140a020802011016000a09e3010601dd011893e3c298d506000601d7010aad868a8ac906000c01d10103b9d7ae83c306000601cb010289819bcef506000601c50178bade80fb05000501c001389bb4b3d305001401bb01079daed2d50500050389014c01b1012801001b01b1011cb7010e9f0248bbaac6c9ff0af727a509860ebf88c1a8b306cb9b9286dd04eaadc0b89102998986829f01a8d29d9af958ab899aa72893ca80a9188bdfccff0883f599d507dcc5e1af02c9c1f5e502b4ba9bc701c5dae0a3799df6bf41f3cae11dfaadcf11fccec908e8888d04a3e1f902b3d3d56dc6e566c6c720eff71e938313dce10183000602910102fec503000502910136d31e89200af70700190291010e9b010300000007000602960118a9f0a790930ecca9e4a3a50ab6c2b5abbf12000c02840103bcebbcb99506000601fe01028af3d7bbf306000601f80179a8f99b9d05000501f30138ceebe28505001401ee0107a3fda69306d0d1bdb90a000a01e401029af0bf9305000501df0101bab2d4b701a9dd8ca5018e9dbaef018591f395799df6bf5ac1a5bb54dcec994d9385cb42aff0e73e90f1bd38c9d9b72fb4bea52cb0d18728b4d2953c003501ab01350b8103001a039701f5010dfb0248fdd0f5b0b90b8127af098606d19ed0becb04eee3a1b6b7029b8a9aea9901a9ecc3a68f58fbf2bed128b8a8b3df18a1e585b9088ba1d79307e3ce9c8902cbefb48302b6d4b7b101c78fd2b5799df6bf42aff0e71e95e1e9128d87bf08f0909b04a7d78f02b5ed936eab8367a4b1218e811e938313eee77c000701ec0181a302000601ec01851e891f0b8106001a039701fa01030000161c0e092a0213032d0206030c1200090388011b9f020004000601d80118c8e8ce849d0edef1fbcfab0ac3e3d8a6b112000c01c60103c1a19db7bb06000601c001028dc791d4bd06000601ba017ac39fa6b305000501b5013996ecbccb05001401b00107ad9ece9d05004c01ab012701001b01ab011b9e010dd30249dab9ea8cd70b8f27bd098606d9d6db8ce504f4fba99ab9029df29eaef701abc4c5b5e159ed85f1bf28ebdfe29118c0d387d70895c6ad9d07edc0bb8702cf95bead02b9dfc4df01c98cf29b799df6bf4384a6891ebc91a712a48ab108fbb59504ad94e102b8f79d6fb7ad68a7df21b88f1e93831488890c8c950683e703858d01d2bf6ea137cb1e891f0b8f0a8309b10983038101e701a5694d372321150f0b07050301130dcf010401af00190101000100
      (by decide) ⟨681, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_15Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1283,1,true⟩],1299,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_15Block6 (.nil))
      19 2169 0x23ad020004000601dd0116bb99b1ec8f06000601d70109d09d95aeab06000c01d101039adf878fb906000701cb01f6b984a2ef05000601c5017082d3b2e105000501c00134a3afb9e905001401bb0106dcc5ba8f05000503a8014c01b101280a9503001a03e001ac0111db0243b1cc95c4ad0a9526c309860dbd8f9df489069092c7e3a704bf8589fc830285b0eda18d019cea8eadbb529381b6a525abc6bbcb16b3ddbdad07bbf4bf8f0797a688bd02b2b7adbf029eecbe8501b7ee81d957000503e001a4d5f31bede19d10dbbaab089985b703fdb2bb029e8d8f65f0bf5faf851ec9951e938312abf326000702af01e3df02000602af01e91c93200a9506001a03e001d6010400000103301d750317140401020a020305010116000b11db012395020004000602950116bfcf92eab5060006028f0109d28fd19ba906000c028901039baff0b3e3060007028301f6e9c3b8d505000601fd017098d8eb9b05000501f80134add48ff305001401f30106ddeee4b5050005078d010a01e90105078d010501e40101acafe0f1050006078d0183c3ecf97b8fe9e3799df6bf53d9dccd4eacfdbf4d9385cb3db0ddc139bacafb38c9d9b72bebf9d32985a3a128b4d29530003501b1013501001b01b10123940111cb0243beedb8bf9f0a9726c509860dbfe2d88cd30691acedeebd04bff69daef10285e4a4cfbf019d88fcafd952a396bdc725b2f2f98916b891e29f07bdb0cbb50798dafacf02b2f3d3c5029fa4f6e701b89298c358000501fe01b0ddc11bf39eef10dedfa9089ad3ed03fe96d9029ec5b56684c55fc1e71ecf971e938312afc126000701fe01e4a502000501fe0132f31c93200a9707001a03af01ca01040000160604250b02310f2e01050402120007140106060f081c1504260a0c070518010e0f000e0deb010601d30116c8bad4e78106000601cd0109d5f4c8f5a506000c01c701039cd1c2fcb706000701c101f7cac1e4a105000601bb0170c4e3dc8f05000501b60134c29dbc8705006001b1012601001b01b10122e50111bd0243d9affeb5830a9b26c909860dc589ccbde70693e1ba84e904c1d8c494cd0286cb93aca3019dc6d8b49552c3c0cc8b25c1cbf48516c0faac8307c0a8e481079bc4def302b3ec9fd102a095e8ab01b8dac697799df6bf3dc8ecdd1bfe9a9310e5a9a5089df0d903ffdf95029fb68166acd15fe7ab1edb9b1e938312b6dd01830007029901e5b1020006029901871c93200a9b06001902990111b201030000140501044403010e06020b0f240804011017000a06ec01e1020003000602810116e2fd9adce506000601fb0109e1a3b0839906000c01f50103a0b6bad6b306000701ef01f9edbce78505000601e90171c984aeeb05000501e40134fff9c0c305001401df0106e8b9b6e505000503b0010a01d501029af0bf9305000501d00101aebed7e101a9dd8ca5018592cae97cd1acb3799df6bf54dda3fd4fa890cf4d9385cb23003901b101300aa703001a038c01e00110f10244a8f7d096af0aa726d509860dd4fea9d1a3069aff9ec7ed04c6ffb8c5e10288ffdfc2cf019effecc1c953a4bef7d725edd6e4f916dbb489af07c991ade507a4828bdf02b6d683f502a2e8bcf701bab3cf9357000501db01919ab11c9f8bff10f9879908a7c79d0484b8c902a287e567a4f560d7f71effa71e938312ccb126000701db01e8d502000601db01c31c93200aa706001a038c01f00104000021cb020009000601dd0116e7b2fbdb8b06000601d70109e395ebf09706000c01d10103a187a3fadd06000701cb01fa9dfbfceb05000601c50171df89e7a505000501c001358a9e96cd05001401bb0106e9e2e18b06d0d1bdb90a004c01b101280aa903001a03b201ca0110e90244b698f391a10aa926d709860dd7d1e3e9ed069c99c4d38304c7f0cbf8cf0289b396f181019f9edac3e753b4d3fef925f583a2b716dfe8aea107cacdba8b07a5b6fdf102b792a9fb02a3a0f5d901bad7e5fd5700050281019da1ff1ca4c9d110fcac9708a995d304859ce702a2c08b67b8fb60ead91f85a91e938312cfff260007028101e99b020006028101cd1c93200aa906001a03b201e5010400001a010401250e012c042f011301050e14000603cc01050319011503261609020f1d0104011010000b03e401218d020004000601d30116f4d49ed5fd06000601cd0109e8ed9fb79106000c01c70103a2f9dfe7db06000701c101fbafb9be9d05000601bb0172a19a90d305000501b60135a98c98eb05006001b1012601001b01b101218c0110d10244ddfcdc81f70aaf26dd09860ddfcc92b3cb069fe8b6f4c504cac4869199028acdbcfc97019ffba4cac153e59394df268b88daf116ed859cf707cf81defd07a9d5d4a702b8c79c8d02a4ca9fff01bbc4aabb799df6bf3ec1b8e91cb582c711869b9108ae80f50487c9c102a3e8fd67f58d61a2ff1f97af1e938312dae90183000702b201eaed01d2bf679b33eb1c93200aaf0e001902b20110c6010400000b021a15020113057501012f02020a01070512000000082d0102027209100203270512030701102d000730011a110716020e050401170104140213041011000518010218150201010d0802025a1b03260a1404011213000e038a010601d30117bfe68fb98306000601cd010a898798f3ef06000c01c70103add7ddd1a506000601c1010281e7ebb0e306000601bb017597f6d0ad05000501b60136d7fbd09505006001b1012601001b01b1011ed3010fb50246bfb2aeab890ad126ff09860e8cd6efd5b506b4a7beb2bb04d9c7cff1e70291b7ea90e901a487f2f0bf55f7f990a12787fcf08f17b7fe908907e7ffb08307c1d8e8d902c0c8a2f302ac89e58101c0abaec5799df6bf408eba971d929ab911be8fef08c9b68b0494f1bf02aba6836ac9f363e2811ffdd11e93831398970c8c950683e702f49301d2bf6ea135951c93200ad10a8309b10983038101e701a5694d372321150f0b07050301130fa9010301b500190101000100
      (by decide) ⟨649, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1201component_15Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1283,2,true⟩],1877,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 180 0x119102000506018f0201000011810700050601f10100050601e90100051b01e1021f20150443050c01020a0a0510df0203000010cb1600050601c90100052001b7026b0603041818040f051105021811070d0a02120502000010b31b000506019b01000506019501000506018b0100050601850201000010810700050601ff0100050601fb0100050601f3020100000fed02020102030c00050101010c545d020101185c030214050feb02031100430101000100
      (by decide) ⟨938, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_15Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1283,2,true⟩],1725,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_15Block8 (.nil))
      36 280 0x12fd0200056e01ed0215011422181001051a14040f09010e0512eb1400051901e102060d351818210e0102080c0101010e0512df1400051b01d702141c181404110106090f120501041401100512d51600051b01cb020c280e0a041418100719020c02060201100512c90203000012ab1c00051801a1020615221814260d0e0b010a05020000129913000506010501820112830200053701f3021a0603010414140418180c240409040403011400065601df022d01200e06110501310313030c0511dd1200052501d30100050601bb0100053901a7020d09041107090d0218320a0705010e0511a502030000119f0212030105050c082e02171009080f010c010c1205020000119902010000119702013c00470101000100
      (by decide) ⟨862, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_15Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1283,2,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_15Block9 (.nil))
      35 339 0x15c502741314010c18110403300d0209010e0515c11500051901b9020e0414024b0405100325010506010e0515b51400052101a70201000015a102090209160616021818290702120103011005159f1c00051b019702021404110204013015031d0703030601100515150005018a011585021e04280901101f0d0c1701020b0c11000501a80115810264300c041c480703020d0a0514ff02120435092102051602110205020a01040701120504000014ef2b00050601d50100054501a3020807280111050762121e160216030e0514a1020c021a380f150c0f090d0b010c05149f020500001495020706120a1c7e041a18190a05149302030000148b0201000014874600050601cf0100050601c70100050601c30100051c01ad0208061d060d0104682301300d09030e050200001395020100001391020c13102a0202031810080e0201080e05138f02033200430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_15Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1283,2,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_15Block10 (.nil))
      36 228 0x19a302071c04181818120618080501030302031005199d0203000018f30226040204180e0a1818131b02020a01040701300005018c0118eb0200050601d90100050601cf010005060105540118a30200050601f10100050601c102010000170600064201f70100053601e1020711131a0311070c0b0118030b020108100516dd1600051501d30212430f110401321602010a0516d10203000016bd1600050601a30201000016950271020419130401170111070b0d0f090d0408120502000015fd0201000015ef021a0a0f093010060c0e16040c0a010e0515ed02033c00450101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_15Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1283,2,true⟩],1307,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_15Block11 (.nil))
      36 2264 0xa9b26c9098602f880bbec8e8f01e1cd8aa7a2894b99d8e2b68348a982839ad9188dd68188f316c8bad4e7810ebbb3cdb8c533000701cb01e99199e8970298c2808cb901a8a7ccedef52c3c0cc8b2889b6efbf16c0faac830881f1aff307c0a8e48102b3ec9fd12f000601cb01b8dac6977bc09ab73dc8ecdd1bfe9a9310e5a9a508d194e303ffdf9502adb49b66acd164bc891edb9b1e938312b6dd2f000701cb01e5b102000601cb01871c93260a9b06001901cb0122f102000601cb01a726d5098601e3d69af9f28d4bf288fdfbaf48fe80fbd99d18aa80a99ddf16e2fd9adce50eccb3b2abb92a000701cb01eee6bbb993029b8bd599fd01a9edb38fcb53a4bef7d728b8c383db16dbb489af088ba780df07c991ade502b6d683f52f000701cb01b3cf937cd1acb33e919ab11c9f8bff10f9879913000501cb0184b8c903000501cb01a4f564bc891effa71e938312ccb10e000701cb01e8d502000601cb01c31c93250aa706001a01cb01eb01000601cb01a926d7098601e482b387d4e34c80e6ad9ca1498c968fe3d318aedcdacbf116e7b2fbdb8b0ecf9e8393f72a000701cb01efdfabdbfd029bc2ce86f301aa8eaeeac553b4d3fef928c0afdcb516dfe8aea1088ceff8f107cacdba8b02b792a9fb2f000601cb01bad7e5fd7ce9c4dd3e9da1ff1ca4c9d110fcac9714000501cb01859ce703000501cb01b8fb64bc891f85a91e938312cfff0e000701cb01e99b02000601cb01cd1c93250aa906001a01cb01d501000601cb01af26dd098601e586fbb0fce54cacfebafef749b6d5cc82f518bcf1eed6a716f4d49ed5fd0ed7ddf5cdb12a000601cb0104f2c9fcc4bb029ce7b8cdd501aaf1a1fbb353e59394df28d7f5e6c316ed859cf70891cae1a707cf81defd02b8c79c8d30000601cb01bbc4aabb7db28ddb3ec1b8e91cb582c711869b9114000501cb0187c9c102adb49b67f58d64bc891f97af1e938312dae916000701cb01eaed01d2bf679b33eb1c93250aaf0e001901cb01219702000601cb01d126ff098601eaf6959b8a9b4ea7b1deae894ba7bda1b48b198d94b5e6d917bfe68fb9830f87f2d3bdcf2a000701cb0182d0f194c502a48dbf89ab01afa1d985cd55f7f990a129ddadcabd17b7fe908908aca2dbd907e7ffb08302c0c8a2f32f000601cb01c0abaec504000501cb018eba971d929ab911be8fef0b000501cb0194f1bf02adb49b6ac9f364bc891ffdd11e938313989716000701cb01f49302000601cb01951c93250ad106001a01cb01dd01000604e501d72785098601ebfaddc4b29d4ed3c9ec90df4bd1fcddd3ad199ba9c9f18f17cd87b2b3f50f90b2c5f7892a000701ce0185bbc1fd8302a5b2a9d08d01b084cc96bb56a8b8a68729f4f3d4cb17c59afedf08b0fdc48f07ecb3d4f502c1fd958502ae98d78901c197f38339000501ce01b2d1811da2d3af11c7fee908d194e304979e9902adb49b6b868564bc89208fd71e938313a38126000701ce01f5e502000601ce01b31c93250ad706001901ce011eab010100001dfd02000add278b098601ecffa5edda9f4effe1f9f3b54bfcbc99f2cf19a9beddfbc517daa8d5aee70f98f2b8b0c335000701cb0188a692e5c102a6d79496ef01b0e7bfa7a956d8f7bbed2a8cb9ded917d2b7edb508b5d8acc507f0e7f9e702c3b2879702aedcb9cd01c284b7c1799df6bf40d6e7eb1db38ca511d1ede308d38ccf0499caf302adf7e76bc29764d2cd20a1dd1e938313adeb64000701cc01f7b702000601cc01d11c93250add06001a01cc01fc01020000000ae52793098601eeb086a4e4f74fbad7b6f6fd4cb590ea9ca719bcb0a3b48d17ebffd9a7ff0fa49cfbd2bb31000701cc018c89d3f0e902a8b2f7cac701b1ebae93915799cbd8f52aabecc1c117e48980fd08bbfc8d8d07f6d8aaff02c5a39faf02b0be9cd501c39592e939000601cc018786a31dc982ed11df81db08d9c6a7049cdbeb02afd8ff6c92af659dd520b9e51e938313bca326000701cc01f9cf02000501cc0135f91e89250ae507001901cc011d01000601cc010af727a5098601f1bddfa0dcfd50bf9fe09eff4db4cf9efa8d19e6efdfd3af1893e3c298d50fbddcd2fee92b000701cc0194c9c6aaa302aca1b79eed01b49487c5db58ab899aa72af2bedfeb188bdfccff08ca8cc6af0883f599d502c9c1f5e502b4ba9bc701c5dae0a339000501cc0141f3cae11dfaadcf11fccec908e8888d04a3e1f902b3d3d56dc6e566c6c720eff71e938313dce127000601cc0102fec503000501cc0136d31e89250af707001901cc011cbf01010000000b8127af098601f39ad7e5caab5188f2ccc3b94dfbb983ae9b19febdd6ba8918a9f0a790930fcbf1e7899f32000702940199a5f7d8b502aeb493bfbb01b5b8f28cbd58fbf2bed12b99de9bad18a1e585b908d1f99f89088ba1d79302cbefb48302b6d4b7b101c78fd2b539000502940142aff0e71e95e1e9128d87bf08f0909b04a7d78f02b5ed936eab8367a4b1218e811e938313eee727000702940181a3020006029401851e89250b8106001a029401fd010100001ba502140718181102031a020f05030c051ba3020300001b8d02112001181102290e070906010c051b8b02141017010c0c15031719110908030104060112051b87020500001b8302000b9527c3098601f6d4c8efa587529c98a58cad4f898ccc96b71aadd9c487bd18d689f0ff8f0fe89c8f9e8b09bf96fad9bd05a2dedab4d902b2d9cc80d701b882c79a815a9dc587a52be89d92b118cdeff6ad08e1d2d0bd0899fad28f02d0cab0bf02bb88ef8501c9f9b6d90181c1b7cd43a8bcf31eccca9d12adf9ab0980a0b704afc1bb02baa08f6ff3bf68e08521ca951e93831492f30c8c950683e70386df01d2bf6ea137e91e89250b950a8309b10983038101e701a5694d372321150f0b07050301131b82010200001aeb020608050401172e013105141206010e051ae9020300001ac902b4000506019d020100001a87027f2912061503151a01050f0202010e051a830212021701182d030e04051b0a010104050101120504000019fd02130106111f12061305110401010124020a01120519fb0213010402180f041d140313021c0d01030701120519f70205000019df02016a00450101000100
      (by decide) ⟨653, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_15Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,2,true⟩,⟨1283,1,true⟩],1877,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 195 0x119102000506018f0201000011810700050601f10100050601e90100051d01e302010a1a113106290b050d01020c0510df1200053b01cb0100050601c90100053501b70214080c0c1c1406290d0c02070f010e0502000010b502081010230106060804060f1a250d0e0510b302030000109b30000506019501000506018d0100050601850201000010810700050601ff0100050601fb0100050601f3020100000fed020701010404030b0a1b11077813042404010912050feb02032000430101000100
      (by decide) ⟨938, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_15Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,2,true⟩,⟨1283,1,true⟩],1725,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_15Block13 (.nil))
      36 281 0x12fd0200056801ed020f1c013018180a090706080503010e0512eb1400051701e1020155170201010a26030d07020c0512df1200051701d7020512081c130517010a0c1a190c0512d51200051b01cb02170c1b0a181105012907010307070701100512c90203000012ab1c00051a01a102011228300e020701060701010c05020000129b15000506010501860112830200053d01f302190201041812040216080b040318210304010404141700055801df021605010b0c0118070d1c1815080b0306100511dd1600052701d30100050601bb0100053701a7020a010314041c1417190b040903110401100511a502030000119f020b0c42010501240c0304020b03020e05020000119902010000119702013a00470101000100
      (by decide) ⟨862, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_15Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,2,true⟩,⟨1283,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_15Block14 (.nil))
      35 377 0x15c5021103200a021f3517010405100c0515c11300051b01b90205060d24041411060116020b0c0a0f01100515b51600051f01a90201000015a3021305011f291301040f071a050c080e05159f1a00051d0197020b080a131602010c0c11060118180901070812051517000501b4011587023a021d051a100305183011080c051585020d21040a0d011305120517021a070f2300062b0115810207180b08310f0c141203020302020e0514ff0212020a020a0e2f1915031b0608010601100504000014f102173a08080e0101300d0c0a0514ef3c00054b01d70100054b01a3020b030e0a4c0c0817030610010c0514a102060d01040204142c1209012f0a0107081005149f0205000014950241060f220a0a040d0703013016030e05149302030000148b0201000014874c00050601cf0100050601c70100050601c30100051c01ad02101c120a080c15330207030804010e0502000013950201000013910215032e05070c021c232104010c05138f02033000430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1201component_15Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,2,true⟩,⟨1283,1,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_15Block15 (.nil))
      36 259 0x19a3020e0c020d27200902011206160202070d02011205199d0203000018f5020f030218043e0402180c1c0107010e0518f30205010612022d120b3202070601090e0504000018eb4800050601d90100050601cf010005060105520118a50200050601f10100050601c102010000170600064001f70100053401e1021406014106010414120f07090c0516dd1200051701d3020226020a023018081002090e0c0516d10203000016bf1800050601a302010000169702120d0f0634060b0601181e0c0401010110051695021202240c0c0810072504170102070f01100504000015fd0201000015f1021f01263305020b09031c12040c0515ed02034d00450101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_15Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,2,true⟩,⟨1283,1,true⟩],1307,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_15Block16 (.nil))
      36 3376 0xa9b26c9098602dffcb99be2f501d397bbf7889346b2bed2adb143d9affeb58316c8bad4e781158fecd7fbbb0dc589ccbde70986e5b7fe8704c1d8c494cd0286cb93aca3019dc6d8b49552c3c0cc8b25c1cbf48516c0faac8307c0a8e481079bc4def302b3ec9fd102a095e8ab01b8dac697799df6bf3dc8ecdd1bfe9a9310e5a9a5089df0d903ffdf95029fb68166acd15fe7ab1edb9b1e938312b6dd019e000701d201e5b102000601d201871c93260a9b06001901d20122f302000601d201a726d5098602e39a8ba993a901d58fd3cbf1ff47859beed0d544a8f7d096af16e2fd9adce515a8d6a3d8c70dd4fea9d1a30991b7a1cac304c6ffb8c5e10288ffdfc2cf019effecc1c953a4bef7d725edd6e4f916dbb489af07c991ade507a4828bdf02b6d683f502a2e8bcf701bab3cf9371000501d201919ab11c9f8bff10f9879908a7c79d0484b8c902a287e567a4f560d7f71effa71e938312ccb126000701d201e8d502000601d201c31c93260aa706001a01d201ed01000606ce01a926d7098602e3df83d6868701d5b9829a83d1479380de819b44b698f391a116e7b2fbdb8b15ace7f0a8890dd7d1e3e9ed09939a9deccd04c7f0cbf8cf0289b396f181019f9edac3e753b4d3fef925f583a2b716dfe8aea107cacdba8b07a5b6fdf102b792a9fb02a3a0f5d901bad7e5fd71000501d5019da1ff1ca4c9d110fcac9708a995d304859ce702a2c08b67b8fb60ead91f85a91e938312cfff26000701d501e99b02000601d501cd1c93260aa906001a01d501d701010000219902000aaf26dd098602e5adecdcdea101d6b58e84b8c747bcafac92ed44ddfcdc81f716f4d49ed5fd15b99cd696cf0ddfcc92b3cb0998c392d2eb04cac4869199028acdbcfc97019ffba4cac153e59394df268b88daf116ed859cf707cf81defd07a9d5d4a702b8c79c8d02a4ca9fff01bbc4aabb799df6bf3ec1b8e91cb582c711869b9108ae80f50487c9c102a3e8fd67f58d61a2ff1f97af1e938312dae901a6000701d501eaed01d2bf679b33eb1c93260aaf0e001901d5012198010200001edf02000ad126ff098602eec1ead7fcdf01dbf4a6b4e4b949a6e291cc9346bfb2aeab8917bfe68fb98315ffc7ecdeb10e8cd6efd5b509b6d5d3969504d9c7cff1e70291b7ea90e901a487f2f0bf55f7f990a12787fcf08f17b7fe908907e7ffb08307c1d8e8d902c0c8a2f302ac89e58101c0abaec57c000501d2018eba971d929ab911be8fef08c9b68b0494f1bf02aba6836ac9f363e2811ffdd11e938313989726000701d201f49302000601d201951c93260ad106001a01d201de0100050b95010ad72785098602f090d3ded4f901dcf0b29f99af49d090dfdde546e796979bdf17cd87b2b3f5168bfcd2ccf70e94d19e9f9309bbfec7fcb304dc9b8a8ab10292d2909bff01a4e4bcf79956a8b8a687279e82a8c917c59afedf07ecb3d4f507c5f7bf8f02c1fd958502adb38fa701c197f383799df6bf40b2d1811da2d3af11c7fee908cea1ad04979e9902accef56b8685649aa7208fd71e938313a381019d000701cc01f5e502000601cc01b31c93260ad706001901cc011ead0200050b90010add278b098601ddecbe89cea549f9bfadefb7478efa808cb517daa8d5aee71698b1b8bbbd0e9ccbcce8f109c1a7bce2d104deeec4a2fb0293ecb6a79501a5c186fdf356d8f7bbed27b487e18317d2b7edb507f0e7f9e707ca9695c502c3b2879702aedcb9cd01c284b7c10181debda140d6e7eb1db38ca511d1ede3099ed7fd0180000501cf01adf7e76bc29764d2cd20a1dd1e938313adeb12000701cf01f7b702000601cf01d11c93250add06001a01cf01fd010100001dc102000ae52793098601df91f8c294ed4ab0d2ebb1cf47c3ff8bf7fd17ebffd9a7ff16a8f7eaf9c50ea799b5cb9909c8b3adeaf904e2b391eeb30295ba93e0dd01a6bcbf86eb5799cbd8f527d1b9d6fb17e48980fd07f6d8aaff07cfe9de8d02c5a39faf02b0be9cd501c39592e90182bf9ec9418786a31dc982ed11df81db09a5ca850189000501ca01afd8ff6c92af659dd520b9e51e938313bca312000701ca01f9cf02000501ca0135f91e89250ae507001901ca011d01000501ca011cc102000af727a5098601e2869c81b3cf4bacded5e6c548bbaac6c9ff1893e3c298d516ce969cc5970ebf88c1a8b32f000701ca01c2eaec8deb02998986829f019deecc83e311000601ca0193ca80a904000601ca0183f599d504000601ca01c9c1f5e504000601ca018498f9c341f3cae11dfaadcf11fccec909b58ad714000501ca01b3d3d56dc6e566c6c720eff71e938313dce112000601ca0102fec503000501ca0136d31e89240af707001901ca011cc002000501ca01ff02000b8127af098601e3d585888be94bf1d782d9a348fdd0f5b0b918a9f0a7909316e2ee9bd2e10ecca9e4a3a52e000701ca01c6fcb8ddad029b8a9aea990b000c01ca01b8a8b3df04000601ca018ba1d79304000601ca01cbefb48304000601ca018591f39542aff0e71e95e1e9128d87bf09bdd9a114000501ca01b5ed936eab8367a4b1218e811e938313eee712000701ca0181a302000601ca01851e89240b8106001a01ca01fe01000501ca01a702000b8f27bd098601e5f6cbab87a74cd2998ead8d49dab9ea8cd718c8e8ce849d16ffe9b3ffaf0edef1fbcfab2e000701ca01cce1f0e6a3029df29eaef70b000c01ca01ebdfe29104000601ca0195c6ad9d04000601ca01cf95bead04000701ca01bb9dbb4384a6891ebc91a712a48ab109c9e0ef13000501ca01b8f79d6fb7ad68a7df21b88f1e938314888912000701ca01858d02000601ca01cb1e89240b8f06001a01ca01a6010200001b8f02000b9327c1098601e6c9a8c7aacb4cede2ed8e9949f4fcb082bb18d1d49080e917888ccd9eb30ee498f080bf08f1c1e4e58f04ceb5dc9fd7029ed98d8bdb46000b01cd0128fab8dd8d05000601cd0198bec5e904000701cd018e8ab903000601cd0186ebce8f439cb5a51ec78ccb12aad4ad09cd99f314000501cd01b9e7e96fdfb968cda321c4931e9383148fa512000801cd019901000601cd01df1e89240b9306001a01cd018e01000608b0019527c3098601e6f2d795bc9d4cfbc7dcbedf4a829dd2fdad45a4dacdc9df18d689f0ff8f178c9e99edf50ee6ecaa998906dda5cdaea736000801cd018cc4ba8d04000c01cd0181e59acb04000601cd0199fad28f06d0d1bdb902d0cab0bf0288e6a7e1018783e6b943a8bcf31eccca9d12adf9ab09cef6b528000501cd01baa08f6ff3bf68e08521ca951e93831492f312000701cd0186df02000601cd01e91e89250b9506001901cd011b8302000601cd019927c7098601e7c5b4b1dfc14d9791bb9feb4a9ce098f39145bdc499a6eb18def5b2fbdb1794c1b38cf90eec939eca9d06dfda99c4d336000701cd019ff3b396f105000c01cd0190be95c704000601cd019cf2eadb04000601cd01d1c2fccb04000601cd0190d3c7d704000901cd01b4c3a709d2afb907000501cd01bb90db709bcb6985c921d6991e9383149a8f12000701cd0187eb02000501cd0137fd1e89250b9907001a01cd01eb01000506e3010b9f27cd098601e8c1c09c94b74dc0c089b1bd4ac4c481e3e745e2e2caf2bd18ec96d5f6cd17a0f698fbbf0ef48dcd93fb06e3a98be69537000701d001a18dd9a28705000c01d001a6c3ce8104000601d001a1a78fcd04000601d001d2f7eedd04000601d00191a18af104000901d001beb2a109d7c4ff07000501d001bcb9cd70d7dd69bdef21e89f1e938314a4f912000701d00189bd02000601d0019b1e89250b9f06001a01d001c9010100001a9f02000ba727d5098601e9e6fad4daff4df7d3c6f3d54af9c98dcfaf4694b5e2acd518fdedd9efe517b1bccbb9c70efedbb5f6a306e892a492ed40000701f901a2dbb6dbcf05000c01f901c3f5c3f904000601f901a797c0e504000601f901d4e986f504000701f90188b9e903000901f901cbc69909deb78707000501f901be9ae571a7f56a88f72280a71e938314b3b112000701f9018bd502000601f901c31e89250ba706001901f9011a9e010200001a89020c09270d18121f150c0d02010c051a830213010202180105140a23030c26070f01100504000019ff02000bad27db098601eae386bf8ff54ea1829585a74ba1acf6c08546b9d493f8a7198b8efcead717bdf1b1a88d0f86d5e4c08106ebe196b4af6a000701cd01a3f5dce6e505000c01cd01d9fafcb304000601cd01abcbe5d704000601cd01d69df98704000601cd0192d5fd8304000901cd01d5b59309e3cccd07000501cd01bfc3d771e4876ac19d2292ad1e938314be9b12000701cd018da702000601cd01e11e89250bad06001a01cd01fe01020000000bb327e1098601ebdf92a9c4eb4ecab0e396f94bc990dfb0db46def2c5c3f91998b09fe5c917caa69796d30f8ed09389df06efb088d5f10492ebc08d8702a59082f1fb0190e391bddf4beae4cb8129f080b4ed14d7a788e908b0808ac906f2b7d8a302d7d2eb99029af0bf930193a3c09d489bf3c925ea85d712dfa48d09e8e29304e8a1a702c0ecc972a0996af9c322a4b31e938314c9850c8c950683e7038ef901d2bf6ea138ff1e89250bb30a8309b10983038101e701a5694d372321150f0b070503011319df010101d000450101000100
      (by decide) ⟨653, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_15Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,false⟩,⟨1283,1,false⟩],1285,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_15Block7 (.cons rankEight1155Head1201component_15Block12 (.cons rankEight1155Head1201component_15Block17 (.nil))))
      12 2387 0x808b201db8ffe87daa701d0a398b7e9b145b6b2e7f8bb13000612e5010608b80114eacea6afe906000610e00108f6ead9cbad06003512e5015f08b201d301000c08b201dbd4f6b4cd8501d0ccc785fb8345c497d7a98113000614d3010608b80114eedff2ffab06000613800108f8cdd5edb706001714d3017d139c01b901000503a701ed01000908b201dda3dfbba59f01d1c8d2f0aff945edc6a5bad31300061793010608b80114fb94d8edf106000614ca0108fdf6cad3d506005c1793013808b201ec01000c08b201deadd0958adb01d29bb08cd39d468990849bdf43b1cc95c4ad19000608b8011583b7f28cf50dbd8f9df4890981bcc397e904bf8589fc830285b0eda18d019cea8eadbb24000508b20125abc6bbcb05000508b2010508b7010797a688bd05000608b2019eecbe8504000508b201799df6bf04000d08b2019985b703000508b2019e8d8f65f0bf5faf8509003808b201bb010005058b01a30202000808af01def2c8c1fdb901d2c4dedae4ef4696f4f3cca543beedb8bf9f19000608b5011587c9bedcb70dbfe2d88cd309839fbfb9f304bff69daef10285e4a4cfbf019d88fcafd924000508af0125b2f2f98905000508af010508b4010798dafacf05000608af019fa4f6e704000508af01799df6bf04000d08af019ad3ed03000508af019ec5b56684c55fc1e709003808af01a2010203001401010708ce0102f2e9d29dc68501debfb1abaa834a9590b98e8147a9c3cebcf317e396c4e9d120000608ae010ea1f3f68c9706000701d201e0d1a7aedd0294d3c0b89301a5fef3bba511000508c50127c2e4d19505000608ca01f3e0f6d104000508c5010508d4010501d201420ab3012601001c08fc01d1010100000500070aee0102f3b3a589eabf01deebc9b98cd94aa3ede8aef347b7d8e2c7a917e7f2f697e32000060ace010ea4dec6f4d506000701d501e1ca97d1c702958ab9a58901a69fef969f1100050ae50127cad1a9ef0500060aea01f5a9eee30400050ae501050aea010501d5015f0aea01b70101000023eb020800070cb80102f5909dced7ed01dff091e2b4db4ad085f691c947e2989ee6cb17f6888aa2992000060c98010ead9eb9ae8f06000701d201e4b4e8ba850296afa3ebeb01a782e2a78d1100050caf0127e297b3fd0500060cb401fa84d7990400050caf01050cbe010501d201050cc3017ac7a0e504000d0ee101dd9cb10300050daa01b0d99965c8b364bc8909001b0daa012601001c0daa01ea01020000000a9526c3098602f6a3c3a7a0e101e0c8c1fdfa874aedc0d4d3ad47fec2c6fbb717ffc0ecfebd16bb99b1ec8f0eb2f3daff8b38000701d201e6a6c8ffd902979d95c5d701a7c4d9dd81529381b6a527f1f0e5b116b3ddbdad07fd96c7bd07bbf4bf8f02b2b7adbf2f000601d201b7ee81d97af7d1b93da4d5f31bede19d10dbbaab14000501d201fdb2bb02adb49b65f0bf64bc891ec9951e938312abf316000701d201e3df02000601d201e91c93260a9506001a01d201b901000501d2010a9726c5098602f6ed9693c59b01e0f4da8bdcdd4afc9e83f49f488cd7db85ed18849d9eaccf16bfcf92eab50eb5deabe7c909bf96fad9bd04e79fb9a2c30297d48eb2cd01a7e5d5b7fb52a396bdc727f9ddbe8b16b891e29f07fedfbfcf07bdb0cbb502b2f3d3c502ae98d78901b89298c37b8fe9e33db0ddc11bf39eef10dedfa908d194e303fe96d902adb49b6684c564bc891ecf971e938312afc1019d00070a8601e4a502000602b101f31c93260a9706001a0a8601a10101000000000700100bb9011402040204011b2c0210080217010e0a0d0c1200000016000703f201c5020003001202850109c4eeaea0b706000c01ff010396fa8fb5bd06000701f901f49689a08b05000601f3016efeb2e08505000501ee0133e5d3b5ad05001401e90106d4cdbcab0500050791010a01df01050791010501da0101aac2d8ef0500070791018efae779e6bfbd799df6bf52e6ce934dc19ce14d9385cb3cdca89f38ebc8a51f003501b701310a8903001a03c001c40112a30242e284c3e3810a8926b7098616a0d6ebf6ab0dad9ac0e0cd0688f4e3a0a304b9de95caef0282fca18ae1019bb0faa08751b2838ad924ffbbcad71699a3e08107b38bf5ab078ee8dbd102afcdc99b029c99e9b901b694f8dd5d0005028901dca89f1bccefb110c7dcb7088faef303f8d987029bbbab64f89b5ebeb91ea5891e938312969f08a1b10683e702e0bb2f0006028901ad1c93210a8906001a03c001a201040000030304160417042e2b030e0902020e1400051a010c03010201010202180c0705181818150313050114150005090101070081040006039f0124ab020004001201d30109c6e0ea8db506000c01cd010397caf8d9e706000701c701f4c6c8b5f105000601c1016f94b898bf05000501bc0133eff88bb705006001b7012601001b01b70124aa01129d0242efa5e6ddf30a8b26b9098616a58cccf4d10dafedfaf997068a8f89abb904bacfa8fddd0283afd8b993019bcfe8a2a551c29891fb2586e88895169dd884f307b4c881d107909dcde302b089efa1029cd2a29b01b6b98fc7799df6bf3ce8afed1bd2ad8310cb81b50890fda903f9bda5029bf3d1658ca15ed19b1eab8b1e93831299ed08a3830683e702e1810192000602de01b71c93210a8b06001902de0112950104000004011811050218200e15050a020a02011017000a0482011202c90109ccb89dd4af06000c02c3010399bdb4c6e506000702bd01f5d885f7a305000602b7016fd6c8c1ed05000502b201348ee68dd505001402ad0106d9f2e5c306d0d1bdb90a000a02a301029af0bf93050005029e0101abca94a701a9dd8ca50182f6a9df7ac7a0e5799df6bf53a8b1eb4dfee6a94d9385cb3d8cc6d73998dc8d38c9d9b72bd28df528ed8af728b4d2951be2e5f91a97d59319ffcce319dbd79918c1b9e1189fcaf310d4f0af0fccc7d50fb7818f0bf3bdfd0b928ecf0b82dc9d08dd9cb10895e8cb088ac3d105c6fae57b002901b7014201001b01b70123dd0111ef02439789cfcec90a9126bf098616b2adefefc30db7e8a9c2f5068dddfbccfb04bda2e396a70284c9fec4a9019cacb2a8ff51f2d7a7e1259cedc0cf16aaf4f3c907b8fca6c30794bca49902b1bee1b3029dfbccc101b7a5d485799df6bf3d8cc6d71be2e5f910d4f0af0895e8cb03fbe9ff029d9cc365c8b35f89c11ebd911e938312a4d70c8c950683e702e2d301d2bf679b32d51c93210a910a8309b10983038101e701a5694d372321150f0b070503011311ee010301bb000f0101000100
      (by decide) ⟨642, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_15Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1279,1,true⟩],1909,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 1936 0x10eb02000ef92ba3098608fdb5bea3af06caf48380ab02ff91ea8be501e5f18cbaa378b592dbbd36ddfcefb320ebcaf6850af998fcd70ac3c3c09509f1acc8fb03c196c08703a5e498a901c0c0c083738486d153000901da01b7b7e70895adb107000901da0195ab875de0cf2cf9f91e86ff13a1fd0f001301da010ef902001a01da01ea01020000300b080401130517013204080a010e0000000706010101034a6011070907021e10020601122a000b01d6018b2bb5098609889deaf1ed06d2eb9b97e10382dfa3d0cf01e885fbe3c979c69695d7379ff2e6f9219391d7af0b86b0c7e50ad09ab9df36000701d601b3bdf503000701d601a8ace95ad78cb107000901d601cb9d95089f98b307000a01d601def55de0cf2db08b1e86ff13b9970e001401d6018b01001a01d601d301010000300230072b010606090201010c0000001c06100a15011a17011816020c0507011026000a0fcb010f8d2bb709860989b7d3b3bb06d3dc81b6e7038392c6bbe901e8a4ddbdbf79d6a4e3a137a79cad8f2197c49b890b87ec89830ad1cee3d937000601b301c5efcbf304000601b301c2c28e9f5ae38f9708000901b301cdb6d308a0a4a507000901b30196f2f35de0cf2db68d1e86ff13bbe10f001401b3018d01001a01b301d101000902df01bf02000f9d2bc7098609938697c0ab06dae2b3af970386acdd95b901ea9aeb8cef7ad799cff137e1e8debf21bad8b8d90b93c892f30adcf1b3a93a000601ac01c9d0bbe304000701ac019099cf5bc3a5c707000901ac01df82c308a983b507000a01ac0192e35de0cf2de69d1e86ff13d0b10e001401ac019d01001a01ac01be0100060482019f2bc909860994a08081f906dbd399ce9d0386e08080d301eab9cce6e57ae7a89dbb37e992a4d521bf8afcb30b9583d4910adea5dda336000601ad01ca8cc9e104000601ad01c4a9fb855bcfa8ad08000901ad01e19c8108aa8fa707000901ad0198a6e15de0cf2dec9f1e86ff13d2fb0f001201ad01200f9f03001a01ad01bb010100000107008110a302000fb52bdf098606e5abfea3df038b93ff9bf101ed8bffc3f77c98c8f2e938b9dba8c721efb6e5910ba592a1db0aede5aae13e000601a901cfa1e3cb04000601a901c6c5aad75cd3c78f08000801a90110f9b4ab08b6928d08000a01a90182cb5de0cf2eaeb51e86ff13efa90e001401a901b501001a01a901a20100050592019d02000fbb2be5098606e7feb180f1038cade7ddbf01ede8a4d1d97cc8f4dbc738cfd7fb8921fcceb09f0ba9c4e5b50af282a8cf34000601a601d0d68dc504000701a60192cef95cf7cfc107000901a6018080e508b9b5e307000901a6019abec55de0cf2ec0bb1e86ff13f7870f001401a601bb01001a01a6019c01000508e3010fc32bed098606ebc1c9fd89038dfaf38aa701eee3abb9b17d89af91ef38ecfe93e1228e98bf870bafb2eaad0af7d3d0b731000601a001d2c6c5bd04000601a001c7f9d4d15da7dad908000901a00188e6dd08bde5ab07000a01a0018ebd5de0cf2ed8c31e86ff1481af0e001201a0011f0fc303001a01a0019301010000000fc92bf30986038f94dbcbf501efbfd0c7937db9dafacd3982fae6a3229bb08a950bb3e5ae870afbf0cea531000601a301d3faefb704000701a301c6f8f35dcbe38b07000901a3018fb39708c1898107000a01a301cab75de0cf2eeac91e86ff14898d0e001401a301c901001a01a3018d01010000108902000fcd2bf70986038ffba1a2a901effd93faff7dd9f895e13991cdf2cf22a49591c90bb6dcb0c30afed9a29934000601a301d4f38bb304000601a301c8fabbdf5de3e8d708000901a30193e69308c3a0e507000901a3019bf2b35de0cf2ef6cd1e86ff148ea10f001401a301cd01001a01a3018801000501a3018702000fcf2bf909860390aec48dc301f09bf5d4f57dea86e3ab3998f7b8e522a8c7d5a30bb897f1e10b808dcc932e000601a301d5af99b10299ffcdcf01c9949d955defebbd12000501a301d1b5cd1195ffd108c4acd703d4e38b0f000601a30186b15de0cf2efccf1e86ff1490eb0e001401a301cf01001a01a3018601020000108302000fd32bfd098603919589e3f701f0d9b988e17e8aa3febf39a7cac59122b1acdcd70bbb8ef49d0b82f6a087340006019d01d6a7b5ad029a97d39b01c9c7e0815e87f189120005019d01d3cdb1119ab2cd08c6c4bb03d58b870f0006019d01aead5de0cf2f88d31e86ff1495ff0e000d019d01f531fb1dfd1e0fd3080019019d011082020005019d01fb02000fdb2c85098601f1d4bff0b97ecadeb4e739c4f0dde922c2f6ebbf0bc0fcf9950b88c7c7ef280006019701d897eda5029ba7f4e301caaee5d95eb7fca1120005019701e0dc8911a398c508caf48303d6faef0f00050197019cfea55de0cf2fa0db1e86ff14a0a70f000c0197016dfd31fb1dfd1d0fdb09001a019701fa010200000ff502000fe12c8b09867efb8a9dc539daedb0ab22d08eb6cd0bc5afbcef0b8ce4c5dd06cdfee8ed03d9cc979f029c948df901cafc89fb5edc84d338b38fc319eac78b11a9e4ff08ce97d903d8aedd0299a1ed019dba9f5de0cf2fb2e11e86ff14a8850c8c950681b302dddd01d1eb6ea731fb1dfd1c0fe109ff09b10983038101e701a5694d372321150f0b07050301130ff40102019a00330101000100
      (by decide) ⟨954, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_15Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1279,1,true⟩],1791,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_15Block19 (.nil))
      31 2208 0x128d02000e892ab309861effe4bb8cc712ccd5f0a19108ba8fe1c99f0699c7a5b5db02e8dacb98b501d8b6ad8ed371aee0e38d33c3e695e31ef5bda6d50aa794b7c709f4d192e509a7a288ab03a6f0b0f7038d8badb901b59df0b36ca680e138dd86bf63000502f801bca4d703000d01af018ccbf754d5932aa9891291cd0c8c950685ef02dddd01d38718000801b2018901001901b201128c020006079e01932abd098612d9f1edf2eb08c090ec91a5069dfba4d0f902eadaf9b0b701d9d095d0a171ffa9e6ff33e8b5f4d11f8bb9f9970aaebdfddd09fbd6e4c709adf0dbe903a99cf6ed038fa5c9a301b69ed7c16cf2fcdb3985af85580005079e01c8cde303000d01c9018dafed5de0cf2ac7931e86ff129ebf0c8c95068a9502dddd01d49d1b000801c9019301001a01c901fb010100000f1206181817310c05060110000908e30111e902000e9f2ac9098612e9e09ea1d708c7abdf9af906a3a08a8b9d02ed8ecab3d301db88dfebe572e081b8bb3494af99d51fa5e98fb30ab7a385910a8490e0a309b5e8d9cd03ac85cae10391f89def01b7b9a0856dcfab8739b5dfd95d000501b901d4bd8103000e01b901a7e15de0cf2aeb9f1e86ff12adfb0c8c95068fa902dddd01d5d11a000801b9019f01001a01b901e8010203000608e20111dd02000ea72ad1098612f4a9e9969f08cc9381a1b106a6e3a387b502eedbd5e0bb01dc83e6d3bd73a0bbeee334b1d5b2ad1fb7b39e9b0abd918a890a89e2888b09bb8e82e503adf682d90393da80f701b8a0a5dd6e8cf4cf39d680915d000501b501dda2f903000d01b5018ef7d95de0cf2b83a71e86ff12b8a30c8c950692e102dddd01d6c91b000801b501a701001a01b501dc01000501b501c502000eb72ae109861389bcfeffaf08d5e1c5aea106ade9d4ffe502f1f5ecba8b01ddf9f4a2ed74a1b0dbb334eca1e3dd1fdac7bbeb0ac8ed93f90a9584d7db09c5d8d59503b1d6f2c903979dc78701b9eeb18d6f8887df3a96c1815c000501b501eeeee903000d01b5019097c95de0cf2bb3b71e86ff12ccf30f000a01b501d8b902000801b501b701001a01b501c40102000011b102000ec52aef0986139bfde28bad08de96a0f9c306b3ffa0d98f02f4dce0a8c101dfd1a098a7759296fab9359fc4cef71ff9a995e10ad38ddccb0a9ef2fdb109cef9fd9f03b4fbd4bb039aa8d4b501bba2db876ff3e8bd5e000801b2010ffea19b04000e01b201a3bb5de0cf2bddc51e86ff12def90e000b01b2018b01000801b201c501001a01b201b001000607aa01cb2af5098613a3f4faa2e308e1e3dabead06b6d1d3b6a102f5f6c8ea8f01e0adc5a68975c2c2e39735b5c1a1b92086c0e0ef0ad7c0a0a50aa38ffb9f09d2f5fc9103b6affeb5039bd1fedb01bbefffa970a1ffd354000901b20184edd503000d01b20191dfb55de0cf2befcb1e86ff12e6d70f000a01b201dae502000801b201cb01001a01b201a701000607aa01cf2af9098613a999dfdd8708e497abc1c906b8b39ff4ad02f6dd8ec0c301e0eb88d9f575e2dffeab35c494ade5208fa5e8a30adab7a2e10aa5f8cf9309d5c8d0dd03b7a89ab1039cc2f09f01bca3c29570c0e4b754000901db0189a0d103000e01db0187b15de0cf2bfbcf1e86ff12ebeb0e000b01db01a101000801db01cf01001a01db01a101010000040103011c0d0195021701180611020e0000002906011033170915031302010c25000b07af01d12afb098613abec92ba9908e5b194839706b9a48693b302f790b1abdd01e189eab3eb75f2eecbf535cbbdf3fb2093d8abfd0adbf2e3ff0aa7acf98d09d6f1fb8303b7e4a8af039cfba98101bcbda3cb70d096e954000901b6018bba8f03000e01b6019baf5de0cf2c81d11e86ff12eeb50e000b01b601bf01000801b601d101001a01b6019f0101000001070081000ed52aff098613b190f7f4bd08e7e4e586b306bb85d2d1bf02f7f6f7829101e1c7ade7d776938be78935da9180a7209cbdb3b10adee9e6bb0aaa95cd8109d9c4cfcf03b8dcc4ab039dec9ac501bcf0e6b770eefbcd5f000901b5018fed8b03000e01b501c3ab5de0cf2c8dd51e86ff12f3c90e000a01b501dbfb02000801b501d501001a01b5019901010000119702000ed72b81098613b3e3aad1cf08e8fecdc88106bbf6b8f0c502f8aa99edab01e1e68fc1cd76a39ab4d335e1bac6bd20a0eff78b0ae0a5a7d90aabc9f6fb09daedf9f503b998d2a9039ea4d3a701bd8ac7ed70feadff5e000901b2019286c90887a6e507000901b20192d7a95de0cf2c93d71e86ff12f6930c8c9512000701b201dc9902000801b201d701001a01b2019601020000000ee12b8b098613c0ffa8a3a908eeffd8908706c0aab88be302faaac885ad01e2fff8839b76f3e3b8c536868aa5ab20b6ecc9cd0ae7ceedef0ab2cfc8dd09e1bccdb303bbc5989f03a0beef9101be8baefb71cba9f95b000901b2019d85ff08889ed907000901b20193bb9f5de0cf2cb1e11e86ff1383850c8dc912000701b201ddaf02000801b201e101001901b20111890200050392010eed2b97098613d0edd8d29508f69acb99db06c5cf9dc68702fcde9988c901e4b8c29edf77d4bb8a8136b283caaf20d19bdfe90af0b3f5a30abb89c4b909e9b4cb9703beadec9303a391c3dd01bfa5f7bf72a7d8a555000901e001aa9ef3088ee68507000a01e001b3935de0cf2cd5ed1e86ff1392c10c97b511000701e001dee302000801e001ed01001a01e001f9010100000612181e11110629090308010304050110000000050e0a2605060c0f0d0104151806060d102a000a01b9010ef32b9d098613d8e4f0e9cb08f9e884dec506c8a1d0a39902fdf881ca9701e594e7acc17884e6f2df36c8809cf120deb3aaf70af4e6b8fd0abfa6c2a709edb0ca8903bfe2968d03a4baee8301bff39be172d5efbb38b38fc319d1b5cd10b0ebad089289db03d4e38b0299a1ed0194ef8d5de0cf2ce7f31e86ff139a9f0c9cab0681b302dddd01dfbd6df531fb1dfd210ef309ff09b10983038101e701a5694d372321150f0b070503011310f1010101af00350101000100
      (by decide) ⟨895, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_15Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1279,1,true⟩],1725,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_15Block20 (.nil))
      21 1502 0x50c88010dc529ef09861de9fcd5eecb11f2e4b3c2ad0891a28092c305fbcc91968f02db8baadbc101d0a0b39da76d8af095b931cae1c3f71de087a8e109f5ad8dcb09c4de80b108faa4ea9f0396f4d5bb02fe8ca3b501aeb280876efcf4b35b000901e401eda2f503000e01e401a4bb5de0cf28dcc508001a01e401c501001901e4011387010100001009010411290a15032f0302080505010101120000000824033701011d1603060b020c29000b01e801cd29f709861dfbccd2dbc311fdadfeb6f5089689a298fb05ff8faa92a702dcd8b688a901d19bba84ff6dcbaacbe131e887dccf1df1d1b7c909fb9b92c309caafa89908ffca93b70398e58db302ffee86bd01af9985df6fbebdeb5a000901e801f6d1fd03000d01e80187f4b35de0cf28f4cd09001a01e801cd01001a01e801f7010100000a170118180e020701041a09090303060b02120000000b0401121e121b01011906081804062a000d03a101d329fd09861e88e8d0ad9d1285a596ceab0899d6dbdde50681e1dcefb902ddf29ec9f701d1f7df92e16dfbd6b4bf31fe84af911dfee982d709ffcdd69d09cecca6870983c692a9039a99b7ad038197b0e301afe6aa816fefd4f55a000801bb010ffdd5a304000e01bb01b0ad5de0cf2986d308001a01bb01d301001a01bb01eb01000508be01e102000dd92a8309861e9684cdfef7128d9caee5e1089da495a2cf0684b48fcccb02df8c878bc501d2d484a0c36eac829d9d32948181d31e8c80cde50a848099f709d2e9a3f50987c2919b039bcde1a70382c0db8901b0b3cea370a0ebff5e000901e60184d8c903000d01e60188eca75de0cf2998d909001a01e601d901001a01e601e0010200000a101c0e0a30090f060c05010204060d10000000010c0d36150201120616020606020a01102a000b01e401df2a8909861ea3a0cbd0d1129593c6fd9708a0f1cee7b9068786c2a9dd02e0a5efcd9301d3b0a9aea56edcae85fb32a9fdd4951e999898f30a88b2ddd109d786a1e3098bbe908d039d828ba10383ea85af01b180f2c570d283895a000901e4018bdbef03000d01e40189a8a15de0cf29aadf09001a01e401df01001a01e401d50101000004020d17062609191814040b03070314000503b501210f18300e09011b1103010f09010e0f000a06b3010df12a9b09861ecaf4c4c5df12acf98fc3b908abd9fbb5f7068efddac19302e3f3a991fd01d5c598d7cb6fedb1c09532ebf3cbdb1ec0defa9d0a95caa8df09e3dd9bad0997b28ce303a19f898f0387e684a101b2e8dfab71e5c8a75b000901d101a0e5e103000d01d1018adc8f5de0cf29e0f109001a01d101f101001a01d101b501010000060412061008480f090606090212000901e50112ab02000df72aa109861ed890c297b912b4f0a7daef08afa7b4fae10691d08d9ea502e58d91d3cb01d6a1bde5ad709ddda8f33381f09e9d1ecdf6c5ab0a99fcecb909e7fa999b099bae8bd503a2d3b38903898faec701b3b683cd7296dfb15f000901e801a7e98703000e01e80198895de0cf29f2f708001a01e801f701001a01e801aa0102000011141c0c080f08011818030f040101011000000014352704021320030306090101020e28000702fe01010700810000000dfb2aa509861ee0f8c0cdf512ba958d959308b1db85fdfd0693b1d9dcb102e5f3d7a9ff01d6df81999970bdfac4873390c3aac91ed6dbccdf0a9cf3eef509eae2ed8f099e80e0a103a3cbcf85038a80a08b01b3e9c6b972b7c48d62000901bb01acc0cb03000e01bb01c0855de0cf29fefb08001a01bb01fb01001a01bb01a30101000012a102000dfd2aa709861ee5acbfe99312bce7bff2a508b2f4eebfcb0694a2bffbb702e6a6fa959901d6fde2f38f70ce8991d13397ecf0df1edb8e90b90a9eafb09309ec979789099faa8ac703a487dd83038ab8d8ed01b483a7ef72c7f6bb38b38fc319d1b5cd10aeecad0887a6e503d4e38b0299a1ed018bd4835de0cf2a84fd1e86ff1284990c8c950681b302dddd01d1eb6df531fb1dfd220dfd09ff09b10983038101e701a5694d372321150f0b070503011312a0010201be00230101000100
      (by decide) ⟨862, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_15Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1279,1,true⟩],1621,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_15Block21 (.nil))
      27 2052 0xcd528ff09861bf39d81f9bb10dede9ae2bd0bfac3a5b48707cdfca3b8b305ca9fb3cbbf02c4d48be89101c2e5d3f1d76684be9d892eb0caeaa71be9f9d9b109a3a8c8bb08f5ebd38108b09aa9cf02fccec6ab02e5b3b8c501d6b8bbc367e6f0a362000501be01d19ae503001001be017ec5ab54d593268bd516edb30c000701be01a1f502000b01be01d501001901be01158d0101040008039301db298509861c80b8ffcb9510e6d5b2f9f30c8098b6d78907d1c9dcfd9d05ccf1e6a8d102c5edf4a9df01c3c1f8ffb966b4ea85e72ec6c7bce91bf791a4bf09a7db8c9508fa88d0ef08b496a8c102fe82f0a502e6dce2eb01d79e888d689887ad60000501d501dfdccb03001101d50181a554d593269ddb16f89d0b000701d501a3bb02000b01d501db01001a01d501fd010100000a13220e1302030512120705070a010210160008038c01e302000ce5298f09861c96bcfbd3ab10f3f1b0cbcd0c89d0fe91b707d7cae7c5a305d1a5e5c3ef02c7eea2c1e101c4dbe1c1876785b389d92eeb979bd71c8d8df78109af84d2ab09818ea2d108bae4fbff0380afb69b02e8f6fed501d8c7b2b368ea839338b38fc31ef7f4f56c001001b8017fe59b54d59326bbe5178aa30c000701b901a68502000a0d9e010ce502001a01b901e20102000001070081000cf929a309861cc2c4f3e3d7118ea9abef8107e3ccfcd5af05da8de3faab02cbeefef1e501c78fb2c4a368a6c591bd2fb4b6d9b31cb9879c8509bdd7ded7098f99c69508c882a2fb038588c28702edabb6a901db9a86ff6a8dfadf65000501ce01a8a5c903001201ce01ad8754d59326f7f917aeaf0b000701ce01ab9902000b01ce01f901001a01ce01af01010000040e0135060c17072702060112070e140008038201a102000cff29a909861ccfe0f1b5b11196a0c486b707e79ab69a9905dce096d7bd02cd88e7b3b301c7ebd7d28568d6f0fa9b2fcab3abf51cc69ee79309c28aa2b10993b6c48308cbfea1ed0386bcec8102eed4e0cf01dbffd3c96abf91e95e000501b801b6e7af03001101b80181e98154d5932789ff17b9990c000701b801acdf02000a01b8010cff02001a01b801a001020000149702000d8329ad09861cd8c8efebed119bc5a9c0db07e9ce879db505dec1e395c902cdefad89e701c8a99b85f168f78e95af2fd986b8a11ccf83eec709c581a4ed09969f97f708ced0f6b90387b587fd02efc5d29301dcc3b1a56adff6c564000501ca01c0bdf303001201ca0190fd54d59327968317c0b50b000701ca01ade302000b01ca018301001a01ca019601020000032106140318181d2c010a10000708f301149302000d8529af09861cdcfcef878b119e97dc9ded07eae7efdf8305dfb2c9b4cf02cea2cff58101c8c7fcdfe769879ce2f92fe0affeb71cd3b6b2a109c6bce68b0997d3c1f108cffaa0df0387f195fb02effe8af501dce5a0936af0a8f338b38fc31fc5a9950fb0ecfb6b000d01b80182a4fb54d593279c8517c4830c000601b80103aea503000b01b8018501001901b801149202000501b801db02000d9d29c709861d91ece5cdf311bdf4bcfbc507f99dd5f2ab05e9fc94a99702d389f1fbb901cbb99196ef6ac8cc85f130b8a2c8bf1d8894ded909d886f4f309a8c7b9a908dfea9ca7038dc2bde302f5a3b48d01aaaee3cf6cb5859b38e4f6c562000501b801beb7cd03000e01b80194e354d59327e49d17efab0b001401b8019d01001a01b801da0102000013d302000da129cb09861d9ad4e484af11c399a2b5e907fbd1a6f5c705ebdde0e7a302d3f0b7d1ed01cbf6d4cadb6ae8e9a18530c6f5d4eb1d90f9e68d09dafdf7af09abb08d9d08e2bcf0f3038ebad9df02f694a5d101aae2a6bb6cd5e9f738f68ce968000501b501c38f9103000e01b501bcdf54d59327f0a117f6c70b001401b501a101001a01b501d201000602ed01a329cd09861d9f88e39fcd11c5ebd592fb07fceb8fb79505eccec786a902d4a3dabd8701cc95b6a4d16af8f7eecf30ce9f9b811d95aca9e709dcb9b8cd09ace4b79708e3e69b99038ef6e7dd02f6ccdeb301aafc87f16ce69ca538fed7fb5e000501b801c5baf303000d01b80184d0dd54d59327f6a317fa950c001401b801a301001a01b801cd0101000013b902000dad29d709861db58cdfa7e311d387d2e4d50882ec99ff9b05f182c6a1c702d6a488d58901cdaf9ee69f6bc9c0f2c130f2eef9ef1daba8fca909e3e2fee309b3ea88f908eab4eed70391a3add302f8e6fa9d01abfceeff6db8988b39a9cfd568000501b501d195dd03000d01b50185b4d354d5932894ad188c9b0c001201b801210dad03001a01b801b801020000000db929e309861dcfc4dacb9711e2f68393c1088a878d88ef05f6a7abdbeb02d8d7d9d8a501cee7e981e36caa98c3fd319ee89ef31dc5d892c509ecc8869709bca484d508f2acecbb03948c81c702fbb9cee901ad97b7c36e9ac69f39dd92c165000501e001df9ca903000e01e001acc75de0cf28b8b908001a01e001b901001a01e0019f0101000015010209091138020312201501010e0000000e240f042a05011824020a010c24000a01bf010dbb29e509861dd3f8d9e6b511e5c8b5f0d3088ba0f5cabd05f79891faf102d98afcc3bf01cf86cadbd96cbaa791c731a691e5891dca8ad69f09ee83c7b509bdd8aecf08f3d696e10394c88fc502fbf287cb01adb198f96eaaf8cd39e5ddd319d1b5cd0fe1c88b0887a6e503d4e38b0299a1ed0186c0c55de0cf28bebb1e86ff1284990c8c950681b302dddd01d1eb6df531fb1dfd220dbb09ff09b10983038101e701a5694d372321150f0b0705030113139b010101b5002d0101000100
      (by decide) ⟨810, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_15Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1279,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_15Block22 (.nil))
      34 2558 0x17b302000bfb28a509861aacf9a5aff50fe7e2b083930ba5c6a2a6e90797f2c4affd05a2cbbad6b103e1ece0e2a302b2d0ec8fff02a18e86ee9501b7fda7a39960afacfa872be6fd94c91aa497f2df08e1b2d0f508b6b8f38f59000601c901e7bdd18504000601c9019a8890b904000901c901cdeae90aa2d6b707000501c901d0d7a177c285709d8b23fcfb1e86ff15cafd12000701c901a2d102000501c9013be71dfd240bfb07001a01c901b2010008038b01000c8728b109861ac7b1a0d3a90ff7d0e0b1ff0bb0f0c4eced079f8db7b9d105a7f0a090d503e5d096f9cf02b584bd939b02a3b08de2c901b9b5f1bedd619084cbc32c92f6b9cd1abec788fb08ea97d8a908bef2eeeb56000601c201eaa6a4f904000701c201a2d8fd03000901c201e1c0ed0aacfdb307000501c201d3a98578b9f96ce39524a1871e86ff15e0d112000701c201a5f502000601c201a31dfd240c8706001901c201178502000504c701f102000c8d28b709861ad4cd9ea5830fffc7f8c9b50bb6c5d68fef07a2daf0febb05aac2d2ede703e7c1f285a502b69ea5d4e901ba9296ccbf61c0b0b4a12ca8f38c8f1acbded48908eeca9c8308c38fecd952000601c601ebdacef304000601c6019beffd9f04000901c601ebabef0ab290f107000501c601d4d1f778f5f36d99a724b38d1e86ff15ebbb12000701c601a7c702000601c601c11dfd230c8d06001a01c601f0010200000107008116e302000c9128bb09861addb59cdbbf1084ecde83d90bbaa98ca79b07a58ec281d705aca49fabf303e8e3848d8902b784ebab9d01bacfda80ab61e0cdcfb52cb7c698bb1ad4c3dbbd08f1c19ebf08c5f8c0cd5c000601bf01ecd2eaef04000701bf01a3c08b03000901bf01f1f39b0ab5c8c507000501bf01d5c2c3799def6dbdb324bf911e86ff15f2d712000701bf01a8d302000601bf01d51dfd230c9106001a01bf01e201020000000c9728c109861aead19aad99108ce3f69b8f0bbffe9dca9d07a8dbfbc6c105aef6d2898503ead4df98df02b89ed3eceb01bbabff8e8d6290f9b8932ccdc2eafd1ae1dba6cb08f5f3e29908ca95bebb55000601c201ee8794e904000601c2019cf0e4ad04000801c20113fbde9d0abadc8308000501c201d6ebb579d9e96df3c524d1971e86ff15fdc112000701c201aaa502000501c2013cf31dfd230c9707001a01c201cd0101000016b302000c9f28c909861afca1979a911097adc18fd70bc7c589f8f507adc39dccf905b2b9eb859d03ed9783a8a702b9ebdf99d301bca785f5e562d1b3eebb2ceae983d51af3a5b5b308fbe1e79108cfe6e6a358000601bc01eff7cce104000601bc019dd7ea8504000901bc0188ecf50ac1cbab07000501bc01d8cccd7aa9e16ebbdd24e99f1e86ff168bf912000701bc01acbd02000601bc019b1dfd230c9f06001a01bc01b201000501bc01a502000ca328cd09861b858995d0cd109cd2a6c9fb0bcba8c090a107aff6eed09505b49bb7c3a902bad2a4f08701bce4c9a9d162f1d189cf2cf9bc90811afc8abce708fed8e9cd08d2cfba974c000601bc01f0efe8dd04000601bc019e8bacf104000901bc018fb4a10ac582ff07000501bc01d9bd997ad1dd6edfe924f5a31e86ff16939512000701bc01adc902000501bc013daf1dfd220ca307001a01bc01050aca01168b02000cab28d509861b96d992bdc510a79bf1bec30bd2efacbef907b4de90d6cd05b7ded0bfc102bc9fb09cef01bddfd091a963b28bbff72d96e2a8d91b8dd4cbcf0984c6eec508d8a0e1ff4d000601bc01f2e0a0d504000701bc019a878703000901bc019cc2f909f99a8907000501bc01db9eb17ba1d56fa881258dab1e86ff16a1cd12000701bc01978b02000b01bc01ab01001901bc01168a02000501bc01ff02000caf28d909861b9fc190f48110acc0d6f8e70bd6d2e2d6a507b791e1d9e905b9c09cfdcd02bd85f5f3a301be9d93c59563d2a8db8b2da5b5b5851b96b9d3830987bdf18108db89b5f306cdfee8ed02f3d8bcd10299ffcdcf0195cab7db4cf4a0e728a4c1f914a38aa509fcb6f50590a4a902dc8efd7bc9d16fcc8d2599af1e86ff16a8e90187000701bd01988f02000b01bd01af01001a01bd01fe01000501bd01d302000cbd28e709861bbead8bb2d310bf81ba84e50be3eee0a7ff07bfc6bda58b05bfd5e8d6f702bfece9e1d901bff4bfbacf64c38efa912dd8d8a09f1bb59bacf90991deb9d308e4f7dbc908a0aaae8702f6fd9ec302e08e8fad01d3a2899b66a293fb64000501bd019793cd03001101bd01d5c354d59325c3bd16c28b0b000701bd019bdd02000b01bd01bd01001a01bd01d20102000015c702000cc128eb09861bc79589e98f10c4a69fbf890be7d296bfab07c1fa8ea8a705c1b7b5958302c0d3afb88d01c0b282eebb64e3ac95a52de7abaccb1bbe80b4ad0994d5bc8f08e7e0afbd08a2fd82d302f7f5babf02e0ff80f101d3e5e6f766c2f8d76a000501e101a0ea9103001001e1017cfdbf54d59325cfc116c9a70c000701e1019ce102000b01e101c101001a01e101c6010200000c12480e0504131a070c01090c000000042d01800b07070e07032a060122000c04dc01c728f109861bd4b187bae910cc9db7d6bf0beda7a7e2ad07c5c7c7ed9105c489e7f29502c1ed97f9db01c18ea7fc9d6593d7fe832dfda7ff8d1bcb97ffbb099987ffe908ebfdadab08a6f981c502f9a9e4b902e2a8ab9701d4cbb3c166f48fe160000501ba01afabf703001101ba01b9b954d59325e1c716d4910b000801ba01a701000b01ba01c701001a01ba01b501000504dc010cc928f309861bd8e586d68710ceefeab3d10bef9982ee8307c6e1b0aedf05c4face919b02c2a0bae4f501c1ad89d69365a3e6cbcd2e84d1c5a31bcfcac395099ac3c18708edb1d7a508a8a2abeb02f9e5f2b702e2e0e3f901d4eda2af6784c28f61000501bd01b4979903001101bd01cdb754d59325e7c916d7df0b000701bd019ee902000b01bd01c901001a01bd01af0101000015a502000ccd28f709861be1cd858cc310d494cfedf50bf2fcb985af07c99581b1fb05c6dc9acfa702c38780bba901c1eacd89ff65c483e6e12e93a4d1cf1bd8afcac9099dbac3c308f09aab9908aaf580b702fade8eb302e3d1d5bd01d5b1808b67a5a6eb6a000501e501bdeddd03001001e5017df5b354d59325f3cd16defb0c000701e5019fed02000b01e501cd01001a01e501a4010200000e01020205110201841210130718020d0a10000000111f110703280419120606130c27000a01c1010cd328fd09861beee982de9d10dc8be885ab0bf8d1caa8b107cce2baf6e505c9aecdacb902c4a0e8fcf701c2c6f297e165f4afcfbf2ea9a1a4911be5c795d709a1ed879d08f4b7a98708aef0ffa902fc92b8ad02e4faffe301d696ccd567d6bdf538b38fc31eccafc30fb0ecfb0887a6e503d4e38b0299a1ed7eb1ad54d5932685d316e9e50c8c950681b303a1b301d1eb6df531fb1dfd220cd309ff09b10983038101e701a5694d372321150f0b07050301131593010101b7003b0101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1201component_15Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1279,1,true⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_15Block23 (.nil))
      21 2912 0xd1d0414042703170318020a09040e000b13af010601ce0119818dc489e30f80d4f5d2d50adbf3c1dfcf06e983d8b19b18000601b60103c9a6c0cac506000601b0010292b0d9f9c306000601aa017cdbfaabcd05006501a5012501001b01a5011a91010d9d024b83a8cc9da90bad27d7098605809ca79bc702a3819dbb8901aecdc4f09f5bbaf3a8c129c9a8e3ef18f8e5a2a908a8a1e0e307ffc08ef902d595afd302c0ae989d01ccd9cfe54c000503b2019deff71f81f8d912cdfbcf0993cdbf04b7919f02bfc3d771b6d36ac19d2292ad1e86ff14be9b2600070280018da7020006028001e11dfd1e0bad0600190280010d88010300000107008119f302000e0006028b01198ea9c1dbbd0f88cc8dea8b0ae1c8d382d106ecd191f68518000601f30103cb989bd69b06000601ed010293c1ddb3dd06000601e7017d9df0a39305000501e2013ab8cdffab05001401dd0107c586c7c905000503c8010a01d3010503c8010501ce0101c181a7f505000603c80192e8dda10189eed3af78edc5eb5db7819557ddd7fb15003901b2012f0bb303001a03c401f2010202170c1d0716030403050405030e054baafcc592b70bb327dd09860582eed9f8d902a49b85fcd701afa9e9fe815beb9f919f29dfa5b6b11985fcedb708acd4a4bd0883dd8ce702d6c9d9cd02c1d7c2c301cdc5e8fb78edc5eb44c1f8a91f92ab8712d7e6d10998b8e104b9bd8102c0ecc971f2cd6af9c322a4b31e86ff14c985018300070292018ef902000502920138ff1dfd1e0bb307001a03c601f9010400000f0e13060611191503180522060102011016000a03c201b7020003000602890119a8e1bcfef10f98babe98f70aecf2f5c8d506f3ec84ffd918000601f10103cefbd1edc706000601eb010295e3e4a89106000601e5017ea1dc929f05000501e0013af691b39705001401db0107ccfec5ad05000506bf010a01d101050fdd010501cc0101c2ccc18901a999aec9019483a5e5018affe5ab78edc5eb5e99afa91c003901b4012e0bbf03001a03a101b6010604090e10160307100e04030402010510054bfaa4b6fcd30bbf27e90986058893bfb2fd02a6ced6fff301b0e2b499c55ccbf6e2db2a8b9edbb519a0ac83d308b5b9abf1088c9788c302d9b2adc102c4aa978f01cf9e9ba778edc5eb458a898d1fb38fe312ebbcd509a28fa504be94c502c3bead72eac16bea8f22c8bf1e86ff14ded90185000701ed01929d02000601ed01bb1dfd1e0bbf06001a039301db01040000150f12361601010e062014010c1200090699011987020004000601d90119bee5b987870fa5d6bbead10af6abbd838306f9ed8fc7df18000601c10103d28ebf818106000601bb010297d5bfb3e706000601b5017f8fcbaee905000501b0013ba9b49eb105001401ab0107d3cd98eb05004d01a6012701001b01a6011986010cc7024cbcb0ab95950bc927f30986058cc7bece9b02a8cf8597f501b1fc9cdb935d9cbfe6cd2aafeebaa319b6a8d69508bce2f28708939cdaa502dbdef3b702c6c4b2f901d0d2c5a1018bf8defd45c6978b1fceb98512fbef8309f7dedd61000501dc01c5d7eb73ceb76cc7f922e6c91e86ff14f0df12000701dc0194fb02000601dc01ed1dfd1e0bc906001a038201c30104000018fd020009000601de0119c399b8a2a50fa8a8eec7e30af89d988ed906fb86f889ad18000601c60103d2df8884f306000601c001029885eb9cc506000601ba017fa5c881ab05000501b5013bb3d4e78305001401b00107d4f6c39105000509a3014d01a601280bcb03001a039201fc010cc1024cc9cca8e6ef0bcb27f50986058db8a4eda102a982a8838f01b29afeb5895dacceb4972ab79880b919badb99ef08be9eb3a50894d1849f02dc9b81b502c6fcebdb01d0f6cdd3018c90f7a745d299f11fd3f4bf12ff92d909f9bac760000501ec01c6909173e2b56cdadb22eccb1e86ff14f4ad12000701ec0195c102000501ec0139f71dfd1e0bcb07001a038c01be01040000081e01120e0a15011a170d080201010110160009039a0118eb020004000601d40119cc81b6d8e10fadcdd482870afc80cea68506fdbac98cc9058f99f1abad03d4809a8cd724000601b0010298e6c2ee8106000601aa017fd1c1a6af05000501a5013bc895f8a705006101a001260bcf03001a039701ea010005039701e484a48aa30bcf27f9098602a9e8edd9c301b2d8c1e8f55dccebcfab2ac5eb8ce519c3c0a1a308c195b5e10897b9d89302dd939db102c7eddd9f01d1bedeb7018cc1a7fb45ea9fbd1fdeebb31385da8509fcf29b54000601f70180dd748ab16d809f22f8cf1e86ff14fbc911000701f70196cd02000601f7018b1dfd1d0bcf06001a039701b5010400001e1503061e061f3505080b010c00000006011b050a18150315010203380e0e24000a0d92010601d40119d0b5b5f3ff0fb0a086df990afdf2a9b1db06fed4b1ce9705908ad7cab303d4d0e390c924000601b001029996eed6df06000601aa017fe7bdf8f105000501a5013bd2b6c0f905006101a001260bd103001a02f501e1010cbd024cf1a0a1dbfd0bd127fb098602aa9c90c4dd01b2f7a3c2eb5ddcfa9cf52acd94d2fb19c7f2e4fd08c2d0f6ff0898ee828d02ddcfabaf02c8a6968101d1e2e6e9018cd9c0a545f6a2a31fe4a6ed1388fddb09fece855a000501d501c7b983749eaf6d938122fed11e86ff14ff9712000701d501979302000601d501951dfd1d0bd106001a02f501b001000502f5010601da0119d99db4aabb0fb5c4ec99bd0b81d5dfc98707818882d1b30591eca488bf03d5f1f598ad24000601b6010299f7c6a89b06000601b001018093b79df506000501aa013be6f7d29d05001401a50107dbc596cf05004d01a001270bd503001a02f001cf010cab024d8bd89cffb10bd527ff098602ab82d69b9101b3b4e6f6d75dfd97b8892adbe7dfa719d0d7ecb108c5c7f9bb089bd6d68136000601d001dec7c7ab04000701d00189f0f9468ea7ef1fef9de1138fc5870a8285d913000501d001c8a9cf74c6ab6db8c5238ad51e86ff1586b312000701d001989f02000601d001a91dfd1d0bd506001a02f001a7010300000006000601d50119e6b9b1fc950fbdbc84b0f30b87aaf0ec890784d5bc969d0594bed6e5d103d7e3d0a48324000601b101029b88c9e2b506000601ab010180d5ad95bb06000501a5013c85d9ac9305006101a001260bdb03001a02f301b5010c9f024db3ac95f4bf0bdb2885098602ac9cbedcdf01b4918c84b95eadc3a0e72af1e4b1e919ddefb7bf08c9fabd95089ff3d3ef36000601d301dffbf1a504000601d3018dd2b9f746b2b0a11fffd08f1399b0890a87999714000501d301c9d2c17582a56df0eb239cdb1e86ff15919d12000701d30199f102000501d3013ac71dfd1d0bdb07001a02e7019a010300001883020009000601d5011a80f1ad9fc90fcdaab4dfdf0b92d593b28d078bf0af9ff10599e3bc9ff503dbc786bbaf02aed08fdffb029daad0d6e901b5c9d69ffd0181d99984c73c00050199013cc39cdfff0500610194012601001b0194011882010c87024e82d487dedb0be7289109865f8e9af2a32b9dddd6ed19f89ecddb08d2dfc4c908a8adcfcb2b000601d001e2e4c59904000601d0018ee3cbf346fac18520a0b4eb13ad868d0a91c09314000501d001cca4a575fa996ee1b723c0e71e86ff15a6f112000701d0019d9502000601d001831dfd1b0be706001901d0010c8101040000000bf3289d09861a9ba9a8c2fd0fdd98e58ecb0b9dffb5f89107938ba2a9c5059f88a1da9903dfaabcd2db02b183e0e397029fccd7cb9d01b782a0bbc10182dd84f3d35feef2c3df3d80e093eb2bc9d6fbf11a92cde3f708dbc4cbfd08b0e7cba706cdfee8ed02e5cd998d0299ffcdcf018ff4ddef47c2d1e920c199c713c0dc910a9be78f0590a4a902cef68976f28d6fd28323e4f31e86ff15bcc50c8c950681b303a0b901d1eb6df53bbf1dfd260bf309ff09b10983038101e701a5694d372321150f0b070503011317d1010101d400270101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_15Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1279,1,true⟩],1399,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_15Block24 (.nil))
      21 2626 0x1702050b1e021817010c24020b06050f00052a011a100d032f0316021304041518010e000011000616010218180810040f05110712060315010f000616010603011810070a0d025e0b091e180c0d1011000e1cdc010601d301188a91d9aab906000601cd010aa8f5a6a4bd06000c01c70103b8a78ce1bf06000601c101028897baedd906000601bb01788ad4f7d705000501b6013884fcfc8f05006001b101260af703001a039a01d7010eb702489eb58bffab0af727a109860eb9a49bffef06c8cad2c5e104e8b6ded5a5029898f0eccb01a88ef6f4ad5887e8f9f32883c6fd9d188290feab0880daffb907d9bba29b02c8beb68902b4ba9bc701c58bed9f78edc5eb41d9a4b51deeb3bb11f5b8bd08e8888d04a287ad02b3d3d56d9b8966c6c720eff71e86ff13dce10182000601e90102fec503000501e90136d31dfd200af707001a039401ab010300000802032e160202561e2c0c1204010e1400090dab011c95020004000601d30118a095d5b2cf0ec6c099d1c90ab2adeddeeb12000c01c10103bbb9f9f4f906000601bb01028a8995f9af06000601b50178f8c494a105000501b00138b89fe7a905006001ab012601001b01ab011c94010e930248e0c18097ed0b8127ab098606cecbdd8de704eceaddf0c3029a999f84cd01a9a8dfb5fb58d8b1fde528a896dc8b18988dd0ed088884c5cf07e0c0f3fd02caeafbff02b6d4b7b101c6c0979952000503bb0195b2b31e89dcdd1285eaeb08f0909b04a5fafb02b5ed936dfeff67a4b1218e811e86ff13eee726000702900181a3020006029001851dfd1f0b810600190290010e8a0200050a85010d0323010a3b22050a02010c0c00080a9d01bd020003000601fe0118bf81cff1a10ed980fcddc70abfc9ebb0c512000c01ec0103bfedf9909706000601e601028cdbc8d6c106000601e0017a92acd5ef05000501db01398083e3e705001401d60107ad9ece9d05000503a7010a01cc010503a7010501c70101bc9fdcb905000703a7019983d50186bb9dbb08000503a7018ff6d955c8ccf707003901ab012f0b8f03001a03a301bc010ddf0249bd84efd3e30b8f27b9098606d780b8d98904f380a9c9ed029d8092f38301ab808babb559c9989ceb28dbb9c7a518b6efaae30892a58ea107eaaf99d302ce8fddf102b9dfc4df01c8bcd1f778edc5eb42e9c5fd1eaffcf3129ce4c508fbb59504abb6b502b8f79d6f8af168a7df21b88f1e86ff1488897c000701f801858d02000601f801cb1dfd1f0b8f06001a03a301de01000503a301a5020003000601fa0118c7e9cea7dd0edea5e297eb0ac3ada1c7f112000c01e80103c18f8b97fb06000601e201028dbca0a7fd06000601dc017abea5faf305000501d7013994c4f58b05001401d20107aff1a2e905000503a3010a01c8010503a3010501c30101bce3ba9505000703a301ccc6c10186ebce8f08000503a301b0dbb503003901ab012e0b9303001a03a701a4010dd30249d7bceaf7970b9327bd098606d9b489dca504f4e1f687f9029de6d8c9b701abbdcedfa159e9b5b7ff28ea8cd3d118bfd4b29708959c90dd07ed97edc702cf87f9ed02bad0b6a301c984e2db51000503a70181cbc91ebaf3e712a3abf108fed28104acfea102b9e7e96fb2ed68cda321c4931e86ff148fa526000801fc019901000601fc01df1dfd1f0b9306001a03a701d2010400001b99020009000601fe0118cc9dcdc2fb0ee0f894f4fd0ac59efcd3c712000c01ec0103c1dfd49bed06000601e601028deccc90db06000601e0017ad4a2cdb505000501db01399ee5bddd05001401d60107b19acd8f06cdfee8ed0a000a01cc010299ffcdcf05000501c70101bd85a98301a999aec9018fe6a7f7018783e6b978edc5eb5bc18de355f6e48d20003901ab012f0b9503001a03ad0198010dcd0249e4d8e8c8f10b9527bf098606dacdf29df304f5d2dca6ff029e99fbb4d101abdcb0b99759f9c485c928f1b699e718c486f5f10896d7d1fb07eecc97c102cfc487eb02bb88ef8501c9a8eb8d5100050282018dceaf1ec0afa112a6cfc70980a0b704ade29702baa08f6fc6eb68e08521ca951e86ff1492f326000702820186df020006028201e91dfd1f0b9506001a03ad01cc0104000004020e0c0513300b03220d01080313000609a7010e102a0b11020b0d1e1206130c0d000b0c96011b81020004000601d80118d585cbf9b70ee69cfaafa10ac982b2eaf312000c01c60103c380e6a3d106000601c001028ecda3e29706000601ba017b809bf2b905000501b50139b3a6cf8105001401b00107b3eda1db05004c01ab012701001b01ab011b80010dc50249ff90e3eca50b9927c3098606dd81c3a18f04f7b4a8e58b029f80c18b8501ac99f3ed835a99e1a0dd298089a69318ccebfda50899ced4b707f1b4ebb502d0bca3e702bbf9e0c901c9f0fbf152000501d101a5d3fb1ecba69512ad96f30983bda304afaa8302bb90db6feee76985c921d6991e86ff149a8f26000701d10187eb02000501d10137fd1dfd1f0b9907001a02fc01c0010400001adf020009000601d30118e2a1c9cb910eee9492c6d70aced7c48df512000c01c10103c4f2c1afa706000601bb01028fdea79cb106000601b5017bc291e9ff05000501b00139d288a8f705006001ab01260b9f03001a02fe01de010db9024aa6e4dce1b30b9f27c9098606e0cefce5f904fa86dbc29d02a09aa9ccd301acf698fae55aca8d89bb299685f8d518da83c8b3089e81989107f5d1e9a302d1f0cde102bda38aef01cadd958751000501d301c9dcad1edbd8c312b781f50988a8c504b1d5e502bcb9cd70aae169bdef21e89f1e86ff14a4f926000701d30189bd02000601d3019b1dfd1f0b9f06001a02fe01af0100050690010601d80118f3f1c6b8890ef8ddddbb9f0ad69eb0bccd12000c01c60103c7b4e5beef06000601c00102919fd6bfa906000601ba017c9a84b48705000501b50139fb8acbbf05001401b00107bd8ec9e505004c01ab01270ba703001a039801b1010005039801dbd4d3a89b0ba727d1098606e5b69eecb104fdc9f4beb502a1e7b4f9bb01adf19fe2bd5b8ac7bfe329b3ac91ad18ebcdd79b08a3ef9d8907fba3918b02d3e185d902bf84edf701cbedb6cf78edc5eb43f9e7c51ef1c6ab12c490cd098ee29d04b4e5bd02be9ae570fad96a88f72280a71e86ff14b3b176000701ed018bd502000601ed01c31dfd1f0ba706001a039201980103000076022f180a0c0e0d1802110401010e14000503810101070081000000001a9d02000c000601d30118fcd9c4eec50efe82c2f5c30ada81e6d3f906e7e9efefcd18000601bb0103c8d5f7c6d306000601b501029280ae90e506000601af017cc5fdd98b05000501aa013a8fcbdce305006001a5012601001b01a5011a9c010d9d024af68ccecbcf0bab27d5098604ffabc0fcc102a2cdfacfef01aeaee396a95baae4daf729c1ff9dd918f4b2decf08a6e69fc507fe8be4ff02d4d9a1d502bff5dfbb01ccb5c7b378edc5eb4491ed911efcbd9f12cad7f90991ff8904b6ada902bf8bb171a2d56aaebb228cab1e86ff14bacd0c8c950681b3038ce101d1eb6df538d71dfd1e0bab09ff09b10983038101e701a5694d372321150f0b07050301130d8e010401a900210101000100
      (by decide) ⟨699, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_15Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1279,1,true⟩],1321,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_15Block25 (.nil))
      16 2059 0x103010201300216020f050301140424020604011415000a03b801f9020003000601d30116dea5f884a706000601cd0109dfa2c5dda306000c01c701039fe0ecc9e106000701c101f9ba8df98705000601bb0171b1d7e5c905000501b60134f586eb9105006001b101260aa903001a03f201f801118302449af1e88cf50aa926d309860dd296e1cfb10699dbe6c6ff04c687cb9abb0288c9a297d5019edf94c1b35393afa8ad25e5f2ccc316d6deadf507c7ca8fa707a2c2be8502b69694d702a3a0f5d901ba8da68157000503f20184b7ab1c99a4e510f5c9a308a995d30483ceb302a2c08b678fd760ead91f85a91e86ff12cfff26000702c101e99b02000602c101cd1c93200aa906001a03f201fc0104000001180201160213010413052d0f01010802011700060ae4011a02041903162d051417050c080202011011000d12a40121b90200040006028d0116ebc1f5d68106000602870109e4f7d780a506000c02810103a1d2c7d5b706000701fb01facb91b3a105000601f50171f3cddd8f05000501f0013593e8c58705001401eb0106eddedffd0500050ac7010a01e101050ac7010501dc0101afc693990500060ac70185c4bfb57db28ddb78edc5eb54fd85b94fe5da974cf4a0e73ea8bfdd3ac286b338b38fc32cc1bfe728003501b1013301001b01b10121b80110dd0244c2c5e182830aaf26d909860dda8df9e6e7069da9a08be904c8d9fdf7cd0289e38ad9a3019fbbb9cf9553c3db918b25fbef9f8516e3f5f98307cbfcd38107a6dfbbf302b7cabed102a4ca9fff01baf9bf9778edc5eb3ea8bfdd1ca9d79310ffb4a508ae80f50485fa9502a3e8fd67cbd161a2ff1f97af1e86ff12dae90183000701e801eaed01d1eb679b33eb1c93200aaf0e001901e80110dc010400001a060f0318180e0504011812060203141017000a06f4010601d30117b6b5e8a4ff06000601cd010a8584e3c6db06000c01c70103acaca197c906000601c101028180faa7df06000601bb0174e994d7f105000501b60136c29297f905006001b101260ad103001a03c701f9010fc30246a3a1b8eefd0ad126fb09860e8786d8969906b1e090e79704d7d7c887b30290cadaf7dd01a3c6b6c7eb55d5d3b7f526f8b1c7fb17aed0f7fd07e4f0a7ff07bed9858d02bfc8acaf02ac89e58101bfdecde978edc5eb3ff4efa31d86c9ed11b792db08c9b68b04939ceb02aba6836a9faf63e2811ffdd11e86ff13989701820007029601f493020006029601951c93200ad106001a03c701bc010300001a06020213050c0c1008110718090f020b0c120000000a170b0e170126081d08030b0c2800071f011202020d203201072902020a09040e000607ac010107008104000703aa010601d30117c3d1e5f6d906000601cd010a8ad9f4e9dd06000c01c70103ae9dfca39f06000601c101028291fde1f906000601bb0175ab8acfb705000501b60136e0f3f1ef05006001b101260ad703001a048001c7010fb50246caf5b1e48b0ad7278109860e8efdf0adcf06b5adcaac8104daa9fae4c50291e4c3b9ab01a4a2dbd5cd5685ffa0d3278eae9abd17bbe8c38b07e9a2ebd907c2f682fb02c0fcd6a902adb38fa701c0cae6ff570005048f0198f7d51d96fc9b11c0fddd08cea1ad0495c8cd02accef56adba9649aa7208fd71e86ff13a38126000702cf01f5e502000602cf01b31c93200ad706001a048f01a301030000071818117a04010c071f0605010b0e000000110f01030f081918140410051b030603030a122a000a03f9010602b50117d0ede3c8b306000602af010a90af868cdf06000c02a90103b08fd7aef506000602a3010283a3819c93060006029d0175ed80c6fd05000502980136ffd5cbe5050014029301078c95ace705000503f9010a0289010503f9010502840101b5d188fb05000703f90195808f0181debda178edc5eb57f68bdb52c7e19514000503f901bd80873cc5d8a907000503f9018780852b9fbf8b07000503f901a7aec91bd180831bc2cb8719f9a5ed19d1b5cd13003101c0013901001b01c0011e970102040601100f0110430c011010050309100546f2c9aad9990add278709860e96f588c58506b8fb83f0eb04dcfcadc1d70292feabfaf901a4ff80e3af56b6ab89b127a4aaecff17c9808e9907edd5afb307c79380e902c2b180a302aedcb9cd01c1b7809567000503ee01bd80871da7aec911cae8df08d38ccf0497f4af02adf7e76b97a364d2cd20a1dd1e86ff13adeb26000702bd01f7b702000602bd01d11dfd200add06001902bd010f8b0103000004021713060f0905060d280f050d0e15000a03dd010602aa0117e2bde0b5ab06000602a4010a97f5f2bbb706000c029e0103b2d1fbbebd0600060298010284e4b0bf8b06000602920176c4f39185050005028d0137a8d7eead0500140288010791bad5ff06cdfee8ed0a000a01fe010299ffcdcf05000501f90101b6d8c4b301a999aec9018afc85e70182bf9ec978edc5eb58b7d5935385aadd4cf4a0e740ed8b9f3cf2ec9138b38fc32ea9accd2bbfdfc328a4c1f91dbd9cb11be5cdfb1bd78e9f1a8cd2f519d1b5cd1895f4af54003101b1013a01001b01b1011dd9010eed0247a7b9a1a0810ae5278f09860ea1bed3b9cd06bde2a5f7a304e0bfc6bdef0294cbb7a7e101a5fa87cb8756f6e5bfd927c1d185d717daca9d8107f3c3b4ab07cce4a8d102c4a1b89b02b0be9cd501c2c7a1dd78edc5eb40ed8b9f1dbd9cb111d7f7b708d9c6a7049b848702afd8ff6be79b659dd520b9e51e86ff13bca30c8c950681b302f9cf01d1eb6df535f91dfd200ae509ff09b10983038101e701a5694d372321150f0b07050301130eec010301b500190101000100
      (by decide) ⟨660, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_15Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1279,1,true⟩],1289,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_15Block26 (.nil))
      16 2327 0x1a020200060101012d061402080d01021814020214020318000000061c0a250115011a080c1006020103012400080af1011a4b16024102020348170905010b0e000d1290011201d80109c18794a2c306000c01d2010395d7dc8bc106000701cc01f3b4d0eda705000601c6016ed28dbda905000501c10133d0fde0f105001401bc0106d4cdbcab05004c01b701270a8903001a048301f90112c30242c7b28df1d50a8926b309861697e684d0c70da7f0b5fd910686bedead9f04b7fae7a9db028294f4e4b5019af2f9a2d35191c5cf8d24f0d9e9e31690b5f2d507b091fbc7078bfd9ee502aed4b4f7029c99e9b901b5cc9fe15d0005049001c48acb1bc1edc510c18ec3088faef303f78fd3029bbbab64cff75ebeb91ea5891e86ff12969f08a1b10681b302e0bb2f000602cc01ad1c93210a8906001a049001bc010300000907070005048f011503011a240703181205011801140000002314052d180102180b08110309011f000b0ed4011202ae0109c2f8efae9906000c02a8010396a8a58fb306000702a201f3e4fcd685050006029c016ee88a8feb05000502970133db9ea9c305001402920106d5f6e6d1050005079f010a02880105079f010502830101aae4c7dd050006079f0181f4e5e979fed7e778edc5eb52d5fafd4dd0cf934cf4a0e73cd08db138f6ed9f200005079f01a6f7a328d4f2cd070005079f01c7a8ff19fde19519f09ab119d1b5cd0f003101c401380a8b03001a03b201df010307010421011a030c04021109080e0542d4ce8bc3af0a8b26b50986169c9a83ebe50daac2e8daa30687d8c6eeed04b8ebcdc8e10282c897cfcf019b91dafcc951a1d49cd724f883aff91694e8b6af07b1cdbce5078db1c8df02af90c2f5029cd2a29b01b5f0a8936a000501ee01d08db11bc7a8ff10c4b2990890fda903f7f3c9029bf3d164e3f55ed19b1eab8b1e86ff1299ed08a3830681b302e1812f000601ee01b71c93210a8b06001a03a501af010300001d01030101010b00050ec30115110a180e080e06040201160c000a039f011201d30109c8ce80d19b06000c01cd0103989a809b8906000701c701f4f680909f05000601c1016faa8087b105000501bc0133fa8083b905006001b7012601001b01b701249101129d0242fca284b8bd0a9126bb098616a9b681bdbf0db2ba80f1d9068ba680b3d704bbbe80a5f30283e280919d019bee808aab51d28085b5258e8082bb16a28081bd07b68080bf0791cec6cd02b0c4ecef029dfbccc101b6dcc1a978edc5eb3cf495e31bd7dbad10ce9d9b0895e8cb03fa9fab029d9cc3659fef5f89c11ebd911e86ff12a4d708a7f90681b302e2d30192000602b601d51c93210a9106001902b60112880103000014060203011b013e0604090d020612191017000a07b5011202ac0109ccb1b6e8c706000c02a6010399bb92a2ed06000702a001f5d6d7e1db050006029a016fd5f9acb5050005029501348ec194dd05001402900106dcc5ba8f05000507bc010a0286010507bc010502810101ac8df28305000607bc0182f5ccf77af7d1b908000507bc01a7f6e34e9dcb8d07000507bc018c9baf39afa68107000507bc01d1eefd28fd9b9328a4c1f91be2d2a11a97c2cb1a89eeaf19d1b5cd1b003101c201380a9503001a03b401df01040704051e100b03200408070c054396d9ffdbf10a9526bf098616b29dfff3fb0db7dee6abfd068dd9d1b6f304bd9fcce3ff0284c8c5e7d1019cabc3be9751f29da0c9259cd38ee716aae588f107b8f782fb0794b79ac102b1bd88eb029eecbe8501b7a4d28d68000501f2018c9baf1be2d2a110d4e4c7089985b703fbe797029e8d8f65c7eb5faf851ec9951e86ff12abf308ab9d0681b302e3df2f000601f201e91c93210a9506001a03a901ef010300002603030109110113051617030e0a171702011218000a03bf01c7020003001201d80109cea391f49d06000c01d201039a8bdba6df06000701cc01f68783cab905000601c6016febf5fef705000501c1013498e1ddaf05001401bc0106ddeee4b505004c01b701270a9703001a03f401c60111e90243a3f5fdadcb0a9726c1098616b6d1ff8f990dbab199898f068ef3b9f8c104be90b383850284fbe8d2eb019ccaa5988d5282abee9325a3fcd4fd16af97cccb07bab2c4990795ebc4bb02b1f996e9029fa4f6e701b7c8dabf5d000503fd01989e951be88ddb10d8889d089ad3ed03fccb8d029ec5b565dbe95fc1e71ecf971e86ff12afc108acef0681b302e4a52f000502bd0132f31c93210a9707001a03fd01e30104000009060401011a01160c1c0a090d161a031016000514011c0202021a12060b150b020201490e0f000d06ec0123970200040006029c0116bfb9fdc5d506000602960109d286c88bc906000c029001039bacedaec3060007028a01f6e7db9bf50500060284017097efa3fb05000501ff0134ada2eed305001401fa0106e0c1b98106cdfee8ed0a000a01f0010299ffcdcf05000501eb0101acf3becd01a999aec90183c2f1997bc09ab778edc5eb53d98ded4ecbe2a34cf4a0e73db0a3e139d194ef38b38fc32bebd0b333003501c0013301001b01c0012396010303010302010e1210430b0302080621100543beadf8d0ff0a9b26c509860dbfd5fec3b30691a78afbdd04bff1ffc1910285e2aea99f019d87e8cbf952a2c989a725b2cfe1a916b7fcd3ff07bda9c6d50798d498af02b2f1b2e502a095e8ab01b890eba367000501e501b0a3e11bf384cf10decfc9089df0d903fe92f9029fb6816683e55fe7ab1edb9b1e86ff12b6dd26000701e501e5b102000601e501871c93200a9b06001a039601cb01040000030203152b0a170115010213050c040404011218000a0381010601ce0116d9f1f8e98906000601c80109ddb0ead1cd06000c01c201039f90a3c5ef06000701bc01f989e290a905000601b601719bdb938705006501b1012501001b01b101228d01119b02448dd5eabb9b0aa726d109860dcfc4aef29f0698c1fe85b104c596e4fbb5028895ffacbb019ec0b2e7bd5383a0dae325dec986ad16d2abea9b07c68ece8907a18e948b02b5da86d902a2e8bcf701b9e99dcf78edc5eb3df8b4c51c93e9ab10f2a5cd08a7c79d0482eabd02a287e566fbd960d7f71effa71e86ff12ccb10c8c950681b302e8d501d1eb679b33c31c93200aa709ff09b10983038101e701a5694d372321150f0b07050301131186010301b500170101000100
      (by decide) ⟨644, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_15Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1279,2,true⟩],1877,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 257 0x119d02051f11010608101503171d1004010e05119b02030000119902010000118d2100050601fd0100051a01f50208100412024701062c0a010c0c0f00051e01ed0100056001d7020f020334170909041b24010201010404100502000010d50217070f0330110402013f050301010e0510d3020b0f0612130518181726020402010102100504000010c1020404141c0c12251c040f01020c0510bf5500051f01bf0100051f01a50208130104090f2e011918050b08010e0510a314000519019f01000519019702060e270d74140f3e0805109502030000108f14000506018b0100050601890201000010850700050601fd020100000ff702010900430101000100
      (by decide) ⟨938, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_15Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1279,2,true⟩],1725,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_15Block28 (.nil))
      36 305 0x138b021d0718170110110a0518160e03010108100513891700057901fb0210060737260a18060d110105060f00071601ef02060418043f011c17030b0801020f00073401e50100057001d9020d07090b460610081312020203020102101300051601b90204090c0830140201080d04250b010e0502000012ad022814182701070c09041d02050c010e0512ab0203000012a7020d0328290315031a12050a0512a5020903102102020878240b0d190c0504000012a302010000128f5900050601ff0100053c01eb021008180612090e012e020d0a01010e0511e91400051d01df020a1804101801031203020130030108050206120511dd0203000011c71e00050601b30100050601ab0100050601a50201000011a302680709042c1814040414130f030704011005021b00470101000100
      (by decide) ⟨862, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_15Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1279,2,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_15Block29 (.nil))
      35 265 0x15d70200050601cb0100051a01b9021b011e340b011a160402090c0c0f00052401b50100050601a90100051e01970213021b020411021911060118180d04081005020000159302010000158102102a082d0114061a0a0308020c0514ff3000051901e7022a1e090f151307011404180d0b010e0514e31400051901b302100c07011c4a0d051404021501010e0514b11400051b01a5022301180b31030204033c010108011000052101a102030000149b020100001497021a08023027050319060f010510040101100514930203000013df2800050601d50100050601d10100050601bd0100050601a302010000139f0213020511071205011719300d06060e05021900430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_15Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1279,2,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_15Block30 (.nil))
      36 289 0x19bd0212190913010a1218130104180a020c01100519bb02090b02020c102c300b0d020f07010e0519b902050000198d020e05013e10100c14180215020c051940000501810119830200053901f1021d07480807060118010118020e010503100518ed0203000018e7021a0703110205182e011917030b010a01100502000018d53400050601bb0201000018870700050601d70201000017b9021202041526030a09271602190c0517b702030000178b0212071610051b0211073e040303010e0517893100051f01f50100053c01e7021d1f0f1a180502120617051301010e0516e51400051d01d3021a021404070c0401140411060118180e0407120516d10203000016b71e00050601a901000506018f02010000168302010900450101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1201component_15Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1279,2,true⟩],1307,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_15Block31 (.nil))
      36 2068 0xa9b26c5098602f5d4eafdb8d701e099a6cba2814adde2998bab47efb19fbdd117fabb8abf9b16bfb9fdc5d50eaff09ff2dd33000701d201e5a5b5a69f0296e2bb91b101a7a1bd8ab752a2c989a727e9bfa78716b7fcd3ff07fbbfee9b07bda9c6d502b2f1b2e52f000601d201b890eba304000501d201b0a3e11bf384cf10decfc908caa48b03fe92f913000501d20183e563ec811edb9b1e86ff12b6dd0e000701d201e5b102000601d201871c93260a9b06001901d20123a302000601d201a726d1098602f98bfbf6bbd301e2a0e3faa3e54bb5cbfe8bf748c3ecbad9f51896cee8f3a716d9f1f8e9890ec0e2bef8b131000701cb01eaf694fdbb0299aa89c4d501a8e685dcb35383a0dae32898a5f7c316d2abea9b0884edfea707c68ece8902b5da86d92f000601cb01b9e99dcf78edc5eb3df8b4c51c93e9ab10f2a5cd14000501cb0182eabd02abc48366fbd963ec811effa71e86ff12ccb116000701cb01e8d502000601cb01c31c93260aa706001a01cb019901000601cb01a926d3098601e2ccd8ece48b4bc49dcef6d948d1f6a9f3fb189ba7b8d1a916dea5f884a70ec3caeee3ff2a000701cb01ebeea4f6d50299e0d6cd9b01a986e794dd5393afa8ad28a08cafcd16d6deadf50886b5d6a907c7ca8fa702b69694d72f000701cb018da68103000501cb0184b7ab1c99a4e510f5c9a30b000501cb0183ceb303000501cb018fd763ec811f85a91e86ff12cfff0e000701cb01e99b02000601cb01cd1c93250aa906001901cb0122010007039601af26d9098601e3d0b7c4a4fd4bf092c1b6ff48fc93f7c28d18a9b1a7ebaf16ebc1f5d6810ecc83fea6e92a000701cb01eed6d4e2a3029b84bde6ed01a9e98bbddb53c3db918b28b7bfd7eb16e3f5f983088b8cdeaf07cbfcd38102b7cabed12f000601cb01baf9bf9778edc5eb3ea8bfdd1ca9d79310ffb4a514000501cb0185fa9502abc48367cbd163ec811f97af1e86ff12dae916000701cb01eaed01d1eb679b33eb1c93250aaf0e001901cb0121c302000601cb01d126fb098601e9bafadeea834de8fe9fce814aebbbd9fcf318f993f3a9d117b6b5e8a4ff0efbf2abcc972a000601cb0104fed0e3eedd02a2a4dbf89301ae9683fba555d5d3b7f529bc8d919517aed0f7fd08a5cfb6d107e4f0a7ff02bfc8acaf02aca7ef8101bfdecde978edc5eb3ff4efa31d86c9ed11b792db08caa48b04939ceb02abc4836a9faf63ec811ffdd11e86ff13989765000701cb01f49302000601cb01951c93250ad106001901cb011f8301010000000ad72781098601eabed9b6aaf54e94f3928ea74b95d9a7cb8519879de2c3d717c3d1e5f6d90f84abbb8f8132000701ce0181b993daab02a3c8c391e501aef8a8a4a35685ffa0d329d3c0b9b317bbe8c38b08aaa6bed707e9a2ebd902c0fcd6a902adb38fa701c0cae6ff78edc5eb4098f7d51d96fc9b11c0fddd08cea1ad0495c8cd02accef56adba9649aa7208fd71e86ff13a38164000701cf01f5e502000601cf01b31c93250ad706001a01cf01d1010100001ea102000add2787098601ebc2b88debe74ec0e884cecd4bbff6f599971995a7d1dddd17d0ede3c8b30f8ce4cad1eb34000701cf0184a1c3c5f902a4ecaaabb701afdacccda156b6ab89b129eaf3e1d117c9808e9908aefdc6dd07edd5afb302c2b180a302aedcb9cd01c1b7809539000601cf01bd80871da7aec911cae8df08d38ccf0497f4af02adf7e76b97a364d2cd20a1dd1e86ff13adeb26000701cf01f7b702000601cf01d11dfd250add06001901cf011ea0010200001de302000ae5278f098601ecf28bd7ecff4efbaec7f9d54bf89eb281af19a88a90d5e517e2bde0b5ab0f98868a80a335000701cc01888283aae102a6c6decdcf01b0ddd2aec956f6e5bfd92a8a8dc1f917daca9d8108b59ca6e507f3c3b4ab02c4a1b89b02b0be9cd501c2c7a1dd39000501cc0140ed8b9f1dbd9cb111d7f7b708d9c6a7049b848702afd8ff6be79b659dd520b9e51e86ff13bca327000701cc01f9cf02000501cc0135f91dfd250ae507001901cc011de201020000000af727a1098601effda7deafd54fff8d9fbac74cf6f79aebe519d2a7dea3f7188a91d9aab90fb1b1b8c8e132000701cf0190bb92edcb02aab2949ac501b384bfa9c35887e8f9f32ad0a7bad3188290feab08c3a1bef70880daffb902c8beb68902b4ba9bc701c58bed9f39000501cf0141d9a4b51deeb3bb11f5b8bd08e8888d04a287ad02b3d3d56d9b8966c6c720eff71e86ff13dce127000601cf0102fec503000501cf0136d31dfd250af707001a01cf01df010100001c9d02000b8127ab098601f1d8f09af19350c8a5b3d0b14dbda8c6ee8319e9e2ecfa8118a095d5b2cf0fbfbba7e2e709b7cecce895059593e2cbcd02acc395c5a301b4a8a6c39558d8b1fde52af7a7d38518988dd0ed08cb87f781088884c5cf02caeafbff02b6d4b7b101c6c097990180da9da54295b2b31e89dcdd1285eaeb08f0909b04a5fafb02b5ed936dfeff67a4b1218e811e86ff13eee70c8c950681b30381a301d1eb6df537851dfd250b8109ff09b10983038101e701a5694d372321150f0b07050301131c9c010200001bc3020a05301206180f07021808050b010e051bbd020300001bab01ef000506019f020100001b8702080d04012e640a0207040a051b85021316061306111e01181a0b0108030e051b812900053a01e50100050601b9020100001aa3020909060e0901180e07031305161a180110051aa10203070e361713070318020c0403040e051a9f020500001a9902100404250d042b013d05020101030e051a930203000019f9020b1f220c0c14010201061d1f06010e0519f702036300450101000100
      (by decide) ⟨653, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_15Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,2,true⟩,⟨1279,1,true⟩],1877,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 302 0x119d021b150408020b1b1601013209050107011005119b02030000119b02010000118d2300050601fd0100052001f50213151502050b0a0217010111071803060f01121500052401ed0100056601d7020808020101181103040216600c080407111813010401160502000010d5020d0b2f0b1626021818010a0510d3020c06020114081233031107210c010201100504000010c1020b0f051806086a0b0804011719031402100510bf5b00052301bf0100052301a50202050b081c010c080473050b2508010b0401120510a318000521019f0100053a019702010a042b010c0b191817010c050601011005109516000519019102021704180c68160614110b0c04090e05108f02030000108b1a00050601890201000010850700050601fd020100000ff702010900430101000100
      (by decide) ⟨938, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_15Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,2,true⟩,⟨1279,1,true⟩],1725,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_15Block33 (.nil))
      36 334 0x138b02151d070d030118110619100802130301100513891700057c01fb020e02080407111424101810080207010f101300051601ef021045041602180b080503060a03031000061c01e50201000012d9020c060830243b03070206020104010e1700051b01b902020103010204030101932504022d4c0d02010d120502000012af020104170953090418090905020c0512ab2d00054201a7021c4c060209060133010f01050c0512a502135c060303012a090603040107010e0504000012a502180c0c200219080102012f020a0c0102100512a302030000128f4300050601ff0100053a01ed020f0c01040b21181104010234050c0202100511e91600051901df021c0f1f1a110401012009110a05010e0511dd0203000011c71a00050601b30100050601ab0100050601a50201000011a3020d010a0e02260e1601011719090d02011005021b00470101000100
      (by decide) ⟨862, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_15Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,2,true⟩,⟨1279,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_15Block34 (.nil))
      35 311 0x15d90200050601cd0100051e01bb020b1a3017140401071102040309040201100502000015b51900050601a901000535019902021303190115030a070403181c1202011005159702120c021c140b09171805180207010602060112050400001593020100001583021816040b080419181211110d03050e05158102301818180f0205020c0b010b0d03010e0403120514ff0205000014e702030a14040710010c0c181818090701060101120514e37d00051701b3020a181a18040d0b0f200f05020c0514b11200051501a50215050c1c0631171c09100a0514a102030000149b02010000149702060907161b01301107120f0a01050e0514930203000013df3500050601d70100050601d30100050601bd0100050601a302010000139f020c0c0c0c410303130a16070708010e05021900430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_15Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,2,true⟩,⟨1279,1,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_15Block35 (.nil))
      36 327 0x19bd0202170113051817070d0518020e071100051501bb0210160c02301107041418030c07010101100519b902050000198d021606110511211105010f0a1803160e05192e000501940119830200053501f102021505021503761e14130a1201010e0518ed0203000018e902011e1811070b0805101b070601100e0502000018d73000050601bb02010000188902060608062e02300a0e13050a020a0102100518871c00051f01d90201000017b9020c0d1501092918130518040f03030e0517b702030000178b020a211d29060111050218020809060e0517893300052101f70100053801e7023a0806220e2405071601011a08070701100516e51600051701d302074f60070912260e020602010c0516d11200051f01b70100051f01ab020b03021306180a026c14043a0a050e0516a902030000169102010000168302012200450101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_15Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,2,true⟩,⟨1279,1,true⟩],1307,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_15Block36 (.nil))
      36 3378 0x23a502000a9b26c5098602deeffeb091d901d2c398d08acf4696b2f083c543beadf8d0ff16bfb9fdc5d5158fecd7fbbb0dbfd5fec3b30986e5b7fe8704bff1ffc1910285e2aea99f019d87e8cbf952a2c989a725b2cfe1a916b7fcd3ff07bda9c6d50798d498af02b2f1b2e502a095e8ab01b890eba376000501d201b0a3e11bf384cf10decfc9089df0d903fe92f9029fb6816683e55fe7ab1edb9b1e86ff12b6dd26000701d201e5b102000601d201871c93260a9b06001901d20123a402000608a001a726d1098602e28cabb4cc9d01d4bacd9fc7ab46e8ef8ac2b9448dd5eabb9b16d9f1f8e98915a8d6a3d8c70dcfc4aef29f0991b7a1cac304c596e4fbb5028895ffacbb019ec0b2e7bd5383a0dae325dec986ad16d2abea9b07c68ece8907a18e948b02b5da86d902a2e8bcf701b9e99dcf78edc5eb3df8b4c51c93e9ab10f2a5cd08a7c79d0482eabd02a287e566fbd960d7f71effa71e86ff12ccb1019c000701d201e8d502000601d201c31c93260aa706001a01d2019b01000601d201a926d3098602e2d188a080d301d4e3ebace6e546f6ceb9ccf7449af1e88cf516dea5f884a715ace7f0a8890dd296e1cfb109939a9deccd04c687cb9abb0288c9a297d5019edf94c1b35393afa8ad25e5f2ccc316d6deadf507c7ca8fa707a2c2be8502b69694d702a3a0f5d901ba8da68171000501d20184b7ab1c99a4e510f5c9a308a995d30483ceb302a2c08b678fd760ead91f85a91e86ff12cfff26000701d201e99b02000601d201cd1c93260aa906001901d201228502000606c701af26d9098602e49f9ee29df501d5dfc5d4c593479fecc6ecb144c2c5e1828316ebc1f5d68115b99cd696cf0dda8df9e6e70998c392d2eb04c8d9fdf7cd0289e38ad9a3019fbbb9cf9553c3db918b25fbef9f8516e3f5f98307cbfcd38107a6dfbbf302b7cabed102a4ca9fff01baf9bf9778edc5eb3ea8bfdd1ca9d79310ffb4a508ae80f50485fa9502a3e8fd67cbd161a2ff1f97af1e86ff12dae9019c000701d501eaed01d1eb679b33eb1c93260aaf0e001901d50121c5010100001f8502000ad126fb098602edafc984998b01db9cc5b5dbed4989c1e79ecf46a3a1b8eefd17b6b5e8a4ff15ffc7ecdeb10e8786d8969909b6d5d3969504d7d7c887b30290cadaf7dd01a3c6b6c7eb55d5d3b7f526f8b1c7fb17aed0f7fd07e4f0a7ff07bed9858d02bfc8acaf02ac89e58101bfdecde978edc5eb3ff4efa31d86c9ed11b792db08c9b68b04939ceb02aba6836a9faf63e2811ffdd11e86ff13989701a7000701d501f49302000601d501951c93260ad106001901d5011f84010200001ed302000ad72781098602eefddfc6b6ad01dc989fddba9b49b2dff4be8946caf5b1e48b17c3d1e5f6d9168bfcd2ccf70e8efdf0adcf09bbfec7fcb304daa9fae4c50291e4c3b9ab01a4a2dbd5cd5685ffa0d3278eae9abd17bbe8c38b07e9a2ebd907c2f682fb02c0fcd6a902adb38fa701c0cae6ff7c000501cb0198f7d51d96fc9b11c0fddd08cea1ad0495c8cd02accef56adba9649aa7208fd71e86ff13a38126000701cb01f5e502000601cb01b31c93260ad706001a01cb01d20100050eba010add2787098601dd93fa8598c949dbfe81ddc346f2c9aad99917d0ede3c8b31698b1b8bbbd0e96f588c58509c1a7bce2d104dcfcadc1d70292feabfaf901a4ff80e3af56b6ab89b127a4aaecff17c9808e9907edd5afb307c79380e902c2b180a302aedcb9cd01c1b7809578edc5eb40bd80871da7aec911cae8df08d38ccf0497f4af02adf7e76b97a364d2cd20a1dd1e86ff13adeb0196000701cc01f7b702000601cc01d11dfd250add06001901cc011ea102000601cc01e5278f098601deb8f2ba96b14a92fbbe87bb47a7b9a1a08117e2bde0b5ab16a8f7eaf9c50ea1bed3b9cd09c8b3adeaf904e0bfc6bdef0294cbb7a7e101a5fa87cb8756f6e5bfd927c1d185d717daca9d8107f3c3b4ab07cce4a8d102c4a1b89b02b0be9cd501c2c7a1dd0182bf9ec940ed8b9f1dbd9cb111d7f7b709a1efa97f000501cc01afd8ff6be79b659dd520b9e51e86ff13bca312000701cc01f9cf02000501cc0135f91dfd250ae507001901cc011de302000501cc010af727a1098601e1ac81b1b1bb4b8ed5e5e5e9489eb58bffab188a91d9aab916ce969cc5970eb9a49bffef09d8ae8c9dd304e8b6ded5a5029898f0eccb01a88ef6f4ad5887e8f9f3308de4e4d9188290feab0880daffb907d9bba29b02c8beb68902b4ba9bc701c58bed9f018498f9c341d9a4b51deeb3bb11f5b8bd09b1a9e30180000501c701b3d3d56d9b8966c6c720eff71e86ff13dce112000601c70102fec503000501c70136d31dfd250af707001a01c701e101010000000b8127ab098601e2fa97f3cedd4bd3b2d19a9f48e0c18097ed18a095d5b2cf16e2ee9bd2e10ec6c099d1c908edfbeca0fb04c6fcb8ddad029a999f84cd43000c01d001a896dc8b04000601d0018884c5cf04000601d001caeafbff04000601d0018591f3954295b2b31e89dcdd1285eaeb09b9f4f514000501d001b5ed936dfeff67a4b1218e811e86ff13eee712000701d00181a302000601d001851dfd240b8106001901d0011c9d010100001bc502000b8f27b9098601e59aead0aaf34cb3ce9ae3d149bd84efd3e344ffbc9bfe8d18bf81cff1a116ffe9b3ffaf0ed980fcddc706d780b8d98941000801d0018092f38304000c01d001dbb9c7a504000601d00192a58ea104000601d001ce8fddf104000701d001bb9dbb42e9c5fd1eaffcf3129ce4c509c5f7db13000501d001b8f79d6f8af168a7df21b88f1e86ff14888912000701d001858d02000601d001cb1dfd250b8f06001a01d001c401000501d001ad02000b9327bd098601e5eda6eae9e74ccf8cf8f8cd49d7bceaf7974598a5e7db9918c7e9cea7dd17888ccd9eb30edea5e297eb06d9b489dca53a000701d0019de6d8c9b705000c01d001ea8cd3d104000601d001959c90dd04000701d00187f9ed03000601d00186ebce8f4381cbc91ebaf3e712a3abf109c9afaf14000501d001b9e7e96fb2ed68cda321c4931e86ff148fa512000801d0019901000601d001df1dfd250b9306001a01d001ac01000501d001a102000b9527bf098601e696c4f889a14cdceca8838b49e4d8e8c8f145a4dacdc9df18cc9dcdc2fb178c9e99edf50ee0f894f4fd06dacdf29df33a000701d0019e99fbb4d105000b01d00128f1b699e705000601d00196d7d1fb04000601d001cfc487eb04000701d00183e6b9438dceaf1ec0afa112a6cfc709cb8b9913000501d001baa08f6fc6eb68e08521ca951e86ff1492f312000701d00186df02000601d001e91dfd250b9506001a01d001a0010200001b8902000b9927c3098601e6e98192c8954cf8ab86988749ff90e3eca545bdc499a6eb18d585cbf9b71794c1b38cf90ee69cfaafa106dd81c3a18f40000701d0019f80c18b8505000c01d0018089a69304000601d00199ced4b706cdfee8ed02d0bca3e70288e6a7e10187b4978d43a5d3fb1ecba69512ad96f309cec2ed28000501d001bb90db6feee76985c921d6991e86ff149a8f12000701d00187eb02000501d00137fd1dfd250b9907001901d0011b88010200001ae702000b9f27c9098601e7e4dbbaa6c34da1c993b7c14aa6e4dce1b345e2e2caf2bd18e2a1c9cb9117a0f698fbbf0eee9492c6d706e0cefce5f941000701cd01a09aa9ccd305000c01cd019685f8d504000601cd019e81989104000601cd01d1f0cde104000601cd0190e78f8504000901cd01b781f509d3d6ab07000501cd01bcb9cd70aae169bdef21e89f1e86ff14a4f912000701cd0189bd02000601cd019b1dfd250b9f06001a01cd01e6010006039d01a727d1098601e989d3efa4ab4dd8c6cfe1b94adbd4d3a89b4694b5e2acd518f3f1c6b88917b1bccbb9c70ef8ddddbb9f06e5b69eecb136000701d001a1e7b4f9bb05000c01d001b3ac91ad04000601d001a3ef9d8904000601d001d3e185d904000601d00191ce94dd04000901d001c490cd09dac5d307000501d001be9ae570fad96a88f72280a71e86ff14b3b112000701d0018bd502000601d001c31dfd250ba706001a01d001b9010100001aa502000bab27d5098601e9dc9089e39f4df485adf6b54af68ccecbcf46ad9fae89e118fcd9c4eec517b9dfe4d8cb0efe82c2f5c306e7e9efefcd40000701cd01a2cdfacfef05000c01cd01c1ff9dd904000601cd01a6e69fc504000601cd01d4d9a1d504000701cd0181d7c903000901cd01cad7f909ddfda707000601cd018bb171a2d56aaebb228cab1e86ff14bacd11000701cd018ce102000601cd01d71dfd250bab06001a01cd01a401020000000bad27d7098601ea85ae9782d94e81e4dd80f34b83a8cc9da946b9d493f8a719818dc489e317bdf1b1a88d0f80d4f5d2d506e983d8b19b049197d4d3d302a3819dbb890190a9aeae8b4bccc2f9d529c9a8e3ef14cf86cfdd08a8a1e0e306efd7c59f02d595afd30299ffcdcf01929bb8ff489bf3c925ea85d712cdfbcf09dfd99104e8a1a702bfc3d771b6d36ac19d2292ad1e86ff14be9b0c8c950681b3038da701d1eb6df538e11dfd250bad09ff09b10983038101e701a5694d372321150f0b07050301131a990101000019f9020c052d0b010c0c1829060102080d0101100519f7020301eb00450101000100
      (by decide) ⟨653, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_15Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1277,1,true⟩],1915,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 1864 0x170101052b020305291a0f061801010210000000061a05110101111f2f16030120000c07be018b2bb309860986b5cdd9c706d1c0f4dba3038291ef9ded01e7d7c2dedb79adec8d853794eba8eb218cc0b28d0b8495bbaf0ace8a999d36000601af01c4d8dddf04000701af0181babb5ac4f99307000901af01cb9d95089dc59907000a01af01c0df5dcded2db08b1e80fd13b9970e001401af018b01001a01af01d901000507b801d702000f8d2bb509860987cf97b6b106d2b1c4b0b50382c587e7bb01e7f69ea4bd79bdf7bde3379c93b3ad2190f2859b0b85d0d7890acfbe9f8b3a000601ac01c594dfd904000601ac01c29b96dd5ad0f9c508000901ac01cdb6d3089ed0ef07000901ac0196d4d95dcded2db68d1e80fd13bbe10f001401ac018d01001a01ac01d601020000000f9d2bc5098609919be59d8106d9b6c1d9c50385deccb4ab01e9ebfad2cd7abed2c3d337d6d487bd21b3ff9e8b0b91aab4d90adadecdfb3d000601de01c8f4efa904000601de01c3e8f8ed5bb0fcd508000901de01df82c308a7ae9f07000901de0197f4a95dcded2de69d1e80fd13d0b10f001401de019d01001a01de01c30101000011020203041413052e2e041105010101100000007001061913030205131205011612081204010101142e000b0385019f2bc709860992b5aef9eb06daa791aed7038691e4fdf901ea8ad698af7aceddf4b137ddfc91ff21b8b0f1990b92e5d0b30adc92d3e936000601ad01c9b0f1a304000601ad01c482d58f5bbcfd8708000901ad01e19c8108a8b9f507000901ad019888a35dcded2dec9f1e80fd13d2fb0f001201ad01200f9f03001a01ad01c1010103000605d10110a902000fb52bdd098606e3fdfdd79d038ac4f3a7d301ecdcc597e57bffdb8cbb38aeb585d521e8d383b30ba2f181910aebcf94a335000601d201cec586e104000701d2019dcc855cc181ad07000801d20110f9b4ab08b4baa708000901d20199e3e15dcded2eaeb51e80fd13efa90f001401d201b501001a01d201a8010200001e0c01020213060a09050c1f0401182b0501120000001b040430230d0117180111080c28000a0aab010fbb2be3098606e6cfecd6d3038bdebd84bd01edb8d7e98b7caffd9ed538c4ada59b21f5e7fcdd0ba7a2d49f0aefeba5ed31000601a901cff98ccf04000601a901c6eae0eb5ce582c308000901a9018080e508b7dda907000a01a9019fcf5dcded2ec0bb1e80fd13f7870e001401a901bb01001a01a901a101010000109902000fc32beb098606ea92abab9b038dab9faaf501eeb3c680937cf0aae1cd38e1cdcfa32287aec9950bad8fc3870af5bbbda53a000601a901d1e994b704000601a901c7d1d1f35d95848b08000901a90188e6dd08bc8c8107000901a9019aefb75dcded2ed8c31e80fd1481af0f001401a901c301001a01a9019801020000109302000fc92bf1098606ece49aaad1038ec4e987df01ef8fd8d1b97da0ccf3e738f7c5eee92294c3c2bf0bb1c196950af9d7ceef3a000601a401d39d9aa504000701a4019ee6d95db985a107000901a4018fb39708bfaf8307000a01a401aba55dcded2eeac91e80fd14898d0e001201a4011f0fc903001a01a401920102000001070081000fcd2bf50986038fab9a9afb01efcd8fdcfd7dc0e3d5a339869683ed229da6e8db0bb4b7cdc90afcbfdacb35000701a001959e9903000701a001d29f9d5dd1868507000901a00193e69308c1c6af07000a01a001d3995dcded2ef6cd1e80fd148ea10e001401a001cd01001a01a0018d01000601a001cf2bf70986038fdeb2e4c901efebeba2df7dd0ef8681398dbe8eaf22a1d8bbe90bb5f2e9a30afdf3e0b92a000601a001d4d1a0930299c794ed01c8ebfbbf5ddd86b712000501a001cca4e71195ffd108c2d28503d485a10f000501a0019be7935dcded2efccf1e80fd1490eb0f001401a001cf01001a01a0018b01000601a001d32bfb09860390c4e3f7e501f0a9a2aea37df185e7bd399c8ea3b322aabbe2850bb8e9a0d70b80dbec952a0006019a01d5c9a4870299df95d101c99fb4835df5879b120005019a01cebc93119ab2cd08c4e9b103d4ad950f0006019a018f875dcded2f88d31e80fd1495ff0e000d019a01df31f11df71e0fd3080019019a011087020006019a01db2c83098601f1a490c5ab7eb1b3aab539b9aecdbb22bc82aebd0bbed68fbf0b86ac83cd240006019a01d7b9abef029aef9aa901ca86a58b5ea588e3120005019a01dbc89b11a398c508c9988903d69ccd0f0005019a019cdeef5dcded2fa0db1e80fd14a0a70f000c019a016dfd020006019a01db01001a019a01ff01010000000fe12c89098601f280a396d17ee1d5bccf39cfa6ed8122c997a7e70bc387e2cd0b8ac8959706ccd5bec703d8edb1dd029bdb9deb01cad3b9f15ec989f938a7eac919e5b1a111a9e4ff08ccbb8b03d7d0970298e9c7019d9add5dcded2fb2e11e80fd14a8850c8c9506809902dd9701d1c16ea731f11df71d0fe109fd09b10983038101e701a5694d372321150f0b07050301130ff9010100000fef0208030524030538170110130e0c050201b100330101000100
      (by decide) ⟨957, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_15Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1277,1,true⟩],1825,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_15Block38 (.nil))
      24 1921 0x11e302000ea72acf098612f0c5b0aedd08cab6e7b89306a5c1e5ba9f02ee92a2bdb101dbd7e1beb77389b388a934a7979b871fb18df6d10abb84d29b0a87dff4a109bb8e82e503ad9ffc8b0393da80f701b7fbb5976e8cf4cf39d680915d000501c901dda2f903000d01c9018edb8b5dcded2b83a71e80fd12b8a30c8c950692e102dd9701d6c91b000801c901a701001a01c901e2010200003b07241d19131302030201030c12000703980111cb02000eb72adf09861385d4a8aa8d08d483b59ee306acc6e2e3af02f1abe78aa101ddcdbdecc7748a8e8e9934e1d7ef971fd49b8fc10ac6deafeb0a9380a39109c5d8d59503b1808bdb03979dc78701b9c997a76f8887df59000901b501eeeee903000d01b5018ffadb5dcded2bb3b71e80fd12ccf30f000a01b501d8b902000801b501b701001a01b501ca0102000011b702000ec52aed0986139891b1a68708dcb6b9a8c906b2db90b7ad02f492938dc301dfa4bed4f574fadde3ab3594f0b8e51ff2f6d5a30ad0fcf1e10a9ceccc9309cef9fd9f03b4a499b1039aa8d4b501bafd9d956ff3e8bd5e000801e2010ffea19b04000e01e20186b15dcded2bddc51e80fd12def90e000b01e2018b01000801e201c501001a01e201b601020000010401011206041411073048181802031202120000001401030f03071206111c0201420302022b000c04e801cb2af3098613a086fea4a908e08396bf8706b5acffb6e302f5abdceaad01e080d1a69b75aafff5c535aae8d8ab20808bcecd0ad5aec4ef0aa188dddd09d2f5fc9103b5d89f9f039bd1fedb01bbcab1fb70a1ffd354000901b20184edd503000e01b201c29f5dcded2befcb1e80fd12e6d70e000a01b201dae502000801b201cb01001a01b201ad01000607cf01cf2af7098613a5aadca39508e2b6a9f8db06b78e9ee18702f6928dfdc901e0be88b1df75cb96d78135b9b8edaf2088eef4e90ad8a4fca30aa3f0e9b909d5c8d0dd03b6d0a393039cc2f09f01bbfdeabf70c0e4b754000901da0189a0d103000e01da01ea935dcded2bfbcf1e80fd12ebeb0e000b01da01a101000801da01cf01001a01da01a701010000191d150117021602310c0c010c00000012111e0f280705092c0d010202020e24000b01dc01d12af9098613a7fccba2cb08e3cff3d5c506b7feeeb69902f6c5a6c79701e0dce3f7c175dba287df35c0e0f7f1208da0c7f70ad9e097fd0aa5a4efa709d6f1fb8303b78ca58d039cfba98101bc97c6e170d096e954000901dc018bba8f03000d01dc0191fe8d5dcded2c81d11e80fd12eeb50f000b01dc01bf01000801dc01d101001a01dc01a5010100001005094230060309050102170c00000001010102022c04011305711915090c0d1026000a08b4010ed52afd098613ada0a9a1b708e683878f9906b9e08de0bd02f7abd7dab301e19a9b838575fbb8e99b35cfb18cf5209683ee930adcd6cfb10aa88cfb8309d9c4cfcf03b884a981039dec9ac501bccaffa570eefbcd55000901b5018fed8b03000e01b501a6815dcded2c8dd51e80fd12f3c90e000a01b501dbfb02000801b501d501001a01b5019f01010000119d02000ed72aff098613aff298a0ed08e79cd0ec8306bad0ddb5cf02f7def0a48101e1b8f6c8e7768bc499f935d6d997b7209ab5c1a10ade91eb8b0aa9c180f109daedf9f503b8c0aafb039ea4d3a701bce4dbc770feadff5e000901b2019286c90885d8af07000901b20192b9fb5dcded2c93d71e80fd12f6930f000a05c601dc9902000801b201d701001a01b2019c01020000000ee12b89098613bd8bc39dfb08ed9cc1bc9506bf83ebdfa902f9deeb948701e2d2c0a5d176dbfd8dcf35fba1cc8120b0ade0e70ae5b9f5cd0ab0c59e9709e1bccdb303baecb4dd03a0beef9101bde5a8f171cba9f95b000901b2019d85ff0886d08b07000901b201939ddd5dcded2cb1e11e80fd1383850c8dc912000701b201ddaf02000801b201e101001901b201118f02000601b201ed2b95098613ccf6dd9abf08f4b5fbe99106c4a7c9de9502fc91fecddb01e48ae5c89d77bcc1b28336a7928b8d20cad7d3bb0aee9d9be90ab8fdc1ab09e9b4cb9703bdd4c0b903a391c3dd01beffd2bd72a7d8a554000901b201aa9ef3088d968f07000a01b20195b95dcded2cd5ed1e80fd1392c10c97b511000701b201dee302000801b201ed01001a01b201ff01000502e2010ef32b9b098613d4ecaa98e108f882d8ffcf06c6f9b8ddcb02fdabc8aac501e4e6f899c377ece3c49d36bd8aaad320d7eccce50af2ceeef70abd99d2f509edb0ca8903bf88c6a703a4baee8301bfcce7a372d5efbb55000901b001b0ebad0890b99107000901b00194d1a75dcded2ce7f31e80fd139a9f0c9cab12000701b001dfbd02000601b001210ef303001a01b001f70101000001070081000ef92ba1098608fbcfb6968d06c9cba7dd8102fec59287af01e5c38aeae9789d85d6b736d382ca9920e581c68f0af780c2850ac1b5e4bf09f1acc8fb03c0bccc9503a5e498a901c099fc89738486d138a7eac919cca4e710b7b7e70893dc9303d485a10298e9c701958d955dcded2cf9f91e80fd13a1fd0c8c9506809902dd9701d1c16ddf31f11df7200ef909fd09b10983038101e701a5694d372321150f0b070503011310ef010101b3002d0101000100
      (by decide) ⟨912, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1201component_15Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1277,1,true⟩],1711,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_15Block39 (.nil))
      31 2156 0x13a702000db929e109861dc9cde7adc511dfaed7cec30888b890c6cd05f58fc7efc102d892daecef01cebeb6c1a96c94c18ff73194fad8d91dbfe39bcf09eacbdec509bab1b1ff08f2acecbb0393bb90d502fbb9cee901acf4e2c96e84bedd39d1cbc363000501d101dc88fb03000e01d10191d55dcded28b8b908001a01d101b901001a01d101050f86012a01040b0e12060c0c11070927190e000901d101a302000dbb29e309861dce80f5d79f11e280c6cdf90889d1daa3b705f68097c4d302d8c5f3b6bd01cedd92878b6ca4ccc0d5319ca2e39b1dc494eedd09ec86fa9f09bbe5b7ed08f3d696e10393f792cf02fbf287cb01ad8ebeeb6e94ede739da94f962000501d101deb4a103000d01d10186a5cf5dcded28bebb09001a01d101bb01001a01d101a201020000070807020c1c08193f080d070412000910bc01138f02000dc529ed09861de480bda7e111ef99f1cb87088fd1caf3c905fab3a5eead02dac5eea6c301cff6dbe3f56cf585b4ab31c0eb97e51dda8d8ea309f3af84e109c2e9d59308faa4ea9f0396a39cb102fe8ca3b501ae8f8c956ee6d9995f000901bb01ea8cdf03000e01bb0189b15dcded28dcc508001a01bb01c501001901bb01138e0200050aa901ff02000dcd29f509861df5ccf6cec911f9e1adc8df0894b7f1e6f105fdf5e4c2f502dc92d0ccfb01d0f1c9fafd6db5b2f7a331de8bc1ed1debd3dadb09f99bf3c909c8b9eccb08ffca93b7039893a49902ffee86bd01aef5fd9d6fa895c15e000901b801f3b9f703000d01b80187d9995dcded28f4cd09001a01b801cd01001a01b801fe01000604ab01d329fb09861e82e6a1cbd71281d6fac781089884cefdaf0680c7d3c2ab02ddac9aa9e501d1cddccca36de5d589bd31f483e1b31df8e8d48509fdcdc6d709ccd5fe950983c692a90399c7aa87038197b0e301afc392836fd9a2df38a7eac95e00050aac01fabbe903000e01b80195875dcded2986d308001a01b801d301001a01b801f301000604ab01d92a8109861e8fffccc8e51289ccc7c5a3089bd1ac93ed068399c2c1e102dec5e486cf01d2a9ef9dc96e95f79bd73289fc80f91e85fdcdaf0a81ff99e509d0f28fdf0987c2919b039afbaff50382c0db8901b090a6e9708aaffd5a000901bb0181bddb03000d01bb0188d0f55dcded2998d909001a01bb01d901001a01bb01e70101000012dd02000ddf2a8709861e9d98f7c5f31291c294c3c5089f9e89aaab0685ebb1c19702dfdfade3b901d38681eeef6ec699adf1329ff4a0bf1e9392c6d90a86b0ecf309d58ea1a9098bbe908d039cafb5e30383ea85af01b0ddbbcf70bbbd9b64000901b80188bfcd03000d01b801898ce35dcded29aadf09001a01b801df01001a01b801dc01020000000df12a9909861ec4e4f8bd9d12a9a2fbbeab08aa84a0ede5068de0febfb902e3ac8af9f701d59ab9e2e16fd6ffe4bf32e1dcff911ebad1b2d70a93c5e69d09e1e2d6870997b28ce303a0cbc7ad0387e684a101b2c4fa8171cee4f561000901b8019dc5a303000e01b801c0ad5dcded29e0f108001a01b801f101001a01b801bb0100050997010df72a9f09861ed1fea3baab12b198c8bccd08add0fe84a30690b2edbeef02e4c5d4d6e101d5f6ccb4877087a1f6d932f7d59ed71ec7e6ac810a97f7b9ab09e5fee7d1099bae8bd503a1ffcd9b03898faec701b3928ee771fff2935b000901d301a4c79503000d01d3018afc9b5dcded29f2f709001a01d301f701001a01d301b10101000075030f030618181301041806120612011016000706930112ab02000dfb2aa309861edae4c08ddf12b6bca6bbb908b08491bdf70692948ce99302e5ac85e9fd01d6b483bfcb70a7b8d8953386a5b3db1ed0c9d29d0a9aedf0df09e8e6f3ad099e80e0a103a2f7d18f038a80a08b01b3c5c7ab72a0d0a738a7eac963000501bb01a99de103000e01bb01a48f5dcded29fefb1e80fd1280cb0e000501bb019901000501bb01c101000801bb01fb01001a01bb01aa01000501bb01a702000dfd2aa509861edf97ceb7b912b98e95baef08b19ddb9ae1069384dcbea502e5df9eb3cb01d6d2df85ad70b7c488f3338dcdbe9d1ed4fba5ab0a9ca98cb909ea9af99b099faa8ac703a3b3d389038ab8d8ed01b3dfa3cd72b0ffb138acd5eb62000502f301abc98703000d01bb018bb8895dcded2a84fd1e80fd1282910c8c950680db02dd9701d1d31b000702f3010dfd02001a01b801a601000501b8019302000e892ab109861ef9caa4b1d512c8f9afb7b308b8b795c7dd0698a8babd9102e892b1ed9f01d88b84a7f9719888ada733b9bdfda91eefa597ff0aa58cb2d509f2d39caf09a7a288ab03a69bdee5038d8badb901b4f9cd996ca680e138dd86bf620005039601bca4d703000d01b8018cafe554d5932aa9891291cd0c8c950685ef02dd9701d3871800080399018901001a01bb019201020000128302000e932abb09861f8fc9ec829712d692dab4c108beb78697ef069cdbc8e6eb02ea92acdda501d9a4ce84e371e8c1a0fd33de86b1f31f859db7c50aacb4bd9709f9d7b9d509adf0dbe903a8c7e8c7038fa5c9a301b5fa9ac373e5859f3985af8519cca4e710c5a5a970000d01de018d93c75dcded2ac7931e80fd129ebf0c8c95068a9502dd9701d49d1b000601de01220e9303001901de01128201020000051e120513090a02010101182c0301011000000013070c2e091719170106060407020e29000a01b9010e9f2ac7098612e5fdf4b18508c5d0c0c4eb06a1ffa6e5d702ecc5c096f901dadcf3a7af72c985c5b13489f6f0ff1f9fc7aa990ab597e3b30a828fdce909b5e8d9cd03abaff4a30391f89def01b794c48f6dcfab8739b5dfd919cca4e70fd4bd810885d8af03d485a10298e9c7018e8ba35dcded2aeb9f1e80fd12adfb0c8c95068fa902dd9701d5d16ddf31f11df7210e9f09fd09b10983038101e701a5694d372321150f0b070503011311ef010101af00350101000100
      (by decide) ⟨855, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_15Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1277,1,true⟩],1621,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_15Block40 (.nil))
      21 1846 0x2132191302030f031b030204060d0e0f000b088f01159702000cd528fd09861bedd29b88b110dbb1a9ebb70bf890f9a89507ccb9aaa59905c990b8cebd02c4938e8cb301c2bed5a18565f0888b9b2ea7a6caf51be4b0e09309a1baf5b108f4878d8308b09aa9cf02fc82af8102e5b3b8c501d6b8bbc367d28ce965000501e501d19ae503001101e501ac8154d593268bd516edb30b000701e501a1f502000b01e501d501001a01e50196010200000401181e0181030710140c0d0c0c00000073011c110709071a01051811071205021027000b038a01db298309861bfaebc685bf10e3a6f6e9d90bfde4f9b99b07d08687bbd705cbe2a7cdf302c5acd7e99d01c39ae7f2ab66a0aa9db52ebd9eeabb1bf1c5d9bd09a5ecc8bf08f8a39ecd08b496a8c102fdb6b4ef02e6dce2eb01d79e888d68839a8760000501ba01dfdccb03001001ba017ee7ef54d593269ddb16f89d0c000701ba01a3bb02000b01ba01db01001901ba0115850200050b87010ce5298d09861c90eb8dd68110f0c0a1e6e70c879bcf80a507d685f88be905d095b5f7cd02c7acd2d9a301c4b4b1cf9566f0e3918b2ee1e79f851c87bdf98309ad94d38108ffa7bbf308bae4fbff02ffe2bed102e8f6fed501d8c7b2b368d585b938a7eac91ef7f4f569001001ca017fcbd154d59326bbe5178aa30c000701cb01a68502000901cb01220ce503001a01cb01eb01010000232a070804150c03181716040c12000a0882010cf929a109861cbcea9cf785118af2f7e18307e285d9ac8d05d8fbd2cb8102cbacc8b9af01c6e7c588e96891d4f8b72faaf888991cb3aeb88f09bbe4e885098daff6bf08c882a2fb0384bad29502edabb6a901db9a86ff69f8dc9d5b000501b801a8a5c903001201b801939554d59326f7f917aeaf0b000701b801ab9902000b01b801f901001a01b801b7010005039d01a902000cff29a709861cca83c7f4931192e8c4dfa507e5d2b6c2cb05dbcdc1cab702ccc692969901c7c3d7da8f68c1f78ad12fc0f0a7df1cc0c3b1b909c096bb930991cc888908cbfea1ed0385eed88302eed4e0cf01dbffd3c96aa9e9bb5e000501e501b6e7af03001201e501cf8354d5932789ff17b9990b000701e501acdf02000a01e5010cff02001a01e501a8010200000e261306131403131d03040f0312000504e901170403121d01051d070712150914040110000804e901010700810000000d8329ab09861cd2e9e4c7c711988ca2de9107e885c9fc9f05ddaee0f4db02cdacc3a9b501c8818ee5d368e28dec8d2fcfc0bce31cc9a6d7d509c38cf2c70994b493e508ced0f6b90386e6dbf702efc5d29301dcc3b1a56acac7cf62000501b801c0bdf303001101b80181f6f754d59327968317c0b50c000701b801ade302000b01b8018301001a01b8019f01010000149b02000d8529ad09861cd79cf2f1a1119ade91ddc707e99f93d98905de9fb0c9ed02cddfdbf38301c89feaabb568f2999ceb2fd6e8c7a51ccdd8aae309c4c88ea10995e899d308cffaa0df0387a2ddf102effe8af501dce5a0936adaf6d938a7eac91fc5a9950fade2f170000d01cc01828af154d593279c8517c4830c000601cc0103aea503000b01cc018501001901cc01149a01020000020d0e3c0316010d0c1c14010c13000701e20113e302000d9d29c509861d8c829ee5d911bab4c5d6cf07f7d288b38105e8e6ecc7c502d2c682e6ab01cb90b4f0cd6ab3a1e5d330aec9c5bd1d82ac908b09d68edad909a6d8dffb08dfea9ca7038cf2f5a902f5a3b48d01aa8cd6ed6c9fabd138d9c7cf63000501e101bbaae703000d01e10183faa954d59327e49d17efab0c001401e1019d01001a01e101e2010200000b0705140f0306062208240f15010e0000000a0103052c040f060354211e120303161028000a04a6010da129c909861d94e8bbb98d11bfd8a3d5bb07fa859becd505eac88bf1e902d3acb3f9c701cbcdebfc916ad3b8c78f30bd99dac11d8b8fb6a709d985928d09a9c0ebd708e2bcf0f3038deaf99d02f694a5d101aac08fb16cc089e538eadabb5f000501b501c081b303000e01b501a29d54d59327f0a117f6c70b001401b501a101001a01b501d901000601b501a329cb09861d999bc9e2e711c2aa92d4f107fb9ee5c9bf05ebb8dbc6fb02d3dfccc39501cbecc7c1f36ae3c3f7ed30c4c1e5831d8fc189b509dac0ade709aaf4f1c508e3e69b99038ea6fb9702f6ccdeb301aad9ebd36cd0b8ef38f3a3f15e000501b501c2acd903000d01b50184b69754d59327f6a317fa950c001401b501a301001a01b501d501000501b5010dad29d509861daf9b91b3a911cfc3bdd1ff08819ed699d105efebe9f0d502d5dfc7b39b01cd86919edd6bb3fcebc330e98a99cd1da5b9a8fb09e1e8b8a909b1f98eeb08eab4eed70390d384f902f8e6fa9d01abdab8fd6da2a4a1399e92ff19cca4e70fce85970885d8af03d485a10298e9c7018599f954d5932894ad188c9b0c8c9506809902dd9701d1c16ddf31f11df7210dad09fd09b10983038101e701a5694d372321150f0b070503011313bf010101b200270101000100
      (by decide) ⟨810, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_15Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1277,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_15Block41 (.nil))
      27 2231 0x1f0122111e2a011a0d0603010c0d000801d801fb02000c8d28b509861acfa297ab890ffcae8e809f0bb4a0f7dbcd07a1a0cc97b105a9ba84d5b503e6e0a7f3ef02b5e099b2bb01b9ecf5d1bd61aceeb0e32ca083d0ad1ac6b5b09b08ece7908908c1b5ba8b52000601d801eb91e8d904000601d8019bd0e3dd04000901d801e7afcd0ab086d307000501d801d4d1f778ddd96d99a724b38d1e80fd15ebbb12000701d801a7c702000601d801c11df7230c8d06001a01d801fa0100050b8901013101230c05021002240d0c00000e000806c101ed02000c9128b909861ad888b3febd1081d1ebff8b0bb883cd91d107a3d3dfd18505ab9ba3ffd903e88199db9b02b6c6cac5d701baaaacdd8161cd85929f2caed3e5b11acf98d6b708efddc7bd08c49dc5e752000601e701ec89eccd04000701e701849ca103000901e701edf5d10ab3bdcf07000501e701d5c2c37985cd6dbdb324bf911e80fd15f2d712000701e701a8d302000601e701d51df7230c9106001a01e701ec01020000460e10130129060118110e0803030301100000001a040e04081c184b13030a24000a10c2010c9728bf09861ae5a1defbcb1089c7b8fdad0bbdd7cda2d707a7a0bce7c305aded92ff8f03e9f2c4b69d02b7e094a2c101bb86bfaea761fda7a4b92cc4cc84f71adcadcfe108f48f9acb08c8b9d7b14f000601c601edbdf2bb04000601c6019cd1b103000904d40113f7ded70ab8d007000604d401d6ebb579c1bb6df3c524d1971e80fd15fdc112000701c601aaa502000501c6013cf31df7230c9707001a01c601d7010103000609870116bd02000c9f28c709861af6ee98a2b310948ef4fb850bc59cf88edf07ac86e3daeb05b1afd1d3d703ecb4a884f502b9acf6c8f901bc81adc5af62bdd4e7b12ce1ecaeff1aedf49c9908f9fc89b308ce89eee953000601bc01efadfaa304000701bc01b8a28f03000901bc0184eadf0abfbe8107000501bc01d8cccd7a91a36ebbdd24e99f1e80fd168bf912000701bc01acbd02000601bc019b1df7230c9f06001a01bc01bc0102000016af02000ca328cb09861affd4b4f5e71099b2d2f9f10bc8ffcdc4e307aeb9f794bf05b390f0fdfb02ba93a7dc9501bcbee4d0f362ddebc8ed2cf0bcc4831af6d7c2b508fcf2c0e708d0f1fac552000601d201f0a5fe9704000601d2019debdad304000901d2018bb0e30ac2f4fd07000501d201d9bd997ab9976edfe924f5a31e80fd16939512000701d201adc902000501d2013daf1df7220ca307001a01d201ae010200000b08051003291e191802030704090e1400070be901169502000cab28d309861b91a0ee9ccf10a3fa8ef7c90bd0c4f8b0eb07b3a09e87e705b6d3afd2c302bbe08a82cd01bdb9d2e7fb639e998be52d8ddcee8b1b889e8eed0982dfafcf08d6c291fd4d000601b901f29685ff04000701b9019a878703000901b90198bceb09f99a8907000501b901db9eb17b88ff6fa881258dab1e80fd16a1cd12000701b901978b02000b01b901ab01001a01b9019401000607b101af28d709861b9a878af08310a99decf6b50bd4a7cde6ef07b5d3b1c1bb05b8b4cefce702bcc6bb95e901bdf789f3bf63beafeda12d9cad838f1b9181b5890985d5e78308d9aa9dd906ccd5bec702f38e89f30299c794ed0195cab7db4ce4eeb5289cb9eb149f82ef09fcb6f5058fa0fb02dc8efd7bb0f36fcc8d2599af1e80fd16a8e90183000701bd01988f02000b01bd01af01001901bd01168702000507b201dd02000cbd28e509861bb8ecef93f910bbdaf5f2af0be1c0f8e3fd07be86b5cba105bec8fcd0e502bface7998b01bfce8adbed64aeffc2b32dcfc5ccdd1bafdcfaeb098ff4a8f908e396c6db08a0aaae8702f6b297c902e08e8fad01d3a2899b668dd7f164000501bd019793cd03001101bd01bcc954d59325c3bd16c28b0b000701bd019bdd02000b01bd01bd01001a01bd01dc01000502fe01d102000cc128e909861bc1d38be7ad10c0fed3f19b0be5a3ce9a8107c0b9c984f505c0aa9bfb8902c09398aca701c08bc1e7b164cf96a3ef2dde95e1e11bb8c0a1870992eae0ad08e5fed2b708a2fd82d302f7aa9bbd02e0ff80f101d3e5e6f766aeb68564000501c101a0ea9103001001c1017ce4bd54d59325cfc116c9a70c000701c1019ce102000b01c101c101001a01c101d0010200000107008115bf02000cc728ef09861bceecb6e4bb10c8f4a0efbd0beaf7ceab8707c486a69bb305c2fc8afabf02c1ace2899101c0e7d4b8d764ffb8b6892df48e81a71bc5d59ab109979cb3bb08ea9ae48108a6f981c502f8dea1ab02e2a8ab9701d4cbb3c166dfc3a36e000501bd01afabf703001101bd01a0ab54d59325e1c716d4910b000801bd01a701000b01bd01c701001a01bd01be0102000015b902000cc928f109861bd39fc58e9510cbc68feef30bece8f9868907c59feff89d05c3ecdacfd102c1dffad2df01c186affeb9658fc3e6e72dfbb68be91bca86edbf0998d7cf9508ebcee9ef08a8a2abeb02f99aa3a502e2e0e3f901d4eda2af66eff2ad6a000501ba01b4979903001101ba01b4a554d59325e7c916d7df0b000701ba019ee902000b01ba01c901001a01ba01b801000502f7010ccd28f509861bdc85e1e1c910d0e9ededdf0bf0cbcebc8d07c7d383b1f105c5cdf9f9f502c2c6abe5fb01c1c3e789fd65afdac8a32e8a86a0ed1bd2ea93db099bce86c908eeb6f5cb08aaf580b702fa92a79902e3d1d5bd01d5b1808b6790d0c161000501bd01bdeddd03001001bd017ddc9954d59325f3cd16defb0c000701bd019fed02000b01bd01cd01001a01bd01ad01010000159d02000cd328fb09861be99f8cded710d8dfbaec810bf69fcecd9307cb9fe0c8af05c89fe8f9ab02c3dff5c2e501c29ff9dba365dffcdabd2e9ffec0b31bdfff8d85099fffd9d708f2d3879508aef0ffa902fbc6ad8702e4faffe301d696ccd567c1dddf38a7eac91eccafc30fade2f10885d8af03d485a10298e9c77e988754d5932685d316e9e50c8c9506809903a1b301d1c16ddf31f11df7220cd309fd09b10983038101e701a5694d372321150f0b0705030113159c010201c000330101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_15Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1277,1,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_15Block42 (.nil))
      20 2183 0x1e02040e0a113717190707050102020f000903b00118f7020004000601e80119c6f1db9ea30faac49d92950af9e7cbd68f06fc87ded9db058e96df868703d3a2c3f28524000601c4010298aea8de8306000601be017fb7fb9f8d05000501b9013bbc9ff4f505001401b40107d7c997dd05000503aa010a01aa010503a5010601a501c4dbb7f904003e01a0012a0bcf03001a039b01f6010005039b01d4d591dae90bcf27f7098602a9ad9fc8c901b2b4dfdedf5dba8dca812abda98aaf19beb29fe908bfbbb5a30895e884b902dccdac9302c7eddd9f01d194e7a5018cc1a7fb45dca2b71fd8be991381f28f09faf2d154000601fb0180dd73f3936d809f22f8cf1e80fd14fbc911000701fb0196cd02000601fb018b1df71d0bcf06001a039b01bb010400001a06042e022702060a23040d0a020e00000011073318050e01010101010b070630011028000a03ab010601d40119cba4e9c7fd0fad968c91cb0afbd8f6b19106fda1a8b6c5058f87aedb9903d3f2fce5db24000601b0010298decaf09d06000601aa017fcdf3bed305000501a5013bc6beb6eb05006101a001260bd103001a03cb01ed010cbd024ce1eebcd7f70bd127f9098602a9e0b8929701b2d3bba4c15dca98fadf2ac4d194f119c2e3f2f708c0f6d0fd08979c8aa7360006029201dd89ae8d0400060297018cd9c0a545e8a2e91fddf8c71385959109fcce8f14000502ab01c7b98374878d6d938122fed11e80fd14ff9712000702ab01979302000602ab01951df71d0bd106001a03cb01b6010300000f130f4007012f010d0503040c0000001a1e160613020310081818090f2200090ab4011e0b010d010e0a1816250d010c0d000c0fa1010601f20119d48b869bb10fb2b9ea90b70affbbcbe79506ffd4bbf0990590e8ce85bd03d593eecd8724000601ce010299bf8f94d106000601c8017ff9e3fddf05000501c3013bdafbbad705001401be0107dbc596cf05000b01b901c99787c504000601b401d280eae701c5c184c309000606af019680cca504003e01a0012c0bd503001a039d01db010caf024cfca192d2930bd527fd098602aac6e9a5b301b390f2b0855deaafdc9b2ad3a1a9f519cbc7999308c3ed88b1089a84968336000601fd01de81b28104000701fd0189f0f94680a3cd1fe8eda3138bdb950a80858b13000501fd01c8a9cf74af816db8c5238ad51e80fd1586b312000701fd01989f02000601fd01a91df71d0bd506001a039d01ad01030000201c010b24191602070708010112000506f9010d1d430e0a061101090c03010c0d000a06e9010601da0119e1a4b198bf0fbaafb78ed90b858fcbf89b0783a19986d70593babd84f303d78599a88924000601b601029acff5cb9f06000601b0010180bbccdcb106000501aa013bf9d780b905001401a50107dfc195c105004d01a001270bdb03001a03da01c1010ca3024da3ed93c9bd0bdb2883098602abe0b3829d01b3ed8581ab5e9ad1eeb52ae999c9bb19d8dc92bd08c89edbbf089ea0a7cd36000601d901dfb5b7ef04000601de018dd2b9f746a4a4e31ff99cad1395c49b0a8597c514000502ba01c9d2c174eaef6df0eb239cdb1e80fd15919d12000702ba0199f102000502ba013ac71df71d0bdb07001a03ce01a00103000001070081000a000602bb0119fbd78792db0fca9ad18b9d0b90b7cc9aa7078abad3b3d30598de9b83df03dae7eede8d02ae93c6bbf1029cf1c2b8bb01b5a5aaa3f70181bf9e99d53c000501ff013cb78e8bfd05001401fa0107e7b993a505000b01f501cd9386b704000601f001d4c4f5ad01c7f1eaa101a8f7bfdb0197e88ad713000501dc0178d5adc160cdefc35aedf68f4ce4eeb546eca78f42d0ce8b38a7eac932cdae9d2fcbeed1289cb9eb2099fac11eaeb5ab1ea4d2851cc78f9719cca4e71891898d13a996a71295fe830fade2f10de6c6e50cfdb5b954002d0194013e01001b019401188d010c87024df38595b8910be7288f09865efb9692e92b958a88c719f386859108d18281db08a6d8cae12b000601f501e29dc3cb04000601f5018ee3cbf346eca78f2099fac113a996a70a8fbcb914000501f501cca4a575e2cb6ee1b723c0e71e80fd15a6f112000701f5019d9502000601f501831df71b0be706001901f5010c86010300000a5a0c0e1d1303020b090a0000001509141c181517040c0f030e04010e23000a0581010b289b09861a9689dd8cf70fda85eb87e10b9bdfccbcb30791d48de0cf059e81f982cb03decac4949102b0c6d9f5c5029f938fa5d701b6ddcfc6c30182c2efd6f95fdbdab79d3cf4c597c12bc0fac7d31a8daff7e508d9e5a7f708af90edf55f000601cb01e585cfa704000601cb018ff4ddef47b4a9bb20bad8d513bce8b30a99e1ad14000501cb01cef68976daa76fd28323e4f31e80fd15bcc512000701cb01a0b902000601cb01bf1df7260bf306001a01cb01dd01010000000bfb28a309861aa7d696b3df0fe4cda785b90ba3a4f7a8bb0796bab4d3f705a1c4b7d79303e18ca7e2e902b293bc9bfd02a0d497eebf01b7d8bdddcb01839ad0d591609c87fa952bde9af1db1a9ef6c49d08dfd296df08b4e185ad61000601e001e6f5d78f04000601e00199e9a5ab04000901e001c9f4bb0aa0cfa507000501e001d0d7a177aa8f709d8b23fcfb1e80fd15cafd12000701e001a2d102000501e0013be71df7250bfb07001a01e001bd010100001501021c02122b021b17011501030e14000901cf01179102000c8728af09861ac288ecadfb0ff4b8c181fd0baeccf7cac7079dd3ef80f305a6e895d5ff03e4eefd98ed02b4c6cfd5d102a2f5e4dbdb01b990e3809760fccc9ec92c8a8bb0e71ab9a0b6f108e8b5bcfb08bd99a8c106ccd5bec702e9dde2eb0299c794ed019b83cef74ce4eeb5289cb9eb13ddc6c70aaaf499058fa0fb02d3a98578a1eb6ce39524a1871e80fd15e0d10c8c9506809903a5f501d1c16ddf3ca31df7240c8709fd09b10983038101e701a5694d372321150f0b07050301131790010201c6001f0101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_15Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1277,1,true⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_15Block43 (.nil))
      15 1968 0xd080202150c0f2d03181209090d0e000603b6014c02221e26020d0a0809000903bc011aab020004000601d30118f7d9d9afcf0efb82cf9cc90ad7efcaefeb12000c01c10103c7fac3cff906000601bb010291c9c296af06000601b5017cad86e7a105000501b0013a83fad2a905006001ab01260bab03001a03b901aa01000503b901e78d8c8eed0bab27d3098606e6bbafd2e704feabc589c302a293e59bcd01ae8beff6fb5b98c0dce529b9d7cd8b18efb4c7ed08a591c2cf07fcbf9afd02d49588ff02bff5dfbb01cc8cd2994b0005028e01849bb31ef6a3dd12c6fbeb0991ff8904b5bbfb02bf8bb1718bff6aaebb228cab1e80fd14bacd260007028e018ce1020006028e01d71df71f0bab06001a03b30195010400000e081702190c02031606020118180d0c100000001113150201031302183003200d26000903b501120d054c13161a03130102010c0d000a03a1010601d30118fc8ce7d9a90efdd4be9bff0ad9e0f5caed06e7d4f9afd118000601bb0103c8cafcc3cf06000601b5010291f9e4a8c906000601af017cc2ff86e705000501aa013a8e99949f05006001a5012601001b01a5011a9f010d9d024af4a6b78bfb0bad27d5098604ff9c94ded502a2c6fde59b01aeaacbbcdd5ba8cc8dc329c0ffd7cd18f3e69afb08a6ccdea907fdf3a0eb02d4d18af902c0ae989d01ccb0d3af4c0005049d01909be51efbde8b12ca9eed0993cdbf04b69fdd02bfc3d7719ff96ac19d2292ad1e80fd14be9b26000702e5018da702000602e501e11df71e0bad06001902e5010d8f010300000401010245045a0c030d02180413031710170005140108050216023017061311071404010e0f000c0e88010602cd011989a692d6b70f85ca8b9aa10adfb4f5dbf306eba1d6c68f18000602b50103cabca79ed106000602af0102938acadf9706000602a9017d84e7e5b905000502a4013aacf4da81050014029f0107c586c7c90500050798010a029501050798010502900101c181a7f505000607980192cbabe30189eed3af78d5adc15da4a7bf57ddd7fb4ce4eeb544b49cfb40ab8da738a7eac930eeb9a12dfa9be5289cb9eb1f8c8d951da8d5c71d9f9da91bc9aaa319cca4e71891898d12d487f311c5f7ff0fade2f10da9e1890cc49eed5d002d01b8013e0bb303001a03a401ff010d040631090202010210030d030504010101010114054b9bf2b883a50bb327db09860581ee83de8b02a3e0c7c28501af86de8e835bd8ee9fdd29d6f7f7931980fb94a508aafeb1b708828fb2b502d68590e702c1d7c2c301cd9cd6f178d5adc144b49cfb1f8c8d9512d487f30998b8e104b8cb8302c0ecc971dbe76af9c322a4b31e80fd14c9850189000701ec018ef902000501ec0138ff1df71e0bb307001a039201ff0103000002021a0a023c0e220e0402020212000c06fb010601d90119a3d8e8d0d30f95b5a596e50aeadcf5fdff06f2bb90f38b18000601c10103ce9efcd4d506000601bb010295ac97ccb306000601b5017e88b9a2dd05000501b0013aeaabe5c505001401ab0107ccfec5ad05004d01a601270bbf03001a03c401c3010ce5024beb8ab9f1f90bbf27e70986058791e1dcf702a693dafbd901b0bf83b0cf5cb9b2c4912a82e8b69f199ba586f908b3e1d7d3088ac7d5c902d8ed9cc302c4aa978f01cef4ddf5018affe5ab44fc9fa71faceba912e7d9ff09ed96e1600005029e01c3bead72d3c36bea8f22c8bf1e80fd14ded9120007029e01929d020006029e01bb1df71e0bbf06001a03d901e1010300001602101b44030618020313010c12000903eb0119930200040006029f0119b9d8b0a1950fa2ced093f30af493cbc58906f8bb81c39d18000602870103d1b199978306000602810102979dc2a7b506000601fb017ef692c0bb05000501f6013b9dc4af9305001401f10107d3cd98eb05000503e8010a01e7010299c794ed05000601e201c3f5ebaf01a8f7bfdb0194e6a2d90e000501d30178d5adc15ed8adad598782a14ce4eeb545b8a1a141a7a3e538a7eac91c003501bb01320bc903001a03bc0192010405010109071010040503041012030402020101010116054cad8990e3bf0bc927f10986058bc4f086d102a893d5ebdf01b1d8cd8db95d89ebb7e72aa7b0eae919b19da6bf08bb89e2950891cbf2ef02db99a6a502c6c4b2f901d0a8e3e3018bf8defd45b8a1a11fc88f8f12f8898909f5e097750005028101c5d7eb73b7a56cc7f922e6c91e80fd14f0df12000702810194fb020006028101ed1df71e0bc906001a03a701c9010400000d010e0c280815011a180d0c0c0000000703180c0c2905010613092403010e24000a0386010601de0119be8bbecaef0fa5a0bf93a90af684f6a08b06f9d4cba08718000601c60103d281d28ad906000601c0010297cde4b9cf06000601ba017f8c8ae08105000501b5013ba7e2f18905001401b00107d4f6c39106ccd5bec70a004d01a6012801001b01a6011989010cc7024cbaa2bbe0cd0bcb27f30986058cb5bfdbe302a8c6eeb5ad01b1f7a8d39b5d99f6e8c52aaed8f5ab19b5cef9cd08bcc4fdef0892fff8dd02dbd5a89f02c6fcebdb01d0cce4f9018c90f7a745c4a1d31fcdc9bd12fbac8b09f7bbd5058fa0fb02c6909173cb9f6cdadb22eccb1e80fd14f4ad0c8c950680990395c101d1c16ddf39f71df71e0bcb09fd09b10983038101e701a5694d372321150f0b07050301130cc4010301aa00150101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_15Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1277,1,true⟩],1383,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_15Block44 (.nil))
      20 2479 0x109131e181101042b0316010c0d000a03aa01e9020003000601dd011885a8e4f3ab06000601d7010aa6ecf4b1b706000c01d10103b7cefc90bd06000601cb010287e2cabd8b06000601c50177f2d0b38505000501c00137f9e1a0ad05001401bb01079daed2d505000503aa014c01b101280af703001a03d301e8010eb702488ffaaeda810af7279f09860eb6b289abcd06c7a2b2e5a304e7bbade3ef0297e0e6a1e101a7eda3e18757f698e9d927fbc5bbd717fda9d78107ff8df2ab07d7f682d102c7fcd69b02b4ba9bc701c4e4b3dd78d5adc141cc919f1de8b6b111f1edb708e8888d04a19a8702b3d3d56d859b66c6c720eff71e80fd13dce10182000602a20102fec503000502a20136d31df7200af707001a03cd01b4010400007002010102021503051318160215110a02140102141a000903c7011ca50200040006028601189ba8acc3ed0ec3cbb4a8db0ab0a3c9f8c112000c01f40103bae198d2eb06000601ee010289d3f5988d06000601e80178e0a9d0e305000501e30138acf9e9fb05001401de0107a3fda69305000506d1010a01d4010506d1010501cf0101bab2d4b705000606d1018dc8a991018591f308000510db015a8b8ec554dcec9908000506d1018893993e90f1bd07003501ab013101001b01ab011ca4010e930248d1f985cbc70b8127a9098606cda2a3b5b504ebeebc8dc90299e0e191e701a986edbdf158c6d1ddaf28a08df0a11893a1f6c70886b5fced07defa9ff702caa8dffd02b6d4b7b101c698b9cb52000501e6018893991e83da9712829cc108f0909b04a58cf102b5ed936de8fd67a4b1218e811e80fd13eee726000701e60181a302000601e601851df71f0b8106001901e6010e92010400000c03051d05121108260919020c0b14000b10dd010601d30118ba8e90e7e30ed688bda4d50abdbcf4f5cf12000c01c10103bf94a6fcc506000601bb01028ca5e497c306000601b50179f9f3adcd05000501b00138f4cfb7b505006001ab01260b8f03001a03c801cb010df10249aeaab2b7a90b8f27b7098606d5d5a7bf9b04f282e9e1c7029cc78d958901aaddeea69f59b7a1b2c128d3a6b9ef18b1fdbca90890d4bee307e8e6c8f902cdccedd302b9dfc4df01c894c1e551000503d701dc95f71ea9f2d9129991cf08fbb59504aac79f02b8f79d6ef4d368a7df21b88f1e80fd148889260007029d01858d020006029d01cb1df71f0b8f06001a03d701e5010300000b660b180c09050c0a030a10000a0dd00106029d0118c2f4adbb970edbac9ba3c10ac19fcaabd312000c028b0103c0b598e3f1060006028501028d86a8bbf706000601ff017aa5e3ecd905000501fa0139898cbba105001401f50107aff1a2e905000503e2010a01eb010503e2010501e60101bce3ba9505000703e201afe7c30186ebce8f08000503e2019eb69f55e7b1db4ce4eeb542f496db3ef6be8713000503e201e5a2c103003501ba01330b9303001a03e201b3010404130219050b02061b01010e010101100549c8dd88b1c50b9327bb098606d888baf8ef04f3e4898beb029dadbea8a501ab9ba5b1e359d7b893fd28e1f6cef318bae0e2c50893caf69707ebced4d502cec4f1c702bad0b6a301c8dcc49178d5adc142f496db1eb4e7b5129fd7d308fed28104ac8ee302b9e7e96f9cc768cda321c4931e80fd148fa5018b000802a8019901000602a801df1df71f0b9306001a03e401d9010300001202060a040c0602481602180606080202011218000909f1011ba70200040006029f0118c7a7bbe4f10eddfe8aa2f70ac390f586d512000c028d0103c185d1d7c7060006028701028db6cace910600060281017abbdc8c9f05000501fc013993aafd9705001401f70107b19acd8f05000506c1010a01ed010509ee010501e80101bd85a98305000609ee018fc9c3e5018783e6b978d5adc15baee5a955f6e48d4ce4eeb54380978d3f81e38138a7eac92fedebf729003501bc01330b9503001a038a01a60115040402140d17040203160701020c030101120549d5f6b3aed30b9527bd098606d9a284d5d904f4d4d8e0fd029de0d6f1f301abba80f7c559e7c3c4db28e99ed9b518bf92b5d308958691f107ed82dac302cf80f3c102bb88ef8501c980c5a762000501ce0180978d1ebaa1e312a2fad50980a0b704acf2c502baa08f6fb0c168e08521ca951e80fd1492f326000701ce0186df02000601ce01e91df71f0b9506001a02f901d3010400000006000601d30118d08dd8b8a50ee3a1e8a1e30ac6f3cabcd912000c01c10103c2a6c3bef306000601bb01028e978ef2c506000601b5017ae7cccbab05000501b00139a7e8818305006001ab012601001b01ab011b8f010dcd0249f0a989a8ef0b9927c1098606dbd5988fad04f6b5f88ba1029ec788858f01abf7b883895a87daa69728f7eeeeb918c7f5dbef0897fcc9a507efeae69f02cff8f7b502bbf9e0c901c9c8c7d352000501db019897f11ec596bf12a9c0d90983bda304aeba8902bb90db6fd8b56985c921d6991e80fd149a8f26000701db0187eb02000501db0137fd1df71f0b9907001a038601c7010300001aed020009000601dd0118dda783b5b30eeb97b5a0850accc7cacddf12000c01cb0103c497ee99f506000601c501028fa7f5a99306000601bf017ba9b5a9fd05000501ba0139c6c3c6e505001401b50107b7e9a0cd05000503ad014c01ab01280b9f03001a03ca01ec010db9024a97f58aa0990b9f27c7098606dfa1f5a5eb04f987e78ad7029fe0d1e1f901acd3cad4af5ab7fcb8b1298de78dff18d58ad599089cae9cb307f486f7e902d1acfda302bda38aef01cab4cb9551000503ca01bc99871ed5c5c912b3a9df0988a8c504b0e5af02bcb9cd7094a369bdef21e89f1e80fd14a4f9260007029f0189bd020006029f019b1df71f0b9f06001a03ca01b601040000030a01010161030a024c16082f320e00000006090901182a1b030311170514050e26000a03a7010601fa0118eef3bcdc9b0ef5def19ddd0ad48cf5b9e712000c01e80103c6d9d1e8cd06000601e2010290e8fdf1fb06000601dc017c8196a89505000501d70139efbdcebd05001401d20107bd8ec9e506ccd5bec70a000a01c8010299c794ed05000501c30101bfb68ee101a8f7bfdb0191b182970188ddc1b378d5adc15cc28d831c003901ab012e01001b01ab011abf010da1024accdab694d10ba727cf098606e4889c999304fccaa5df9f02a1adb488b101adceb8ebb75af8a9fba929ab87b88718e6d1a1d108a29b8b9b07f9d78fa102d39d858b02bf84edf701cbc4cfed78d5adc143ec9acf1eebaf8112c0b5e7098ee29d04b3f4b702be9ae570e48b6a88f72280a71e80fd14b3b10c8c95068099038bd501d1c16ddf38c31df71f0ba709fd09b10983038101e701a5694d372321150f0b07050301130d9f010301af001f0101000100
      (by decide) ⟨691, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_15Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1277,1,true⟩],1305,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_15Block45 (.nil))
      21 2302 0x1000601e20116baf9d1f4ff06000601dc0109d08fc7d6db06000c01d601039adac2c7c906000701d001f6b6a7f7df05000601ca017081b587f105000501c50134a2e5c7f905001401c00106e0c1b98105000509da010a01b6010509da014201b1012901001b01b10123af0111db0243b0ecf5defd0a9b26c309860dbcfc97c699069089f3b79704befedd97b30285adfbe7dd019ce8b0d7eb52928da7f525ab91d7fb16b3bde7fd07bbe9f7ff07979bf58d02b2b3fcaf02a095e8ab01b7ebfde958000501fe01a3ffa31bedb9ed10dba2db089df0d903fdaceb029fb68165efaf5fe7ab1edb9b1e80fd12b6dd08b09306809902e5b12f000601fe01871c93200a9b06001a03af01d70103000068060604280303010118181d130d0a0215000610b4011a1b06060c090d1a0e071b010c0d000e16e3010601d30116d5aca7ef9b06000601cd0109dbb7c7f8e706000c01c701039ebd97fdcd06000701c101f8d7f4e4fb05000601bb01718586c59505000501b60134e09cd3bd05006001b101260aa703001a039d01a5010005039d018084f7cdd10aa726cf09860dcce7b1c2dd0697a3ade49304c4a2bb969f0287e18fa1b1019ea0d5fab752f2d1cca925d782978716cde7dad107c4cd9e9b079fd498a102b59c888b02a2e8bcf701b9c484ed51000501ec01ec81cf1c8e988110eef4e708a7c79d048283b702a287e566e78b60d7f71effa71e80fd12ccb126000701ec01e8d502000601ec01c31c93200aa706001a039d0192010300001b01020101021a09030b012c1207032402040403141a000a10b0010601d30116d9dfb698f506000601cd0109dda8f2d3e906000c01c701039f8dd0f1a306000701c101f98896f79505000601bb01719afee4db05000501b60134eabb95b305006001b1012601001b01b101228f01119b02448d9ea2cadf0aa926d109860dcfb9a0c2930698bcf7c0fd04c5938aebb1028894a7eaff019ebfb1c0995382dcfd8725deaaa1c916d299addf07c688b9f507a1889e8f02b5d88a8502a3a0f5d901b9e8868378d5adc13df882811c93d2af10f297e908a995d30482e79902a2c08b66fb8560ead91f85a91e80fd12cfff0183000701f001e99b02000601f001cd1c93200aa906001901f001118702000510bc010601f50116e6f8e1968306000601ef0109e2fcf2e4ef06000c01e90103a0fefbcca506000701e301fa98fdade305000601dd0171dce7c3ad05000501d801358996db9505001401d30106eddedffd05000503a8010a01c9010503a8010501c40101afc6939901a8f7bfdb0185a9e29f7db28ddb13003d01b1012d01001b01b10121cf0110e90244b4eaa3c2890aaf26d709860dd7aeedc0b5069c89d4d7bb04c7e4f9eae70289adf1c7e9019f9bc491bf53b2ff8fa125f4a2c18f16dfaea78907caba8d8307a5a4afd902b78c8ff302a4ca9fff01bad489c578d5adc13e9c83971ca481b910fc80ef08ae80f5048592bf02a3e8fd67b6f361a2ff1f97af1e80fd12dae90183000701e401eaed01d1c1679b33eb1c93200aaf0e001901e40110e7010304000606df011f8d020004000601e20117b1ddd4dafd06000601dc010a8383c8f09106000c01d60103abd6c2fadb06000601d0010280cdc1e39d06000601ca0174d1e3dbd305000501c50136b79dbbeb05001401c00107849daf830500050a8b010a01b6010299c794ed05004201b1012901001b01b1011f8c010fc902469598fe90f70ad126f909860e849eccb6cb06b0bcba81c504d6dfc4929902909493ab9701a3a5d8b3c155c4c0cbdf26f0cbf3f117a9faabf707e3a8e3fd07bd9993a702bf88b18d02ac89e58101bfb89dbb78d5adc13fe889e91d80e1c711b3d49108c9b68b0492b2c102aba6836a8a8d63e2811ffdd11e80fd1398970183000701eb01f49302000601eb01951c93200ad106001a039c01c601040000060a120303051201150318041424010704011218000703b0011edb020004000601d30117bef6ffd88b06000601cd010a88d7c9819706000c01c70103adc7edd5dd06000601c1010281dea899eb06000601bb017593ccbaa505000501b60136d5f981cd05006001b101260ad703001a03b301da010fb50246bce4ff88a10ad726ff09860e8c9499b4ed06b48997988304d9b1b391cf0291addd888101a481eb84e755f4e2ddf92786c493b717b78fa5a107e7dab78b07c1b5a4f102c0bcb6fb02adb38fa701c0a4a0fd5700050282018c8aff1d9190d111bdbd9708cea1ad0494dde702accef56ac5fb649aa7208fd71e80fd13a381260007028201f5e5020006028201b31df7200ad706001a03b301ad010400000308021304012d020117140518020a01070512000000110a2d061f0a0414040e0d0606030304102c000703af010107008100000007000601d30117cc90aad59906000601cd010a8eabc9929d06000c01c70103afb998b0df06000601c1010282ef8ed0b906000601bb0175d5b598f705000501b60136f4d4c7af05006001b1012601001b01b1011ea9010f9d0246e4b0ffffcb0add278509860e9489e6b38f06b7d5f4aec104dc83a291850292c7a6e4eb01a4ddfdd68d56a584f093279cbcb2fd17c4a49ecb07ec8c8a9907c5d1b6bb02c1f0bce902aedcb9cd01c190a4bf580005028601b08c951da1bfdb11c7a69d08d38ccf0497898d02adf7e76b81e964d2cd20a1dd1e80fd13adeb260007028601f7b7020006028601d11df7200add0600190286010f94010300001c04120604182e020a2d0709011300071401070607040217090a0659091402010e0f000c0392010601dd0117dddce3fc8106000601d7010a95f0f3fea506000c01d10103b1fafbffb706000601cb010284b09799a106000601c50176ad96978f05000501c001379dcecf8705001401bb010791bad5ff06ccd5bec70a004c01b1012801001b01b1011deb010ef902479996abf4830ae5278d09860e9ed1a2b0e706bcbc9ba1e904dfc5e0e5cd029494898ba301a5d8ebed9556e5b2b38b27b9dcdd8517d5eaeb8307f1f8f98107cba1cdf302c3e0c4d102b0be9cd501c2a0a99778d5adc140e08ddd1db7a99311d4b2a508d9c6a7049a989502afd8ff6bd1d1659dd520b9e51e80fd13bca30c8c9506809902f9cf01d1c16ddf35f91df7200ae509fd09b10983038101e701a5694d372321150f0b07050301130ef5010301b5001f0101000100
      (by decide) ⟨652, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_15Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1277,2,true⟩],1881,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 242 0x11930201000011830800050601fb0100053301f30271022e061504110e290a0b040c0510f11200055301dd020549010b0d2708050904040102010e1100052401d90100050601c70100056001c5020601150201062a160119180706060402100502000010ab02021c0201260901090c03300a020d0e0510a92c00055201a5020c041a440627090f010503010c0510a302010619162004070635090404010101011005040000109b2a00050601950100052301910271031c0f060102290403180e0505100404011205108f02030000108f1e000506018b0201000010810700050601fb020100000ff102010900430101000100
      (by decide) ⟨940, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1201component_15Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1277,2,true⟩],1741,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_15Block47 (.nil))
      36 228 0x13830200050601f70100050601eb0100050601df0100050601bf0100050601b50100051f01ad02131f020e350301111b0503060e020e0512ab0203000012ab1a00050601970201000012850700052001f3021106032d011a090f2a060c01040203010101121500053f01e50100052101cd020106012321045e0e050601111f031105100511cb0203000011b91c00051e01b102080d011608160227092c040d0401061100073201ab0201000011a9020e03091830280f0c120901020c1500051801a302080d1f110710130c28150103010601011005020000119f02011b00450101000100
      (by decide) ⟨870, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_15Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1277,2,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_15Block48 (.nil))
      35 365 0x15d50200051f01c3021c102c1a03021918020a020307010e0515c11400052901bd0100050601b10201000015a10227080118041003012d02010e0703160204151205159f02030000159b2400050184011803187708190621010c0c0110051599020703041017051008480c010406020e05159702050000158b02130c031009192b051818020b04030401100502000014ef4100051f01bb020218041103074146022c04030f070e0514b90203000014ad0201000014a3021c1008092717070e1e0a04090c0514a10219440a2f01070402080102010c05040000149f4500053501e702071b0b0d18181811070a030403010202100513e31600053501dd02041a081331100c160b0304050c0502000013d91500050601c30201000013ab020b053c09171016022a070a0513a91600051d01a702180414080f2a0402012f0104080104010502120513a302030000139302161e0c030910081304013005070507011005138f02033500450101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_15Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1277,2,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_15Block49 (.nil))
      36 417 0x199902181811062e1a050f05030801020b0e051914000502f501198f02103901061b0f10061a020b0c0c1000053501fd0203060a0f1502010204127615051404120205120518f70203000018f3020e02012f01182903031306020b010a01103000054701e10206141c1a2a0c0902011a11060c0518df02340a1e0413051816010113051802020901040601140504000018c70275011a0810180f08011719020b0502020201120502000018930205042b040274081e0c1a020c08030e0518915b00054e01e3020c0310122010110501250c0e0a010e0517e1021404122f1c0b0c030118020b0b010e0504000017c3020100001795020e080215010204130129040312200a020405010114051793020300001781021a0d1f165c1a121c040414010c0516fb6000051901f1021a060814130108110318141e0a0d0e0516ef1400052f01dd02042333050710220a010108030c0502000016c102060116110305011415150a18040e0601100516bf2a00051f01b302010000169902051d042305150205080f01250b010e05169502030000168d0201000015e102012800450101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_15Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1277,2,true⟩],1319,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_15Block50 (.nil))
      36 2292 0xaa726cf098601e1c6a3d39a8d4b97b6c6b3af48a6eaf6819d188cf8fcd5df16d5aca7ef9b0ebafbe4b3b92c000701cb01e8fecc91930298b9c5c1fd01a8a2c3a7cb52f2d1cca928889c9bdb16cde7dad10881d2b8df07c4cd9e9b02b59c888b2f000701cb01c484ed03000501cb01ec81cf1c8e988110eef4e70b000601cb0183b702000501cb01e78b63c4891effa71e80fd12ccb10e000701cb01e8d502000601cb01c31c93250aa706001a01cb01b101010000000aa926d1098601e1f286fdace34ba682a9e4a148b4ef94bbd31891cfdc93f116d9dfb698f50ebde3848bf731000701ce01e9f6ac83fd0298effcdef301a8c397d2c55382dcfd87288fffc4b516d299addf088399c0f107c688b9f502b5d88a852f000601ce01b9e8868378d5adc13df882811c93d2af10f297e914000501ce0182e79902aacc9b66fb8563c4891f85a91e80fd12cfff16000701ce01e99b02000601ce01cd1c93250aa906001901ce01229b0101000021db02000aaf26d7098601e2f5b0fbe4e54bd1e5d3f6f748defbefeaf5189fd3facea716e6f8e196830ec698e395b135000701ce01ecddcbdcbb029a93a2b5d501a9a594d3b353b2ff8fa128a7a9bec316dfaea7890887eed9a707caba8d8302b78c8ff302abafdf8901bad489c578d5adc13e9c83971ca481b910fc80ef08c6ece3048592bf02aacc9b67b6f363c4891f97af1e80fd12dae964000701ce01eaed01d1c1679b33eb1c93250aaf0e001901ce0121da010200001f9702000ad126f9098601e8ddc9c8a29b4dc9ededb6894acdc3f5cc8b18ef96d1eed917b1ddd4dafd0ef5f3fdf5cf35000701ce01fcd1a9fcc502a1b0cda1ab01add0aeadcd55c4c0cbdf29abc1f2bd17a9faabf708a2a6e3d907e3a8e3fd02bf88b18d02ac89e58101bfb89dbb78d5adc13fe889e91d80e1c711b3d49108c9b68b0492b2c102aba6836a8a8d63e2811ffdd11e80fd13989764000701ce01f49302000601ce01951c93250ad106001901ce011f96010200001ee502000ad726ff098601e9e0f3c6da9d4df5d197c8df4af7d0d0fbad18fd9af0a98f17bef6ffd88b0efea9dcff8935000601cb0104ffb8c9d58302a2d3f2f88d01aeb2abaebb55f4e2ddf929c2ebeccb17b78fa5a108a6fbfc8f07e7dab78b02c0bcb6fb02adb38fa701c0a4a0fd78d5adc1408c8aff1d9190d111bdbd9708cea1ad0494dde702accef56ac5fb649aa7208fd71e80fd13a38165000701cc01f5e502000601cc01b31df7250ad706001a01cc01e401000506b9010add2785098601eae49dc5929f4ea1b4c1dbb54ba1ddacaacf198b9f8ee3c517cc90aad5990f86dfbc88c32b000701cf01829fe9adc102a3f798ceef01af94a8afa956a584f09329da95e6d917c4a49ecb08abd194c507ec8c8a9902c1f0bce902aedcb9cd01c190a4bf39000601cf01b08c951da1bfdb11c7a69d08d38ccf0497898d02adf7e76b81e964d2cd20a1dd1e80fd13adeb26000701cf01f7b702000601cf01d11df7250add06001901cf011eb3010100001df502000ae5278d098601ec93aaeddcf74edbe3cf9efd4bd9eea694a7199dfa8cdc8d17dddce3fc810f91fcbaeabb35000701cf0185fee8f8e902a5d0f5c2c701b096f9db9156e5b2b38b29f9a389c117d5eaeb8308b1edb58d07f1f8f98102c3e0c4d102b0be9cd501c2a0a99739000501cf0140e08ddd1db7a99311d4b2a508d9c6a7049a989502afd8ff6bd1d1659dd520b9e51e80fd13bca327000701cf01f9cf02000501cf0135f91df7250ae507001901cf011df402000501cf01f102000af7279f098601ef9da8e984fd4fdf8dcdd6ff4cd894b8a28d19c886e88baf1885a8e4f3ab0fab9dd886e92e000701cf018eb4c882a302a9bae6c6ed01b2bcf0dddb57f698e9d92abfa0f7eb17fda9d78108bfecfeaf07ff8df2ab02c7fcd69b02b4ba9bc701c4e4b3dd39000501cf0141cc919f1de8b6b111f1edb708e8888d04a19a8702b3d3d56d859b66c6c720eff71e80fd13dce127000601cf0102fec503000501cf0136d31df7250af707001a01cf01f0010200001cad02000b8127a9098601f0f899bbe2ab50a888becbb94d9ea9d0c69b19dfb8c5c289189ba8acc3ed0fb9a1f6c19f34000701cc01938ba7c0b502abcafad7bb01b3e096b4bd58c6d1ddaf2ae691c3ad1893a1f6c708c7d0a7890886b5fced02caa8dffd02b6d4b7b101c698b9cb39000601cc018893991e83da9712829cc108f0909b04a58cf102b5ed936de8fd67a4b1218e811e80fd13eee726000701cc0181a302000601cc01851df7250b8106001901cc011cac01020000000b8f27b7098601f3aad0e2e585518e9af6a1d74e80c7a5df951a8097e1f58718ba8e90e7e30fccf4d4acd132000701ea0199d1c6e49b02aec7fda1f501b5c4e4e19359b7a1b2c12b9cc8e0a318b1fdbca908d2c1e0870890d4bee302cdccedd302b9dfc4df01c894c1e539000501ea0142dc95f71ea9f2d9129991cf08fbb59504aac79f02b8f79d6ef4d368a7df21b88f1e80fd14888927000701ea01858d02000601ea01cb1df7250b8f06001a01ea01d3010100001bbb0206080406150f0b011c14131d020f070110051bb7020300001baf02000b9527bd098601f4adfae19d8751b9fea0b4ad4eaad4818eb71a8e9c80afbd18c7a7bbe4f10fd5aab3b68b09b3ebc781bd059cb8e6bcd902afeba2f8d701b6a6e1e28159e7c3c4db2bb3f2dab118bf92b5d308d796f8bd08958691f102cf80f3c102bb88ef8501c980c5a70180a6dfcd4380978d1ebaa1e312a2fad50980a0b704acf2c502baa08f6fb0c168e08521ca951e80fd1492f30c8c950680990386df01d1c16ddf37e91df7250b9509fd09b10983038101e701a5694d372321150f0b07050301131bae010200001b9701f100050601f3020100001ac702030205180e0901021105483030020c08020112050200001ab1020d0304180a0e0429140501190211050110051aad0208041506033018121d0b03040102040110051aab020500001aa7021a0c09022a1804180325010403040e051aa1023e0505180b0c01260306011818020b010503020114050400001a87020b18043008101121020f05010c051a83020e0a1104290a14150228020902010e051a810205000019c9020f0d1404260514093002080c01020e0519c7020301bf00450101000100
      (by decide) ⟨659, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_15Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1277,1,true⟩],1279,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_15Block46 (.nil))
      16 2079 0x1008011801180c09170c1013030f0304041100070ded011a0504192d01100603010e0a240404051011000d0e8d0126a3020004001201d80109b5dcf1dcbf06000c01d2010391f4a5f49506000701cc01f192c9f8f305000601c6016dcea1ce9d05000501c1013393baad8505006501bc012701001b01bc0126a201139b0241f88a9c87b909ff26a7098615fdae89ad930d988285cea505ffa3eba3cb04b2d681efb701ffe1a3e1990199baaf878f50b0edfdd124c4e0c4df15f686dcb907a7acf4930783c3a38906cdfee8ed02abebe1830299ffcdcf01b3f3edb551e39abb3bfbf9e71ba188e910adb8bf0887a6e503f2b88f0299a1ed63d8835de0cf1e86ff1e80fd1284990899970681b302dddd01d1eb679b31fb1c932209ff01a3001901e601139102000514cd010b01001001ec0109b9bfc792c306000c01e60103939597dbc106000701e001f1f38e9da705000601da016dfa928da905000501d50133a7f7b0f105001901d0010503c1010a01cb010503c1010501c60101a9dd8ca505000503c1013d01bc012b0a8303001a03c101e90112f7024292bcf281d50a8326ab0986168694a680c70d9da5e3cd910681d6fedd9f04b4b7a199db0280c7d4f4b50199f7e692d350d184df8d24d3b0d9e315feea82d507aaa3abc70786abaee506d0d1bdb902ace3e4f7029af0bf9301b4bbefe15283f8cf3c93facb1babfdc510b3fec3088ac3d103f3ffd3029a92b963fff75e86931e93831e80fd128bb5089cbb0683e702dee901d2bf679b328f1c93220a8301a2001a03bc01f40100050ae001020202020217011505160e0a13020f1f020312000c07b7011201ec0109bf93c7a3c906000c01e601039586c2b6c306000701e001f383f4d3f505000601da016ebbfaebfb05000501d50133c6d2f6d305001401d00106d4cdbcab0500050dfe010a01c6010299c794ed05000501c10101aac2d8ef01a8f7bfdb0a003d01b7012b01001b01b70125950112cd0242ba88f2f8ff0a8926b109861693add0fdd50da59bb0cbb30685a3dbf3dd04b7899099910281e19ed19f019ad3f8e3f95181a6f1a724e9a8f9a9168bfefbff07aed4fed5078ac7c0af02ae97eae5029c99e9b901b5a7f3a35e000501f601b7fbe11bbcaccf10bde7c9088faef303f6aaf9029bbbab64bbe55ebeb91ea5891e80fd12969f08a1b106809902e0bb2f000601f601ad1c93210a8906001a03ad01ca010300001406020202010102180e06012e031901180d08020101161c000903f90124fb020004001201d80109c184f1fecb06000c01d2010395d6fbaa9906000701cc01f3b496e68f05000601c6016ed1f38bc105000501c10133d0f1b8c905001401bc0106d5f6e6d105004c01b701270a8b03001a03f701fa0112c30242c7a29df68d0a8b26b309861697e0dfa7af0da7ed9fcae90686bda5d0c704b7f9dfeea3028294b79aed019af2d4a9db5191b2a28524f0d183eb1690b0cf8d07b0909aaf078bfbc69d02aed3ecdf029cd2a29b01b5cbf4b95d000502c001c3fc931bc1e6fd10c18acb0890fda903f78edb029bf3d164cfdf5ed19b1eab8b1e80fd1299ed08a38306809902e1812f000602c001b71c93210a8b06001a03f701bd010400001003010101011819021104010b030a141c1217000542010000001107020117060f020218270815100306030112160007360104060101020101021a2608021402022b011a02011415000625011845020159020202011601012a1a10020604011414001009dd011201d30109c6d8f28fd106000c01cd010397c8a6859b06000701c701f4c4fd9cdd05000601c1016f93dbea9305000501bc0133efccfeab05006001b7012601001b01b70124ab01129d0242eeee9eedb70a9126b9098616a4fa8aa4bd0dafe2ecc98b068a8a82e78504bacbceedd90283ae80f7d7019bcee6fb8151c1d4b49f2586c9a3b1169dc5c8b707b4c1edbd079097d7e702b087f2cd029dfbccc101b6b7f7fb5e000501e801e7fda91bd2968710caf3d10895e8cb03f9ba81029d9cc3658bcd5f89c11ebd911e80fd12a4d708a7f906809902e2d32f000601e801d51c93210a9106001901e801129501030000100406091908100c0b16031815100b011017000a06b8011201d30109cabbc7c5d506000c01cd010398e997ecc706000701c701f5a5c1c19105000601c1016fbfcca99f05000501bc0134848a829705006001b701260a9503001a03ac01f9011285024389a0f4e7d30a9526bd098616ade0a6f7f10db586cac7f7068cbd96a0d904bcacee97fd028494b28af3019c8c9e86c551e1eb95db259599b8b516a6a8eed307b7b8a4f10792ffe3c302b0fff6c1029eecbe8501b6fffaa778d5adc13cfffe8d1bdd8ae310d1b9d5089985b703fb81c5029e8d8f65b3c15faf851ec9951e80fd12abf308ab9d06809902e3df0191000601f501e91c93210a9506001a03ac01fc0103000004010f0b0101181835130c06030102011016000903990123e1020004001201dd0109ccacf2a0d706000c01d7010399b9d0e09d06000701d101f5d5e3d3ab05000601cb016fd5c4c8e505000501c601348ea8c48d05001401c10106ddeee4b506ccd5bec70a004c01b7012801001b01b70123e00111f5024396ba9fe4e10a9726bf098616b293b5a1cb0db7d8b9c7ad068dd6dffdc304bd9dbded8f0284c7cad4c1019caaf9cca751f1f6c6b9259cc1c2f716aadac1e107b8f3c0cb0794b3e9b102b1bbf8bb029fa4f6e701b7a3fbbd78d5adc13d8bfebf1be2c59110d4dcd7089ad3ed03fbe5a7029ec5b565c7bb5fc1e71ecf971e80fd12afc108acef06809902e4a501d1c1679b32f31c93210a9709fd09b10983038101e701a5694d372321150f0b070503011311f0010401bb00170101000100
      (by decide) ⟨639, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_15Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,2,true⟩,⟨1277,1,true⟩],1881,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 258 0x11930201000011830800050601fb0100054c01f3022c21010207010f170101181b14020e0510f11400052d01dd02060b0f1d1701182f0a0705040c0f00053501db02180d09022f0108230c0a0c0007018701d90100053901c70100056201c5020613050748171f030801030102010e0502000010ab020801040b1f0614600f080108101c03090c01120510a92e00054e01a50219030f2003020408540a060601020e0510a302051417010b011f04191b060707020e05040000109b2a00050601950100051f0191021c041424053717040b03050101010e05108f02030000108f1a000506018b0201000010830700050601fd020100000ff102010900430101000100
      (by decide) ⟨940, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_15Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,2,true⟩,⟨1277,1,true⟩],1741,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_15Block53 (.nil))
      36 274 0x13830200050601f70100050601eb0100051f01e1020f08053a20062d020908060101010e0512df1400052301bf0100050601b50100051d01af022c2f050b05030928090107080c0512ab0203000012ab180005060197020100001287021904111b182b0104040f01050c0512851800053501f3020706300512021204013109010e011000063b01e70100051f01cf02050c0e06041c10047438050708010e0511cb0203000011b91a00051c01b1021514080e281131030105030505031000061c01ab0201000011a902050d1e01151b170d2409040307021600061601a302180c010802052b29080301050c040e0502000011a102041004181602180e0a300d03060101011005119f02032e00450101000100
      (by decide) ⟨870, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_15Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,2,true⟩,⟨1277,1,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_15Block54 (.nil))
      35 373 0x15d50200051f01c302070f020c0c142f050c04130f080f0e0515c11400052501bd0100050601b30201000015a10217250d0a0e1301041419030212050e05159f02030000159b02020a0220030c07121701141c02100403100515990211060117141d0b0c19070c05090705041005159702050000158b020c190118020a046012041b0714040202140163000501850114ef0200052101bd02190c0c041a0e0417010c0c17060d0601100514b90203000014ad0201000014a302351319030123050b0e080a0514a102300c08030114080d04020112100e020205101205040000149f4b00053501e7021905161b26150a250a060a0513e31000053d01df02090403020101170d0c027220080c18061003120502000013d91b00050601c50201000013ab020c0d03042a1e140126110e070c0513a91800051b01a7020f030630041811070d1b0305090a0501100513a302030000139302020c180b08041917011104021909070206011205138f02033500450101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1201component_15Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,2,true⟩,⟨1277,1,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_15Block55 (.nil))
      36 634 0x199b02000bc927f1098601ee96f3f6958f4fb2a6d287854cad8990e3bf47e7b7a683fb19b9d8b0a19517f7e7e281a90fa2ced093f306f8bb81c39d0490addef6f902a893d5ebdf01908cbce6a14bbdb290ff2aa7b0eae914caf6b39708bb89e29506eea7bbdd02db99a6a50299c794ed0194e6a2d94ce4eeb525ea85d712f8898909f5e097058fa0fb02c5d7eb73b7a56cc7f922e6c91e80fd14f0df0c8c950680990394fb01d1c16ddf39ed1df7250bc909fd09b10983038101e701a5694d372321150f0b0705030113199a01020000199102050105010814140425031a1a02070f011001e40005019a01fd020f05080410082d031832070205020601100518f70203000018f5020105010b0d1206127c0218160d070403100518f3020c2f3b01010b0917050306010e010e0504000018e3020c0c1a0b3a0210090610021008010e0518e1021305021804142c030120100202060d02100518df020e060210120e040c3c1b060806020e0506000018c70213071e0612120402131c190207100e050200001895020505170644181307080705030c05189101ac00054401e302141c16061a0f2d0602170a0517e1020a08251129020513011c020707010404100504000017c302010000179702021e180d16240118030f04030c051793020300001781021202181304010c081c0d0a0118020710100516fb5a00051901f3021719061276022a0204030d0206010e0516ef1400053301dd02010614011a30010a020c1a070d010101100502000016c1026a0e2709290601110303011802050c06100516bf2e00052101b502010000169b02480a0d01180f091818180204030d01021005169502030000168d0201000015e102012a00450101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_15Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,2,true⟩,⟨1277,1,true⟩],1319,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_15Block56 (.nil))
      36 3349 0x22b302000aa726cf098602e1c5bbbaa8d701d4908a89b28146dad8d8bbab448084f7cdd116d5aca7ef9b15a8d6a3d8c70dcce7b1c2dd36000701d501c4a2bb969f0287e18fa1b1019ea0d5fab752f2d1cca925d782978716cde7dad107c4cd9e9b079fd498a102b59c888b02a2e8bcf701b9c484ed39000501d501ec81cf1c8e988110eef4e708a7c79d048283b702a287e566e78b60d7f71effa71e80fd12ccb126000701d501e8d502000601d501c31c93260aa706001a01d5010518a601229d02000aa926d1098602e28a8ac4fdf901d4b99ff698af46e8b5a7b2e5448d9ea2cadf16d9dfb698f515ace7f0a8890dcfb9a0c29336000701d501c5938aebb1028894a7eaff019ebfb1c0995382dcfd8725deaaa1c916d299addf07c688b9f507a1889e8f02b5d88a8502a3a0f5d901b9e8868378d5adc13df882811c93d2af10f297e908a995d30482e79902a2c08b66fb8560ead91f85a91e80fd12cfff64000701d501e99b02000601d501cd1c93260aa906001901d501229c0102000021dd02000aaf26d7098602e3d7f7e4fddf01d5b4e1bccbb94791cb94999344b4eaa3c28916e6f8e1968315b99cd696cf0dd7aeedc0b53c000701d201c7e4f9eae70289adf1c7e9019f9bc491bf53b2ff8fa125f4a2c18f16dfaea78907caba8d8307a5a4afd902b78c8ff302a4ca9fff01bad489c578d5adc13e9c83971ca481b910fc80ef08ae80f5048592bf02a3e8fd67b6f361a2ff1f97af1e80fd12dae964000701d201eaed01d1c1679b33eb1c93260aaf0e001901d20121dc02000604f901d126f9098602ece6b89aa7a101daf0d4f697c748faf1d287ed469598fe90f717b1ddd4dafd15ffc7ecdeb10e849eccb6cb31000701d201d6dfc4929902909493ab9701a3a5d8b3c155c4c0cbdf26f0cbf3f117a9faabf707e3a8e3fd07bd9993a702bf88b18d02ac89e58101bfb89dbb78d5adc13fe889e91d80e1c711b3d49108c9b68b0492b2c102aba6836a8a8d63e2811ffdd11e80fd13989764000701d201f49302000601d201951c93260ad106001901d2011f9702000604f301d726ff098602eeb4a5baa78701dbec96bccad149a487beee9b46bce4ff88a117bef6ffd88b168bfcd2ccf70e8c9499b4ed31000701d501d9b1b391cf0291addd888101a481eb84e755f4e2ddf92786c493b717b78fa5a107e7dab78b07c1b5a4f102c0bcb6fb02adb38fa701c0a4a0fd39000501d5018c8aff1d9190d111bdbd9708cea1ad0494dde702accef56ac5fb649aa7208fd71e80fd13a38126000701d501f5e502000601d501b31df7260ad706001a01d501e5010100001eb502000add2785098602f08292daa6ed01dce7d882fddb49cd9dabd4c946e4b0ffffcb17cc90aad5991698b1b8bbbd0e9489e6b38f3b000701cb01dc83a291850292c7a6e4eb01a4ddfdd68d56a584f093279cbcb2fd17c4a49ecb07ec8c8a9907c5d1b6bb02c1f0bce902aedcb9cd01c190a4bf78d5adc140b08c951da1bfdb11c7a69d08d38ccf0497898d02adf7e76b81e964d2cd20a1dd1e80fd13adeb64000701cc01f7b702000601cc01d11df7260add06001901cc011eb402000506af010ae5278d098601de8cafb697934a848fe7b2b1479996abf48317dddce3fc8116a8f7eaf9c50e9ed1a2b0e72b0007039801dfc5e0e5cd029494898ba301a5d8ebed9556e5b2b38b27b9dcdd8517d5eaeb8307f1f8f98107cba1cdf302c3e0c4d102b0be9cd501c2a0a9970182bf9ec940e08ddd1db7a99311d4b2a509a081fb4e000501cc01afd8ff6bd1d1659dd520b9e51e80fd13bca312000701cc01f9cf02000501cc0135f91df7250ae507001901cc011df502000501cc010af7279f098601e0fef489b0b14affd1ade5bb488ffaaeda811885a8e4f3ab16ce969cc5970eb6b289abcd09d8ae8c9dd304e7bbade3ef0297e0e6a1e101a7eda3e18757f698e9d9308494a28b17fda9d78107ff8df2ab07d7f682d102c7fcd69b02b4ba9bc701c4e4b3dd018498f9c341cc919f1de8b6b111f1edb709afb9a90180000501c701b3d3d56d859b66c6c720eff71e80fd13dce112000601c70102fec503000501c70136d31df7250af707001a01c701f101000604e4018127a9098601e2cce1a9b0974bc4a0b8badd48d1f985cbc7189ba8acc3ed16e2ee9bd2e10ec3cbb4a8db08ec98effef104c6fcb8ddad0299e0e191e73c000c01d001a08df0a104000601d00186b5fced04000601d001caa8dffd04000601d0018591f395428893991e83da9712829cc109b882df14000501d001b5ed936de8fd67a4b1218e811e80fd13eee712000701d00181a302000601d001851df7240b8106001901d0011cad010100001bd502000b8f27b7098601e4ecfaa2fcd94ca4a8e0fef349aeaab2b7a944ffbc9bfe8d18ba8e90e7e316ffe9b3ffaf0ed688bda4d506d5d5a7bf9b41000701cd019cc78d958905000c01cd01d3a6b9ef04000601cd0190d4bee304000601cd01cdccedd304000701cd01bb9dbb42dc95f71ea9f2d9129991cf09c4839113000501cd01b8f79d6ef4d368a7df21b88f1e80fd14888912000701cd01858d02000601cd01cb1df7250b8f06001a01cd01d401000606b7019327bb098601e5bfa5fcc9b54cbfe1feede749c8dd88b1c54598a5e7db9918c2f4adbb9717888ccd9eb30edbac9ba3c106d888baf8ef36000801cd01adbea8a504000c01cd01e1f6cef304000601cd0193caf69704000601cd01cec4f1c704000601cd0186ebce8f42f496db1eb4e7b5129fd7d309c7ba8d14000501cd01b9e7e96f9cc768cda321c4931e80fd148fa512000801cd019901000601cd01df1df7250b9306001a01cd01bb01000601cd019527bd098601e5e8bbe9afe34ccdbecde5a149d5f6b3aed345a4dacdc9df18c7a7bbe4f1178c9e99edf50eddfe8aa2f706d9a284d5d936000701cd019de0d6f1f305000c01cd01e99ed9b504000601cd01958691f104000701cd0180f3c103000701cd0183e6b94380978d1ebaa1e312a2fad509c995cb13000501cd01baa08f6fb0c168e08521ca951e80fd1492f312000701cd0186df02000601cd01e91df7250b9506001a01cd01af0100060887019927c1098601e6bae7c2fcbf4ce8f7ebd49549f0a989a8ef45bdc499a6eb18d08dd8b8a51794c1b38cf90ee3a1e8a1e306dbd5988fad36000701d0019ec788858f05000b01d00128f7eeeeb905000601d00197fcc9a506ccd5bec702cff8f7b50288e6a7e10187b4978d439897f11ec596bf12a9c0d909ccccc728000501d001bb90db6fd8b56985c921d6991e80fd149a8f12000701d00187eb02000501d00137fd1df7250b9907001901d0011b97020005039d01f502000b9f27c7098601e7b6a989afc94d928dd8bac34a97f58aa09945e2e2caf2bd18dda783b5b317a0f698fbbf0eeb97b5a08506dfa1f5a5eb3a000701cd019fe0d1e1f905000c01cd018de78dff04000601cd019cae9cb304000601cd01d1acfda304000601cd0190ca918f04000901cd01b3a9df09d1df8107000501cd01bcb9cd7094a369bdef21e89f1e80fd14a4f912000701cd0189bd02000601cd019b1df7250b9f06001a01cd01f4010006039d01a727cf098601e8db80bcc9814dc9809498ab4accdab694d14694b5e2acd518eef3bcdc9b17b1bccbb9c70ef5def19ddd06e4889c999336000701d001a1adb488b105000c01d001ab87b88704000601d001a29b8b9b04000601d001d39d858b04000701d001b1829703000901d001c0b5e709d8ccf907000501d001be9ae570e48b6a88f72280a71e80fd14b3b112000701d0018bd502000601d001c31df7250ba706001a01d001c7010100001ab302000bab27d3098601e9adac9695dd4de4b9b2879f4ae78d8c8eed46ad9fae89e118f7d9d9afcf17b9dfe4d8cb0efb82cf9cc906e6bbafd2e740000801cd0193e59bcd04000c01cd01b9d7cd8b04000601cd01a591c2cf04000701cd019588ff03000701cd01e4badb03000901cd01c6fbeb09dc83f507000601cd018bb1718bff6aaebb228cab1e80fd14bacd11000701cd018ce102000601cd01d71df7250bab06001a01cd01b201020000000bad27d5098601e9d6c282fc8b4df29680fed94af4a6b78bfb46b9d493f8a718fc8ce7d9a917bdf1b1a88d0efdd4be9bff06e7d4f9afd13d000701cd01a2c6fde59b05000c01cd01c0ffd7cd04000601cd01a6ccdea904000601cd01d4d18af904000601cd0191fe96fd04000901cd01ca9eed09dddfb307000501cd01bfc3d7719ff96ac19d2292ad1e80fd14be9b12000701cd018da702000601cd01e11df7250bad06001a01cd01a701010000000bb327db098601ead283c9af954e9babede5874b9bf2b883a546def2c5c3f91989a692d6b717caa69796d30f85ca8b9aa106eba1d6c68f0490addef6f902a3e0c7c28501908cbce6a14bbdb290ff29d6f7f79314caf6b39708aafeb1b706eea7bbdd02d68590e70299c794ed0192cbabe3489bf3c925ea85d712d487f309e2f1ed04e8a1a702c0ecc971dbe76af9c322a4b31e80fd14c9850c8c95068099038ef901d1c16ddf38ff1df7250bb309fd09b10983038101e701a5694d372321150f0b07050301131a870101000019cb026b0705010f0d142c01031818020808040201120519c7020301ed00450101000100
      (by decide) ⟨659, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_15Block58 (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,false⟩,⟨1289,1,false⟩],1291,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,false⟩],1291,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,false⟩],1279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_15Block18 (.cons hcut04 (.cons hcut03 (.cons rankEight1155Head1201component_15Block27 (.cons rankEight1155Head1201component_15Block32 (.cons rankEight1155Head1201component_15Block37 (.nil)))))))
      15 2106 0x25dd0200080a8b0102d8b7a4a79cd101ced4afb1919744f1babb85dd1400060a8a01060a900114de99c0c1a306000614aa0108f1c1e4e58f06002b1687010f14d00171be91850400560a8a01dc01000c0a8a01da85bae9b9f301cfd089d8efc5459ad8c8a59742c7b28df1d51900060a900114eacea6afe90da7f0b5fd9108f6ead9cbad04b7fae7a9db028294f4e4b5019af2f9a2d32400050a8a0124f0d9e9e30500050a8a01050a8f01078bfd9ee50500060a8a019c99e9b904005f0a8a01890100050a8a01ef0100090a8a01daca97d4eea901cff9a7e68eff45a8b7f7afd542d4ce8bc3af1900060a900114eedff2ffab0daac2e8daa308f8cdd5edb704b8ebcdc8e10282c897cfcf019b91dafcc92400050a8a0124f883aff90500050a8a01050a8f01078db1c8df0500060a8a019cd2a29b04005f0a8a01ee0100050a8a01a10100090a8a01dc98ae978bcb01d0f5828dedad45d1d684cf8f42fca284b8bd1900060a900114fb94d8edf10db2ba80f1d908fdf6cad3d504bbbe80a5f30283e280919d019bee808aab2400050a8a01258e8082bb0500050a8a01050a8f010791cec6cd0500060a8a019dfbccc104005f0a8a01a0010200000500080a8d01dda1e7edf4b701d1c7bea8aca145ed94e2e48b4396d9ffdbf11900060a93011583b7f28cf50db7dee6abfd0981bcc397e904bd9fcce3ff0284c8c5e7d1019cabc3be972400050a8d01259cd38ee70500050a8d01050a92010794b79ac10500060a8d019eecbe8504005f0a8d01ed010103000a0a8d01dde6c4d9a8ed01d1f0dcb5cbdb45faf491eec943a3f5fdadcb1900060a93011587c9bedcb70dbab199898f09839fbfb9f304be90b383850284fbe8d2eb019ccaa5988d2400050a8d0125a3fcd4fd0500050a8d01050a92010795ebc4bb0500060a8d019fa4f6e704005f0a8d01d501000f0a8d010c0abf01db0100080abf0101dc8aabed9eb949ae8ecf8a9346c6bae985891300060bfd0117c293cdd7830600060aa0010e8e8be1e7b506b4f9db80bb04da83f5f7e70291d39eaae901a498abe6bf1e00050ab701278bf2868f0500060abc01e8e3ce8307abdfb70800060ac6010501d201420ac6012601001c0ac601da01000606d1018926b3098602f0c291c7f49d01dd8e8ac4dfab49da83c1cab946f0d8b6d39b17d09dbcf1891697e684d0c70e96c4f1aa9f31000701d501dceca5e3b50292f785c4bb01a4fad08fbd5191c5cf8d27a3a5aead1690b5f2d507edbad68907b091fbc702aed4b4f72f000701d501cc9fe103000501d501c48acb1bc1edc510c18ec3088faef303f78fd3029bbbab64cff75ebeb91ea5891e86ff12969f08a1b10681b302e0bb2f000601d501ad1c93260a8906001a08f401870101000024ed02000a8b26b5098602f18ba9dc8a8701ddb9ffb79fd149e8d592b59b46fee2a5eda117d4f68ccf8b169c9a83ebe50e99ada195ed3b000701d501dde4b5dccf0293add2cd8101a59bb1c7e751a1d49cd727ab8be6b71694e8b6af07ef82ae8b07b1cdbce502af90c2f52f000601d501b5f0a89304000501d501d08db11bc7a8ff10c4b2990890fda903f7f3c9029bf3d164e3f55ed19b1eab8b1e86ff1299ed08a3830681b302e1812f000601d501b71c93260a8b06001a01d5010503aa01249f02000a9126bb098602f2e6f298cbc501debdde8ee0c34a94ca84f5c147a8fff3bbb317e2fffbe99116a9b681bdbf0ea1e6b0d8d736000701d501e0cce5c89d0294d1b9e6d301a5fdd5f0e551d28085b527c2bf8ed516a28081bd07f3d9b69107b68080bf02b0c4ecef2f000601d501b6dcc1a978edc5eb3cf495e31bd7dbad10ce9d9b0895e8cb03fa9fab029d9cc3659fef5f89c11ebd911e86ff12a4d708a7f90681b302e2d338000601d501d51c93260a9106001901d501249e0102000023ed02000a9526bf098602f3f9a2c0f79901df95c7f3e18f4ab1eda6cb8547c593d1efbf17ecb19ba59516b29dfff3fb0ea7b790aff33c000701d201e2bd85bad10295bed3f7df01a6bf98e1b951f29da0c927d28bfee916aae588f107f6e8e69507b8f782fb02b1bd88eb2f000701d201a4d28d03000501d2018c9baf1be2d2a110d4e4c7089985b703fbe797029e8d8f65c7eb5faf851ec9951e86ff12abf308ab9d0681b302e3df2f000601d201e91c93260a9506001a01d201ec01020000000a9726c1098602f4c2bad58d8301dfc1bce6a1b54ac0bef7b5e747d39dc189c517f189eb839716b6d1ff8f990eaa9fc09bc109b7cecce89504e3b595b3eb0295f5a180a501a6dffa99e35282abee9327d9f2b6f316af97cccb07f8b0be9707bab2c49902b1f996e902aca7ef8101b7c8dabf78edc5eb3d989e951be88ddb10d8889d089ad3ed03fccb8d029ec5b565dbe95fc1e71ecf971e86ff12afc108acef0681b302e4a501d1eb679b32f31c93260a9701b8001902a30123d30101000006001603dd010b06020202102202162e1c0a0901020110000616011204030923041701182c040a030504031011000b03a00125cd020004001201dd0109bbb282ffc106000c01d7010393e680ffeb06000701d101f2a3cdb38d05000601cb016e9097c5e305000501c60133b29c86fb05001901c10106cdfee8ed05004c01bc012801001b01bc0125cc0112eb02429fde94fcc70a8326ad0986168aca86feed0d9ff99de5db0682f1a4e8b504b5a8b4ccc90280fb8ca2e7019a96d494f150e199e6af24dadd97a116839ea7c707abdfb7ed0787e0a0f706d0d1bdb902ada08afd029af0bf9301b4e086cb5294b1c53ca082991bb1bb9710b7a3c1088ac3d103f4e3f1029a92b96493fd5e86931e93831e86ff128bb5089cbb0683e702dee901d2bf679b328f1c93220a8309ff09b10983038101e701a5694d372321150f0b070503011312e6010401c000150101000100
      (by decide) ⟨639, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_15Block59 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,false⟩,⟨1249,1,false⟩],1251,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,false⟩,⟨1259,1,false⟩],1261,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,false⟩,⟨1289,1,false⟩],1291,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,false⟩],1291,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,false⟩],1239,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons hcut01 (.cons hcut02 (.cons (rankEight1155Head1201component_15Block58 hcut03 hcut04) (.cons rankEight1155Head1201component_15Block52 (.cons rankEight1155Head1201component_15Block51 (.cons rankEight1155Head1201component_15Block57 (.nil)))))))
      23 2552 0x70db50102d6e98de4ffaf01cdd8d589b2e944c89cade6a31400060db401060dba0114d5f6a7a29f0d988285cea50c000701d201b2d681efb701ffe1a3e1990199baaf878f1100050db40124c4e0c4df0500050db401050db9010783c3a3890500060db40199ffcdcf0400050db40171be91850400560db401b301000b0db40102d7f2abfaa9f301ceab80e2ffc544e3d5cbd5971400060db301060db90114de99c0c1a30d9da5e3cd910c000701d201b4b7a199db0280c7d4f4b50199f7e692d31100050db30124d3b0d9e30500050db301050db8010786abaee50500060db3019af0bf930400050db30171be91850400560db301f901000c0db301d9c0999aa9d901cfa6c2a9b2cf458cebb8bbc542ba88f2f8ff1900060db90114eacea6afe90da59bb0cbb30c000801d501899099910281e19ed19f019ad3f8e3f91000050db30124e9a8f9a90500050db301050db801078ac7c0af0500060db3019c99e9b904005f0db301a50100050db3018b0100090db301da84e8a4fefb01cfcfd89698fd459ac887b2ff42c7a29df68d1900060db90114eedff2ffab0da7ed9fcae90c000701d501b7f9dfeea3028294b79aed019af2d4a9db1100050db30124f0d183eb0500050db301050db801078bfbc69d0500060db3019cd2a29b04005f0db3018a0102000024bb020800080db001dbd2d5c4fee101d0cb99dccc8745c3ddf499ad42eeee9eedb71900060db60114fb94d8edf10dafe2ecc98b0c000701d201bacbceedd90283ae80f7d7019bcee6fb811100050db0012586c9a3b10500050db001050db501079097d7e70500060db0019dfbccc104005f0db001ba010200000500080db301dcdbf3daa9a501d19dc5b698e345df979288a14389a0f4e7d31900060db9011583b7f28cf50db586cac7f70c000701d501bcacee97fd028494b28af3019c8c9e86c51100050db301259599b8b50500050db301050db8010792ffe3c30500060db3019eecbe8504005f0db301870100050f8501ef020200080db001dda0c2e4fec701d1c6dba2ff9145ecf3e0ffdb4396ba9fe4e11900060db6011587c9bedcb70db7d8b9c7ad0c000701d201bd9dbded8f0284c7cad4c1019caaf9cca71100050db001259cc1c2f70500050db001050db5010794b3e9b10500060db0019fa4f6e704005f0db001ee010200000500080db301dea9e0faa98b01d29986fccbed4688acfeeecf43b0ecf5defd1900060db901158fecd7fbbb0dbcfc97c69908ec98effef104befedd97b30285adfbe7dd019ce8b0d7eb2400050db30125ab91d7fb0500050db301050db80107979bf58d0500060db301a095e8ab0400160db3019df0d90300050db3019fb68165efaf5fe7ab0900380db301bd010103001f0db30109ff26a7098601dadae188a4d548f3cb82e1c7468e9694f0e541f88a9c87b917afb286faf715fdae89ad930e82eaeac9e106afeadefecf04d6a3ce98cb028ff8f4ffc501a395acccc350b0edfdd126ecd9edd315f686dcb907e2c595f707a7acf49302abebe18367000601d101b3f3edb551e39abb3bfbf9e71ba188e910adb8bf0887a6e503f2b88f0299a1ed63d8835de0cf1e86ff1e80fd1284990899970681b302dddd01d1eb679b31fb1c932609ff44001901d10126b102000601d1018326ab098601dbb2a7dcca814990e2c9c3ab46aa9ed1e5d14292bcf281d517b8dfc5f79b168694a680c70e88b9a9fadd06b2b1aaac9304d8938dfe9f0290e5e3b9b101a3d6d5a2b750d184df8d26fca0bf8715feea82d507e5d3a69b07aaa3abc702ace3e4f766000601d201b4bbefe15283f8cf3c93facb1babfdc510b3fec3088ac3d103f3ffd3029a92b963fff75e86931e93831e80fd128bb5089cbb0683e702dee901d2bf679b328f1c93260a8344001a01d201f701010000000a8926b1098602efaeddc2ae8501dcb5d1db828349bcc5f3d68146d4abad94f317c6e3e4b1d11693add0fdd50e90ef89849738000701d501dafaadd6dd02928989909301a4b8d2a3a55181a6f1a72793cab995168bfefbff07eaa8bed107aed4fed502ae97eae52f000701d501a7f3a303000501d501b7fbe11bbcaccf10bde7c9088faef303f6aaf9029bbbab64bbe55ebeb91ea5891e80fd12969f08a1b106809902e0bb2f000601d501ad1c93260a8906001a01d501a301010000258902000a8b26b3098602eff7d8b3a2bf01dce1b58594d949cb91d786f346e2afcbcfa917cbbac3efe31697e0dfa7af0e93d6a8dcd53b000701d201dbf28dc9c70292bfc0ad8901a4d9a6ce9f5191b2a285279bade1ef1690b0cf8d07ebefc6e307b0909aaf02aed3ecdf2f000601d201b5cbf4b904000501d201c3fc931bc1e6fd10c18acb0890fda903f78edb029bf3d164cfdf5ed19b1eab8b1e80fd1299ed08a38306809902e1812f000601d201b71c93260a8b06001901d201258802000603a7019126b9098602f1d2c985ffed01dde4df83ccdb49f6f58199c9478cbca6fecb17d9bee2aa9916a4fa8aa4bd0e9c8c87e68f31000701d501ded9ada2850293e2e683eb01a5bba3cf8d51c1d4b49f27b2d7dbfd169dc5c8b707f0c4df9907b4c1edbd02b087f2cd2f000701d501b7f7fb03000501d501e7fda91bd2968710caf3d10895e8cb03f9ba81029d9cc3658bcd5f89c11ebd911e80fd12a4d708a7f906809902e2d32f000601d501d51c93260a9106001a01d501b901010000248702000a9526bd098602f2e4bee7e8e101debca5d7f2874a948cc7fbad47a8c4e3f3b717e2eca1a6bd16ade0a6f7f10ea1dac7978b3b000701d201e0c8ed87d90294cfd4bdd701a5fccca58151e1eb95db27c29eadb116a6a8eed307f3d2efbd07b7b8a4f102b0fff6c12f000601d201b6fffaa778d5adc13cfffe8d1bdd8ae310d1b9d5089985b703fb81c5029e8d8f65b3c15faf851ec9951e80fd12abf308ab9d06809902e3df38000601d201e91c93260a9506001901d201248602000503a7010a9726bf098602f3adb9d8dd9b01dee8898284dd4aa2d8abac9f47b6c982aded17e7c380e4cf16b293b5a1cb0ea4c1e6efc932000701d501e1c0ccfac30295868bdacd01a69da0cffb51f1f6c6b927ca81d68b16aadac1e107f599f7cf07b8f3c0cb02b1bbf8bb2f000701d501a3fbbd03000501d5018bfebf1be2c59110d4dcd7089ad3ed03fbe5a7029ec5b565c7bb5fc1e71ecf971e80fd12afc108acef06809902e4a52f000501d50132f31c93260a9707001a01d501ed0101000023bd02000a9b26c3098602f4bfafbac68f01dfbfcfd6aa894abfeff28e8347d2d1bfa2d917f0f0bfe0f316baf9d1f4ff0eaa90a6a0c509b3ebc781bd04e3b08ce0970295f2fa94b901a6dec9a5ef52928da7f527d9c8a7bf16b3bde7fd07f8a887f307bbe9f7ff02b2b3fcaf02abafdf8901b7ebfde978d5adc13da3ffa31bedb9ed10dba2db08c6ece303fdaceb02aacc9b65efaf63c4891edb9b1e80fd12b6dd08b09306809902e5b101d1c1679b33871c93260a9b09fd09b10983038101e701a5694d372321150f0b070503011323bc010201d8002d0101000100
      (by decide) ⟨619, rfl⟩ (by decide +kernel)
end

theorem rankEight1155Head1201component_15_closed (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,false⟩,⟨1249,1,false⟩],1251,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,false⟩,⟨1259,1,false⟩],1261,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,false⟩,⟨1289,1,false⟩],1291,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,false⟩],1291,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,false⟩],1239,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankEight1155Head1201component_15Block59 hcut01 hcut02 hcut03 hcut04)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1.H1 := by
  change (rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false),(1249,1,false)] 1251 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false),(1259,1,false)] 1261 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false),(1289,1,false)] 1291 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false)] 1291 3 (10^21)) → rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false)] 1239 3 (10^21)
  intro hcuts
  rcases hcuts with ⟨hraw01, hraw02, hraw03, hraw04⟩
  have hcut01 := box_closedBelow_iff_raw.mpr hraw01
  have hcut02 := box_closedBelow_iff_raw.mpr hraw02
  have hcut03 := box_closedBelow_iff_raw.mpr hraw03
  have hcut04 := box_closedBelow_iff_raw.mpr hraw04
  exact box_closedBelow_iff_raw.mp (rankEight1155Head1201component_15_closed hcut01 hcut02 hcut03 hcut04)
