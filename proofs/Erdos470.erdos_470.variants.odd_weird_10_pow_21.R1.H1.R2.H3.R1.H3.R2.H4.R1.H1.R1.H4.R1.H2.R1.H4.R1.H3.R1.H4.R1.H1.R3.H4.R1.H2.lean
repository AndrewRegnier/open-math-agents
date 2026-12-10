import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H4_R1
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
  private theorem rankEightVal2Compactcomponent_25Block0 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨151,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 260 0x3020302058af88ed90594e5d3bb0201a6e7ab01a6f30202180006028201030201b499a0bf01a6e4cee10228efe452cf12000601c9017b87b5b749929be50225eecf4fc2020200891200100c01030207000305000508010080020207000202070001c9020000020201c8040215001601a50105edd7e7f40ae3f5c3960abc8ce9d00322e98c4dce020317000a3a01059cf391cf05ce8f89b60797eae88007c986dfe70d8dbdeac10dbed9e2a80b8dda94e20198bfe6e3081fae894af602020089033300052301060003f28cada3e705fbc185a1c102649b0bf302020089001800050401020206000302030204dc9fb1a5010183abf5019eb1020300891900170101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block1 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,false⟩],153,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 405 0x302030202e9effedf02b6eba4cd0201a0b7af01a3d7020200891a0006038c016eb6be9701b193e88d0225e7c54fbb0f0006270131abeebd0124b5b34dfe020300897ac2b0e0af019bc4db80f5022eb080cf07e3d20202008925000601b30101b89e8da20abbe89be001b2d38a800ab69d98be07e7a391c603f3d1c8e301a7bd83bc07e1d88ea40821bee14c2d000d01fc0107b4dff6860c99d5a2c10683c8b3f20ae8bde0ad04a68b8199098b80add403a199afca02f4f3bf85081e94d649bd2e000c01c2010497e9ef9f0ccb89c8c70badfdffe504f4aea3880cf39fb9ba06b9cfdcdd0aedb6eaec059cc493fb081beeac4781020200890202060002020639001101a4011bfed0bcc305a5a9f1cee3026fcb0ca30202008901c4e0c0f89b019084b3f1b5019ca2c791eb67c6ba8b850420a0fb4ad9020200890000370008390102848ec1ce0ddae2ded2038ac2a1ee71a0e4e304b2c2fa960299a1bd8b0597a9e2ae05b8f6dab6081d86c8488e0202008903020634000518010103008102020607000d1401030206000302050700100101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block2 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,false⟩],141,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block1 (.cons rankEightVal2Compactcomponent_25Block0 (.nil)))
      22 493 0x1b6b2fdb5a30482e6aea7ed0201a6df0ea612000503e501a881e9dbe80187fc9ae8df5dfbe0b1e53df691bedc043099d056fe1b000602b50107bd8289ef0995e9b0af04f7fda4b106d0e4caf106f4fd988708cde4bec70a94bfbebc04aff8b2c9082cd3b555a8020200890586dfac97028984d0e204a88bb3f401aab0d8bf05fbb5b6ea02fddadbb502eae3c3ae059ce1bec70829fd9653dd02020089069785a4fe09c6cfced408cee6d09c0327c6cb52dc0203008901e4a1f2c303e5ffb99b02d1a0868404d2fdccdc06a390d7d708a4ee9eaf04ab9cad8607908eeb980824f39951a2020200890394e38fb207efbaa1ca03a5dae9b50880b1fbcd719dc0d705cbf4d2ef03c7ca9dbb0182959ada0823a2b84ff20202008908f1e8da9206cbf888af06a69e9bb5032186e74fba0203008901f900170101050401020205030005350102d9c9849705a3b6a0d50201b1b7a601aa8812000801a801030201f302021f570190121806092a1d10010c05021500072501071f0103020202070001d502054559625e02032e080501d3020300000302030207000107008101c702043c0f3050093007018c0103010c0501c5020339000c0101103c0101829be6ff01979eaeb50229e8ac52c70202008901858cc8bcc301b895eed7f90233a4fe92088ab9020200892c000f0101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block3 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨131,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 396 0x2020200090284018db5e3b8f5ed0141dd08df0b000c480103ee9583d2ddf407e2d4b0dbd89c018af6f29fd9ea04ffb69fa8d4920386e19391de8b06fba0c09ad8b306b49abcdda4b123c381deda810838b808940202008940000801c40101a283918906d38adbd107b7918fae04ebffc5c10596a393da02cb91c9ed03e8fae38e03af97fdca083eadc962f82e000c5a016ec5d4e701ffeb8b9107b3c6b9a00339e1fd6184020316000a3a0107c3dffff305e8cede9c06cbc7bccc04f0b69af503b6a2c3ae01db91a1d704db96b5fe02be8a80870836a79c5f9d2e00076a01071001028701d004000d1001ee01cc0082030206000900060c0101e001c80082030205000202060002c6e7c29502dda4e8cb0292f7cbfe02a9b4f2b407cf9ec7c907e5dbedff01ab97dfd0079baed1b2082ae1ad5aaf3c00084201063e01060100053a0105d48ac6b404a0a5f18405a3b7bcb103efd2e78102e7c9aae001b3e4d5b004c291a8ab02b6f6a0dd0826f0da57c20202008903020500030205000104008103020641002c0101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block4 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨127,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 306 0x8e6b29de20990b7a58801a5fed3b001d083dad60e98e5a7b90ec2eaaedf019286f4d106d8b1dd870822b8e54efa02020089020206000237000701b90102fffd9ee501019c94fc01acda0203008911000501c6010201bac1f7bb01cab4ffad022dbfc75d9c020200891500080c0101d702010000030208000c2c01101601020201d504010000020200800302070003020713001101aa0108bceae1f50aaec1ddef0193bc81f0038592fdea0d909481950f81eafd8f03b4a0baef05e6e5a190081cafb949ff2e00086001065c01030204e8ec95c303c7ce98a902018dff9801a7a00202008900000000010700810000000003fc8ffad1029fa8b2f405dea0e3f40481b99c9703b9cf8fba01dce7c7dd09a2c2b6ba059bdff8dd0819eed847df02020089030206000302065d00100101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block5 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨127,1,true⟩,⟨157,1,false⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 155 0x41a5d6f74793b8c50231dbe75a820202008912000e018d01000100065d01d70401ad02255217090f11041c0611081f01010e0501a7020419000d31010c25010519010202070004000535019d0202000516019c040203000b16010520010202028304010000020200800c000604010700030202020700020207000000000f0005040103020800000001e9020000020201e804021100250101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block6 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨127,1,false⟩,⟨157,1,false⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block5 (.nil))
      22 162 0x30203030005130103d30200085901020202ed020500054601ec0402000003020700100101061c0102c3b1da9f04bbdcb1bd0201d2fb9901b9b70202008900001800061401080100076801020202df0405000818010d340102a102000a220125350b019902872e1e0903010a00000003020800000002870201000003020302070003020202070001ed022c06291d2d0d092408050a0501e902033b00290101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block7 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨127,1,true⟩,⟨151,1,true⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 187 0xb0c010c2901051d01020207000400065e01000002b3020500053b01b2040203000e3b013609071d471f352c10010a00000001aa4d540329030627293424190c1c000801010520010295040104000a6201065e0102020700020500055801020201f704010000487f0d2a445d0a3b103209043b0a0e000000001b0005040103020800000001e9024c04431631072603080501e502220f630805102008092d01020c0501e30205000002020080030207000302073500260101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightVal2Compactcomponent_25Block8 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨127,2,false⟩,⟨151,1,false⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 226 0x30203a7020500051201a6040200000202080800083001020381040105000750010d018c0101ab1212515b2c01032f019a0b0d000a4301b9024c223a5c282e0e190f2018010c0502b7026c0d32450109522c0d0922010c0502b3020525000842010d0b301c06028f5934025405020c0e00077001029b02430a582128151a0c0a030a050299021c30025c3718131a16180212020101011005042500083d010302020207003d0e212b01a91b2b260800000003020800000001fb0201000001ed02030182073d01530b2c1c0f09010c0501e90203000003020302073c00300101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block9 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨127,1,true⟩,⟨151,1,true⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 242 0x3201d30901ff115a0181072d1002070c00000013000b5201e50402000701a501020100053c0103b9023519221901b418430a1f540c0b01010e0503b7160009470197020d05114f072201cc37019c070a05020000021400052f010a350103870401000002e3021120400e0301cc2a191101903c0d0c0502e102031d00083a0108000202080500070101053501d90401000058122902940c5201871f252c2b0606010e1600074b0102d1020100000302070003020202070002ad1200061101ac0100051101070081029702000002020296040200000185a2cb9103e1d5f0d30204a0f01f8a0202008903022600250101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block10 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨127,1,false⟩,⟨151,1,false⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block9 (.nil))
      15 111 0x302030204dd0600066101dc04020300076f0107120103020202030500054501039104010005000d49010e4f0103bcee9303b3edd90201c1850fb10202008903020302081700071a0104c7020300051801c6040200000302080003020b000a100102020481040106000d0101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block11 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨127,1,false⟩],137,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block6 (.cons rankEightVal2Compactcomponent_25Block4 (.cons rankEightVal2Compactcomponent_25Block10 (.cons rankEightVal2Compactcomponent_25Block8 (.cons rankEightVal2Compactcomponent_25Block7 (.nil))))))
      18 410 0x20202000802ee0101a7f1f1ba0145b1c565d60b00083a010536018383f0dc04e28eb3e403a1efe8e80680faabf004e8b6def707c7c1a1ff05dfc7d9800687a2d783083bcb825eed0202008902020600020206005787d9ff4990dbdd0237e6c05dcc0202008978375d1d13010512643e5a120f040e5a00050c01082501056f019d0100052501039c0401d30500062501ce040400000302020208000202080e00051a0102f9020000020202f80401bf020100020201bc040415000a010107670182aed50101c7f21093020300890302039dcc8f830101c6aa9f01b5fe02031e00064001030201a884a9d10139e3fe629d0203008900005decfbf770f0aac5022d82c256da020200896ec5fb90c5018fdf8695ef0239aa9afc08d381020200893c00067901048fc2b5af0190ba999409a1a79af606a29efedb05fe90b8b602ff889c9b06cdd58ee30b8ff59dfd0829b3b054d02e00083a01053601bddbc6de028ac1d69c04dc9e878d03a98496cb02e6b3e18401b399f0c20799a387eb0484f6a1b30825a4d251d9020200890302060003020638001a0101000100
      (by decide) ⟨68, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block12 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,false⟩],129,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block3 (.cons rankEightVal2Compactcomponent_25Block2 (.nil)))
      25 79 0x90a010a3c01100a010a1e01110a010a1c01061601060100071201060e010600030300053e010302050003020507001b01010b1d013aadf35def15dd020300890202050002020512000a0101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block13 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩],243,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 60 0x302010300810600064c010501000814011422010f32010202020206050005180106000302050003020209000b100103020202050500100101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block14 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩],231,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block13 (.nil))
      21 392 0x202228ea38fcd4b97ce90ee14bab2c5e43dc3ddc7852a94dbbcab36dd9bcb8a5b9dd298b71cc0eaf2c24181a1bfef0901c5e113d835000a5d01020100055b011602e9010302050014bacac38d66c5c2e8a02fc4eaf8e11ab7a1d5a556d585e4d93780d7efbf65d9abe4890ac6e4d1de399fb8c6a80901bbfa13993700065301030203020103008108000e028e01020205003ada95d4ce04fadac78a4784c2d7af11a587c9eb0ec5b0c4812fdbb9bda65fd99cdcf11aefddc6e24aedc0e6ad0901a6b712a337000830011f87edaec7ff1bfb84a3c319bd9cf8edf91e8695eff28b1efb94baf2f502e8a4e2b8ff061f8307fd28000c350105d990a4faa11ec9a2b0daef17f7e6c2a4cd0bddb48689d110da9e88b6c7198ef497a587061cfb07e6020200892d000859010202020300064f010206000d88add7010294fb18d40203008902c5c6abd3d101c4b8e1ad9b659ebc899302eadcd0e0ff01b4d59bf3cd02acbeeac3b70601bb9114a20202008900000302024300050801030206000302020700240101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block15 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨223,1,false⟩],225,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 421 0x5df96b39360efe6a0a117d6d2afffeb18b1e2ffecf918c3fff69caf099ad1e3ddcd0631ae09b227000b01e9010702a3012abde0d5f5069688d9a31188e1d5e90301e0b914bc15000801910129e9ccbab558fbcf98933c97ffe8b90301d3c613fa02020089020206001dd0b2ed010381931bbd020300896dc5e2b49f01f4a58e94e51ce1ddfe9701a3c189dedd7fc1d6cecb01b7a188a2810602849e16cb52000637012ec7dac485014b9ce60189b402030089000012000a01d6011ef68fd3ed45bba6e7ab23859795b10301b3ef13801500083101069a85cee2eb16c784a1a5a90fecaddb82a32099acadc4e11cf4e7adc0e708cba4fbf2d50621c308a629000c340119cbfef9bb1686c9c3f4f908f6c0cee4b31ee3be93dff10ec6e582baf704b8e0a7ebe5061fa6088e020200892c000858010202020300064e0102060038dda0e90102aba919d1020300891bd4f3bfb301e28e81bfa15cfdb9a2eb02a3b6c7a2d902cb8ee3d5ef01c2b880aecd0601ca9f158902020089003e00050401061a0106010005160110bdade7010298fc19ae020300890302020003020215002c0101000100
      (by decide) ⟨112, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightVal2Compactcomponent_25Block16 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨211,1,false⟩],225,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      27 492 0xf98838f9cdf0aff819ce5e909c9fbeea2db05b0f9fbebe504c5c6b1e0e7099bfdd6ab8506349509d429000b0281010702bc0147eb99cea523b4848936daaa81850301ed9b158514000801aa0125e1b4a1f722fbdae4db34beb1d79d0301dfca14c2020200890202060021abf3b5010397871ca027000502cf01bcc8ec828f5cd9b8c0a528d0a5deb301f2cf929285029b828e9caf34e7a78da106029384179c260006500116edcad9af1ea5f8bdcd01cc9999a70984c6fdc51d9ddde3d317f5b58f85064fc0b4018da125000601d9010501d70106018701a983da8522de9db09115a491eac70301be8c131300093101169d89ffdaab098ee4f6c5f11ade82c89faf0dcfddbf8af5119aa0dcf3bf189092b5dbbd0623b808c4290007350106018101fda7a083a319f98bb5bbe90ec1e6f1c3eb03ffbbb5f8ed1bf0d8eaecd71a94c1fee9c506218a08ab020200892c000858010202020300064e010206001abd839d0102bcac1aad0203008902b4feccbed32583a3ca8501acdb8b90e301f2f5d8abc90280fb81b0f736bbdca8e10601d5df15d43900164c0106e1b2c30102a8fa1a890203008901918585feb17ba5dde9ab02ced4baeeb902b8f592d9b302b4c8bdeee51c86cbb8cf0601c8d215b70202008900000302023f00050801030206000302020700300101000100
      (by decide) ⟨112, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block17 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩],201,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block15 (.cons rankEightVal2Compactcomponent_25Block14 (.cons rankEightVal2Compactcomponent_25Block16 (.nil))))
      29 255 0x36c7abe70113ba05ef020300890c948aca1c81a3dc1d9efdf40303e6b61daf020300890302020001f3bfc9acd501d4feae9697018aa7e5d5fd6be6cabfbf2ec7babfd901feeffb93ab0602c8d518924f00067a012bffcdc9f120defadfa315edf8c6a90acda5dbdb24b59ce7f129ca81b78f065f80cb0192ed020200892900070c01090189010302020300064701095b0112aea7d29c9b0fdce19fe8830a9fc4a4bba707cdfdf2878f1291dfb698ab099883a8e6c30629d50985020200892d000b1001051a010a1e0108140102010007060102020603001108010302050003020207001b01010f1d0101deb114b0098d020300890202050e000e0101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block18 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨193,1,false⟩],243,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 423 0x57d7c28ce342b6ded788069a81b7b64c95c2bcde2ebfe092d93c9cdd9fd219d7c982e2389ec3f8af15d9afdbbf0901cfe914b6330008310111aaf5ad89d306fca191d1910d8fb7af87f902e0e393cfb711dbd9d7bf8f09ad979283bb0626df08f629000c35011d96b8d99ced08f9a1e185c904eaa2abeffb0eaa94f0c7b1109dabe4d8ef1cc080fad5b906249508db020200892d000a01fd010201000601a9010206001a99f09d0102d9ec1bc60203008902b48f9aebfb01ba89c7bc912c8e8a8a8101eb97d4a7890291b396acf1029985bd94b90601e9d716d33a0006640111dde4b38919b6fecac722f7fffdb72ad19a94f501afe582f91baea2d9950643c6970189e225000679010a770120b4f290d1b70cbecde2edf10cebf6f5fae11aeca9f7f8e909a599a8bdef13acec928ca9061e8e0894020200892d00084a012599e0cd0102c4d31ba1020300891fc7fbcdcf32afa1c08d1eabfaccf73193a0bfb501f4eba1dcc7029bfceee2b10601dbad16b40202008900003a00082801080a01020203020605000516012392ce9701028fa719f5020300890302020003020215002a0101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block19 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨193,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block18 (.nil))
      20 635 0xdfb95b2c12588ef87a2288ca0ddb52ed0c3c8921f88e4dae83696beafc979a8dcf307bdcbc7d012c68de3cc198ab0cea91c8de2a4bc339bbbf99d0983bc82cd209195d7ae23d3dd8bf32a97fff6d01b8fb6e7d810c9b6ea8401c0eddb8c1357920bd1020265000603cb010602a60103020200020206007ad8e6b10116f106a81100066d0103d6e198f50104bc8e1fc9020300890f0008450125f099c9010382c819f90a0008570123d3cad5ed1ef9c8bbf927c9f7b2e722eff598f310e890cd9b0d99e2f1a3066fdeef019ded2500107e0176fe8fe50115a2069209000602bf01048cccc2a2010493e51eda020300890f000656014aa5d08f0198e2eac51dc6d0e76c83eb9d5ab7b2cb35cfb6910602e7a8199f1f000664010fd8da9f8524fb8981d50290fe9cab17b3acfefb0ac4b8cc9710c2e098bd0667eede0199c625001002b50107aaa1cebdf711def6f0e89310b1c5fa868d04d1e983a9c702a589d1fdb906a09a99f5fd0639840a8c29000745010801fc010206001caafcb89647b6f88e9428bfc388ec04faddeafd2cf69cb8981ef7b585a840e8d0aa98398ae388ee0cab9db9f1090283ab1680360006018c0106000cc99d8bb527be8cc19a3396d5aded4e8bc4e3d248838ba5d0478489aad42dd4f3dbb61bf3f1b0e102c4dbe1c30901f4b715b902020089020206000788a69d870111e605f40203008908aec6d2a80103bd821dc5020300890302020031e0e3da9901f9c9ddeafd018cd3f6b6f543f3e1ebf3028fb4cff3910194c8f6d78d0602acd818a402020089030226ecfe9fdd09d8d5f5a7209588dd990380e0b2e31fb587848d02edc6bac70656f5c10193da0202008900000001b80005040103020203001e0101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block20 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨191,1,false⟩],227,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 197 0xc5701020100064701095b0101bfae948cfd05ab99a7c09d0fc1b6a49fc313ada1b7d2e304ba81f892bb09a7afd9f7d7063aed0adf290010570106000303000b01980109018401050601030202020600059ec7a3849f03b08c87e9e502a8d2f097973a97d4fcdd0abf82ddeb7a8bf1a1062dde0a822b000d3f010947010eefafa0ef9f1583a3bdecfd0addc4e7f3e310f1b984f1c1128f83bdf18712aec5c9a495062af809f5020200892d0010120102020200080801030205000302020700380101000100
      (by decide) ⟨113, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block21 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩],193,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block19 (.cons rankEightVal2Compactcomponent_25Block17 (.nil)))
      33 248 0x3020202060025b5f989f51ef7cfe0c329f7a4f7ab0302e3d218f21b00051901a0b9849d0daed2e2eb36adf580f10302caca189b1400063f01020100053f01169e86cde21f82b0a88003f5fed29a0cdaa8acb80df5f38eb91b8cb1d5e625bc80b5cb41e3fcedb205fdb9f2d6090294d117a5330006410103020302020202024bc0f7bcc70af5c8cfb926d1f48ff436d4eee2c94594dae39a34f1fdffa82dc296f6b120a5d7b6c718f5f0add00901d6fe15dc02020089030222998dc7bd46fbf1e1ab1cf4d0f68f0301c9e815bf02020089010300815e00350101050401030205000002dcc418d20a80020300890202051300080101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block22 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨181,1,false⟩],243,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 548 0x29dddcbffa2ab0d2a3ec23b6adc3ed2489a3a7df05fdf48a9406faa4dfff16e7cfcbd355a0caa4b80fc3eff9db0901ddcd158b330008300117aaa8a595e50de993a1bac71897f6bbdcc10ed6e1b881a307b9c3e5849b56d7cf80b10629a7099b28000d3501a2fa98eafb0ef4ef80ffff05e790eefd8512b985d79289049ee6cfc2cb1290fd9dd3970626c8098028000e02d4010201000601a40102060015919fd90102f0e31cb90203008947d4b5f48772a4d086cb2a92f596e954e38fa9ad22c6abc09353a0cdb1cf0601f99617b1350006640107d2d3a18d23e2c39cd701fa95fddb1e8a85f9a523da82dee71ce68ce4e3064883b4018ea125001001a60112a1ca8ccd991ecd8f828ac30fbadfd2f3b31be6a4c8b0dd11c4c8dc9a9b15ecd1c8b3f306208e08b629000c01a6012c83bd890102da961c93020300897798f3d2af01a9b88699f901d4b0d991ff0286cfebd9c920cce3bcdb01a6d39197a90601e9f31791360006640103f7efffb1169efacca513e594e591268c9fb28501cda3e09312b2eafae30643ceae018cdf2500060185010a01830114e1e0f5bad713e3cbdfb4a909c3eec5e1d108c5d9afdba308acbbc4f3cd1d88da8186ed061b9d088a020200892d00080a0102020200084c0134e8cded0102a1a61ae20203008912b69af09b02bce1a987bd02a78dacf7b30285d3a3edcb01bccd83e5816bd192a9bd0601c3bc16800202008900000302023f000508010302060003020207002e0101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block23 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨181,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block22 (.nil))
      20 695 0x1395ca9bb53296d9b5c62ef2e7a3820e9fdeffcf15a7bef6bb34a8ce90cc3184dbfe8810b1d3dad51db6b298eb31c6bed1eb2ea2ccbfa718c0c6fd8519cba8acc703e9a2eaa51fc8a6f3f133d8b3acf124fff4e3ba0af182e19130fbd8f48d135cf50c82020266000601ef010602df010602dd01060003cca8dd9d0118b306c20c000601cf0101a2c389840104e28520cc020300890f000801900110f4d5c769f69fb409fd82b14bef9fb02ce1d4a20185e39e8f25ea818c67dc9e8b7cf9d1fd37cbcbb35ef2d1f930d3f89d64bbd1d8369cf7fc11c6ad8f53b8ca8e6fcdd196178facee33a4b3f613039c981ae653000a2f0101edaee585229ad5e7bb1de3d383db15fdafbebb14b5dbca9b148de4b2fb0677939001a380250010039f010a9ee8f7f10116d706ab020300890fb3dabc1ad9a19f0cf881ed0304b7851fdb20000802940163b9f9d336b0a1b10190d1859b63c7acf9019d90b0df0187acd9fd0602ff911a882100064b0103ae93feb9016ee094019ec702030e000e02b40111c69aaae1a10fc4d7e9f2910a88f88f8cf50887b5ce9de503bfdcf4e2f7139bdf94e9d9063ce80ab729000744010501fb0102020202060028fcb4b0d023cdd28be41ce3c9aeac17b4e789c00ef09c94da06ea88ddb804b1f3a9e402d7b192b61f9bdee2090294c416dc380006018c0106001ad5d2ccf62bc0a681f540f6caae8b0493c7b88d45dea084e73897b1fee73feae3c5b81eb1c1baff2684f381d0090284d2169302020089020206000aedfc84f70112fd068c020300890ad593f2b10103dac31ec002030089030202002cfdd6f5a501bf9bbe89cb01b290aad2e744d38ec78b01fba9a591c701b9c9a8ad9f0602c0cf198902020089030216a4a087b703e5b58e9307dfa6d4dd1db486a38f19dad7a4bb10f88be399065cd78e0198c20202008900000001b80005040103020203001e0101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightVal2Compactcomponent_25Block24 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨179,1,false⟩],181,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 410 0x19d6a9ec2c9af59115b28adb0304caa61dca020300891b9c8db138abe8fc108cc2c80304a5ec1ce5020300891aa6d59937e18b840ff795b80304958c1cd20203008929fa87d12bb5f0d81df6bbea030485831cad020300891eb89baf3ab2899210d7b9bc0303e2dc1c9a0203008931abf4fa26f8e0ae3ad4eed930a1da8d15d8ddb60ba5c8ea1f81d79514cec2c930b9c0dc2686ac9039e2babb2fafa5ef1bdb8f8911a7fabd14e6a9980ab394cc1cf599803487dec11203aee21bb201bc00052701c7d3aa8326bc93f2d132c9a9a7fb1fea95a0f906cfa2ccbf2cc082c88d06508a0bf5220007019f01000302020400053f0106e8fb90b506cefcc8e835e4b5c8b735cab780ea288ae9fce90ae68ab6b41fe4a3ccb51d8ae0fee83288fa94e90902cf8919d13300064101030203020202020226ffcaf18338f0bd9ed03dbd8bcca10ce2dcf78501efd6cfb03dfed2d59827ecebfff418ad97aace029bb0d5aa090284b317f43b00061b0131cfbe8bd7019294d3f312d3fdd7c30301f4b817d30202008903020202010300812100490101050401020205000400
      (by decide) ⟨90, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block25 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨173,1,false⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      30 193 0xae4c38ee9ab0dd69ab3cce50ea4bdcae1c3018ca3f386a7088dafac99d509c0e4eaeaab0647df0bee29000f5b01051a0113018a01050601030202020600089ebeadf3b7109eb2d9ffad07f6cfdadfe90ff6c486ebdf0a91dace9aa90cd6aca3cdc50637e00b882f00163f010db7f7ccf4d302cfac8da1b507e5f5d0ffc70fecaedbc0fd0dd7b99bc9f70da0888ee5a90634ab0af9020200892d00080a010a0c010202030204001808010302050003020200010300810302020f00380101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block26 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨173,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block25 (.nil))
      22 345 0xa01fe0122a5b6bce909bf90a7cd07d797ebe20b9af686831388c199ad22ffb2be9c2197ba82b124db989cd2069df892a909e1d6acca07f9ddf0df17f0cf95ce1dabee8cc004c5c7f7a41fde9aa8f823a1f8c3991fb2f789f70cb3938ace08c491d1ac137dc40dd764001601ec011abfadeb82229cf7b4d91dbbf2ee9b13ade781a51fbbf0dee42799baa8bb22b8b5e1fd18aaa9f5870398bad3f424bfa39def1fde9ed7b127bbe8a18829b4f6c6a805ddcbd98e0894fdc7d629bbe691d111adb1eda511ebd5b6cd259295c9921372920da064000e7201056c0107780102000202060018efc9c88d25e9c0b0a11fc2a9e4952cbca0cca925c9abcaab07dda185bf065c9d0cd629000c2f012dc5b0bfb304f1e7bc9102a080859b0bdcd3f0e90dcf97ecdf1882f8828d0655dd0caa020200892700070a0105100105000302020003020209000506010302060003020202060900280101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block27 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨167,1,false⟩],251,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 193 0x302030300051a0113018a0105060103020202060005a68de7bd9b07d6a7d8c195038d92f9e19105bdaceae58b0cebc3b4a2c907b6d0908be3063bea0bbb2f00163f0111afb0f5b0fb0bd5c59ad3950eaba5a1839b08d1b9c6a5b50ec3ebaff8ff0fdadbded6c10638950bab29000c4b010a0c01020203020400093501fdef90dc9303f681cea88f10d28ed2ea9710caa190b69304f3beccf3c1128fbbdd86bf062ef80ae4020200892c0021080102050003020200030100810b00370101000100
      (by decide) ⟨125, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block28 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨167,1,false⟩],169,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block27 (.nil))
      26 463 0x90184010b01fc0122d9d8f4b234b6a49412e0affaf705a3aa97af1fc3d3fe9023999fc2d70fcaab84d5028da5a18d2491b6bead16d4b0dae50385bc9ce306db87e1aa1997ca91cc1ced95d69320fbb1c88b13beabe4c31fc0f7e6b91192d1a88f1d959daa85130186db0e9664001601ea0108ffd5ace807d3a2f48275a6d88427adf7eaca04dd94acb503b0e1f3cf258e82bfb0238bb6ea971e89c5a7f61c86f9d2dd15a8fdb6df13fccafdf924d3af93ae23a6fcdac819e784a7c317e4b8d2aa1aecf5e4ed56999cb303ded6aef6137abf0ddd62000e7201056c010701800102000202060012e9f2a3832191f1a4bd1be9f1b4f72a91f0b6b112bcb4fac90ddec2d5810662fd0d9029000c2f0111cead9ebb1290aafbf9299c8fafa329de8d8ce104bb98a6c722b18ef1b5065c800ce323000c0194010302020009018a0102bea2188802030089020a000506010302060003020202060029f3dfb6e912d0c0a3bb0399d3a9e312e1bc80a522afbab2df0b8c9b9fb12e9285d9a00b9d96fc9b1ee2f3f2be2eaadcc9801ef3efcfa807d0d0bbfa13a6f0aacb2ec0a8cae4179eceeeb426e6b7c4f62ec9c994d80bd1cfc9d713b4e199b9134cfe0ca402020089030205000302027900300101000100
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block29 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨163,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      21 520 0x5bfa5d9a2ab0ed6e99d86ed05f3818af7d70f8ac4cedc990b97b58cb5a715f085d289f50623d408f029000c01a40128d5d5eb010380b31dd40203008901adb6cec8d10191cd8de2ab5f97e08dd943ae9fa7b307dbb4c1bd31eefcfec7060283dd18b1340006640108e68584f920b0d9fae715e091e4b50993c3efbf1cabe2e4fd209782c9a3064b8a880194a80202008929000c01b4011afef9fd87df02e0fb84ab9d03face99afc70af3b4eec391068781effdb711c7a0a982dd061e9e08c2020200892d000a02c8011b97c79af6cf1db4859adadd0c908df9da9f0eaccbf9bead07e2b78699df0dbd87af97ed061aa9088229000c7d010aa88fe90102c19f1c9a020300891ae4f384eb16aee0f69901b1db97de9b01ada585cfc901e899cd8acb01b897f6d8b90601d98717973600063b01000002000a78010584d8f0f9e30dead18ab88111fa8ad79fe71ae082f0de8506cf908c99d71197e6e0d2f90617fa07ef020200892d000801940108daecdb01029ddf1bb60203008913e387ffc137f4bacdbb01939fa9d9a901b7b0dca7a34094dcc38502a59af0b09f0601c18916c535000e49011eb7acd8eea9010290c91b97020300890302020079f2a2d7a351a5b2c1c9018f98e2d5f766cbf2c09d029fc8f1cbff028499bfc8fd0601b89516ac0202008900000302024400050801030206000302020002020600030100811000250101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block30 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨163,1,false⟩],225,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block29 (.nil))
      24 517 0x39f5c0c59b2ce2da8b872ef2c4aae521dfddf0d112bfeaa3ff35a7bda4bf0643c30afe23000768010603eb0102c68a18ae020307000673013ef7e0e22ce5c6c64bfe87e339ebedc756d4d69e44c2bc8263dafd9f51c8e3830cc7befc6296ceed19cde5fd07bbcbe11ead97890c9afced24a4b4b812929a9c27ebf9a12983e5c41202b38917f84e000801a70114b1c6d0d91cf2f1a2b302d0a1c8f90302a1b617ac020200890202060006a2b6edd90115890626000528012091deb51ecbadbe13adfdda03048ef6209212000801f9015d92bfab0102e4831ab60a000601e70111d7f484d7219c89d4ad1dcc99a8d308f98c8dc51ac39eaecb0fc8e0f0f10666f59201a0dc020227000e01fd0130a496cffd2ff2d9f09d20b2d689ff0301f689169d15000831010491d8e8adeb01f9c885b5f50ec3ea87d2930cabd9a4da9d15c0b495f6f70491bd88f9d9062def09da29000c3501088d8fd8c1cf0fd8faddd2d104dd9ddcfac70ca988e28bc908e88da1f79f038afda0dbb9062ae909be2900066001060100057201020100050601030202020600098aee84950110b005ff020300892188eec6ee010399c01dfd02030089030202000ef9fb9f9739eaabd78d01f9bce5b9bb1bd3e193ad01f7fec89cfb01ef8eebf2bd060294d818d202020089030201e5839995014ffdc00195f50203008900000067000504010302020300260101000100
      (by decide) ⟨112, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block31 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨163,1,false⟩],183,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block30 (.nil))
      15 483 0x22a0d7aca1258acbc6b30b92f0d7cb0dfce4f1dd29aef0ad991482b1cfd30671960d8823000601bf0106010005270105becea8c90121c407970a000701c90186e4bbb5010582ce23f50a000601c9010702cb0185e1fea9ab01a49e83f2bd65df8dcdeb01849b9396fd01af9ff7988301b7edd7fed10602fcec1dc328000801be0107d39eed9318e5f683d921fab3a3a30ef5e7cf8503f09ea8eb17b0a4c7d5060186fba301b3cc26001201be0113b2afe0ad0dfe8b82b309b28aacfd03fde5cf830cb4e084cb0e8cc5a8f30667970cd502020089270006018f0106000302030202000202060009b991b2c3011b8c06ef16000601850102d4e39ebd010593d422ad02030d000a01dc0109faf4f528a186b55093dda16eb9eee135bf8eb5698fabe506038d941c9e1e0008018501228bd5ece9079fdea8ab0786de94a110b289bac719bfb2d7c905cdd99da7060184a7a601abe226000657010c01820107f293ebd701199706d702030089030228cbbba80104f5d521b5020300891e00065a01019091bdf51fe4dad74bebd1ad0181faa3df018ce3cde92b889cbb0603948b1bbb2100062d01030212f9f085dd02d1ec91d716f2fb8a9d06caf7969711e5eadcf122c1a9afab067afdd001a78a020200890000002e000504010302020300140101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightVal2Compactcomponent_25Block32 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩],165,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block28 (.cons rankEightVal2Compactcomponent_25Block26 (.cons rankEightVal2Compactcomponent_25Block24 (.cons rankEightVal2Compactcomponent_25Block21 (.cons rankEightVal2Compactcomponent_25Block20 (.cons rankEightVal2Compactcomponent_25Block23 (.nil)))))))
      20 438 0x1bdcdd9ea617e985d28704a6cfd4ec17a0c9fbb40ef882c4ae0b84aaf88f2990f0ace10abbefa1bc0caae5f3bb1fa4e09a830be2aa9ce807eed2d0c926fdc8c2ab2389f0f68c319586cbb012c085c08b2be589dbc41ae1a9bf8602b7b2a8d21365f50cb264000601ea0106010005260109a4aab8ef011e9906e802030089030235a2f4de01059af8228b020300891e000a4a0130adf5df010390ae1c82020300890e000632011dd9a4f08d09a7fff0870f8a9cbd8922ecc284d916dedef6ad14a8e4d9f1060189d5e201aab7020200892a00060d0103020203000b01e8010d8a89dcec308b97c1890bc9f1bebe25d2d8e5ee23f0aecd8111ffe1d3a722b096aed307c7a2f88c02de9ec29d1ce785e9cd2d97bac4f91ba6edcb9f1ccb9dcfb40adad0d5da19c4c3b2b233cdaad9e230a4bec2a108f8a6bced05cfbaa5ac135dd20c8064000b4301070a01030206000302030202000202060022f6e5efed1fb1b3ecd70f859bf6f30bbfe9f3dd3983b4bff71fba9dc8df064bd50bbd31000c2f0105bccedc8b069c92fed93bb3f6efe33c93bb92b123eff8ae871f82b7e6e50646aa0b9502020089030205000302022e00240101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block33 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨157,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 473 0x12cc8cef95f1198983e7daa105a8d1a19bad0be5c899dfdd07c7fe8ca0a317a5e1e0e1af062582098629000c01b901088ed4efdd010ffb0685020300892594b8cae501038f8b1e9c0203008903020200018ad6bdeda726fb80e99d01f7819ef6e30193a5e1f2d901e7c7cdf78f5c8cfbfcf906028dd418ec4900066401199ab5a9ed1085d3e9d704da9f90d11eb3a8c6f90ed083f18f04bfe79587064df9a901978f25000601ec010a01ea0119d2f1fe80bb0a89ccaaccff1af8c5ddf7910bafa08ac3d514a2c0fac1cd0a84b8dd85e1061fb108d6020200892d000a0280011094e9a99ee70a83e9e5bbad1cbcaabfa29d16abaafbbee31bf0c0c3ae9f08d7eaeb87a1061ba908962900073b01087a0102060017bdeda6adab13dddd8084d113a4fdb4d9af0fc4ed8eb0d515e8d7bce9f501fdf0d6fdff0618ef088202020089300008018e011ab0c6b50102a8d51bf90203008902af80cdbabf75a2e8a8f52491f1faaf019afab9dfe175e7d8dc9f01e899d7a4dd0601c8b916fc35000e4301238fdce301029afe1bd9020300891cdacd9fb101c98bcf95ff37f6878fc501e4a78986934cdffba09301e8bca0a3890601bf9a16e202020089003a000704010201000a0c0105040106000302020002020609002e0101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block34 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨157,1,false⟩],223,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block33 (.nil))
      25 863 0x5e87e6a9011a9306e7020300891ffba69821edcad4249cb89f03058ddd22861f00080394016fbce48b39b1d5d901a2c099836cb58ad101a497b6e74bbad2d5060386921bfe2000062d0103021d82adaebb09c9d1f3e91e85c6a6890acceaebb71bd098d9ff1f8488a3a7067fd79b01aa9f27000b03c7010604ec019fdc939729eaae8ef439aff1aa9619c880fc8a0fbbeab4913786bcafee09e6e2dbab26e48f9d8406f380c2b923f0ad849233b5f09fb41e9ba5abac29f486f68514d9bc81fd148f8ee3b3318cbba58c16f0b4a3a70acda5ba842d96bba88413468e0b99630007680106058a0102d2c518e902030700060191015199f1b623a2c7f93b87f69f0d90cce20cd385fd46bd86cd5ea2b4f330ab8bb638d494a60adceae922c2998f5cac99df538883a52590d9e85beed2fa2df7a9bd4cb2adc424d393831202bee718b24e000802ae010aeed9ada211bb9bfbe7268e81faaf2cdac4c8f40392a5b4e52edcf8d3e1199cf4c2a01eb1ce81f208f1c9f0b10902acbe17e4020200890202060007e7b3efb70115f00644000502f801249acb972196e788148cd7a60304a38820e012000802e20147c4d2b42cee909c5ba994f733a7b1d30dd1dac301a6e6e7fe21b69d8601ada089b552e8b0fa2ae6cdd659a1d2b13ecb90994dd7bab43380f89c18f5b98901a4dfa5b836c38aba0daba18c52fad5e11302f1d11af65500066e0107bc8a92811d8e84cbcf1a8894f9df0ceca4bcef1196a3aee50b88dac7bd066aecca01a3e125001002b30118c98dcf841ffbe0cb901befc8fdfa23a29bfa8643a5e1e091048c97cd9622bcbfdbe646cc9d8f871ad6fed0ca0901ffbd16d3330008310106dfbbf3b8c108f9e2a5fda30df3d0a5efb1108df6d8b49310c6b1c8f58d0c81e4eefa85062fd009f229000c350112f0fef3b8d90dd7b6bbd3bb099786ab849103fdbdf39ef30ccffb89f3890eada0f4eaa7062cbb09d52900065f0106010005018a010201000506010302020206000cb0a3eeab011180068e0203008912d3a4e8930103a9931ec6020300890302020042d1d89aa510e9a09fb701c8d9ba81fd0196f182878f59f5adf9e34ddcd0aaa706029fa1198e02020089030205aeeda8f721c0e4dae902f5d68b851f87cdbcf716dfa0fdf5158ab1d7db065384e00198e0020200890000007f000504010302020300280101000100
      (by decide) ⟨111, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block35 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨157,1,false⟩],167,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block34 (.nil))
      20 929 0x5e0cae4b917a6bebda40c95ceace81681b3bad016b2e1b4ef06fec49ee91ce7e4fd9e05d9b99c950e8cb4908317f8999deb0ce7a98daf1ead9ce69a16dcfde6ea07a8e0d0e41edecae0b907d09effb009ce96aaef07da8ecb8309d885f6c21301abbc0f9c65000c710116c0c8d6f30af7e4b8d617e7aaa2c3189182d5b71a85c6a49a0ebce285fd1baca7efea1bd680a2de21adfcacb221d7d4dfa60b99bd88d422feb6aaf6218fc1bee815c6dda0cb01c59cb99a01eef4ec8e06a08faa9217bba0efae1becbbadb213019ab60ed965000c02d3010bfbdb9ee70e98ca82f119a8f3f7a31cd49a8db202ed85d7970589f4bba1109a9eafd313c5c4c5e209e9c8f0db0d94ef86ea18a598fb9c1ac287dfa616bbeea08c18d8dd84965af3a98b048699bf9a12e998e9ec24dddca6900dd4c7f8cd13018ed30e990202008968000803eb0102c9e1b2cb0126a507c70203008917e3809c12c0fba3159be7db0307bd9d25e520000801e30152fbe190dd3ad7f790fb27c6ecdc9d0fa382dcbb2be7b6a6f731c1f3e9830602e4801f8824000801e5011ccd9ad089010180f4fe01bcfb02030f001001fe010782ceb9cc2898aad2c221df84e8ac28b692b4840bf988b6f10285a7f68e26d5bee5d102a38fd7d014ca8983d81ba196cfb014e7f0e59a0af490a4b715e5fcb1bb0bf29bf0d819c0c380fd2097d0ccd517e293c9fd1abececd9e128991cac61375c00da764000601fe0106010006018a018df8c9bf0122e807a8020300890eb38fc70cc5b3ca13c1d39d0306e6af24cc020321000601d201239b98abf75cc7b2b7e50196e0e4a1d31e9292aef70194b1bee3d31dd5be88f70602f9af1e8a020200892a000532018d90af8113c6dbbf991198e9df9922d2b4efb10a9fd4e0d11aa49ba4e3060185b68101b6ff25000d0283010601a101e9acb680219e8fbc8b0784c0cca61f9fbdb3d319c9fe8fed0b96b1d2b11ee592a6930997dfc9f918c1b3dcef02f48180d516c2e1d4b7088f9596fb1ba2f280800cefa5c2c402b9d5f3951ad4d2dac224e392d7920799e69ede11a8a69bae136b8f0cf302020089670006019301060003020302020002020600059ae7ca85011c90071500051101030204919ce5880104f0ec2380020300891100085e010190e7abaf2fe8d3ef529baff9018ee2d287019af0f2bd019da6f8fb060389f81ce22200062e0103020cfefaf7b9028397c1e308cfe5cff520c1ed90dd02b7d0c0e703b1f9e28f060186f8d801af82020200892c0005010105040103020203001e0101000100
      (by decide) ⟨83, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block36 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨151,1,false⟩],285,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 436 0x2bd09892931bfbc9e6df8914c4fbfe91ab13a29197a59918e5a9c0ce9719f2e1c8effd0620d108ec020200892c000a02f10111a5eafa91ab1c85e08ee2d113ea88acb7fb1ec9fdc189a116e4e2acd71ad2f6b2a0cd061cb408aa28000c01a7010dd79fc50102dae31da70a000501a701d1dcbea18702899bdbedcd01a3ddac909f01db9cc9dce501e6a99cb8f379d9ec8e990601eaa7188b28000664010bc481b2d30fd7b687a915e681cf9b19f9b6a3f114899d819720a7dfc7f50643ddae0192c325000601c3010a7c010fced780a7cb16fa80fceea9148b9df6ff931bb6c7f3c5f11690df87db8f0ea7bfa0cced0619ee0896020200892d0008019401288fd4df0102b4ba1cbf0a00054701dfc5d8add50288bf8390a73a86c3c2dd62ffeea5af01e0b0f7a4b949d5c59ceb0601d0b517b602020089010400812e000a45011ea599950102a69d1c9f0203008901e4f297a7df01f8f39daaed028984e3ebc7029d85e9eed56e8a97b79301fe86f497b10601c6e7179b0202008900003d00072e010a0c01050401060100091a01169288db0101fbac1b8802030089030202000302020002020600010400811e002f0101000100
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block37 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨151,1,false⟩],229,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block36 (.nil))
      25 748 0x169b83b61b81bcb717b99af517edf88a0402dfff19a8160008700166ddb3ef549ecbc9099fb4930302cbbc18f0020314000602ae0169dd97ee2eb0d4a61ba7ea944d8ff8d32ac5aefe5cadbdbd49a4d3ab0df88fe348dc9df90dafdab167bbc2a62c8efede19aaafa54b92bde409c4b5893bacc3c857b1adb128c7f48f1202b8b618a00202008952000502ce01a5b5c4bd0116e006d60203008919eab38d24db8efb1fdd9cc60304b8e621b21f000903fc0181958ae235e4fd9224cbd8a867af93c349ddbbbb01b298fdbe01a0ffd8d42ff7c49c449eefd3018782aaee75e986842ab8f8b4018ed9ecc043a9def00ce7a0ac4fcadbc70ccfe9e525d886e80196c8e4d9130380a91bb957000650011393a6b7fb02b5c7ca9915ad80c68304cfa1d8a107fdb2c2df1688b0d8f5066f8c8201a6fe25001002940136ee89d59902eeb78bd706e0feaf91030289d0178c1500093101df80b7b3fb13dffffcf9f9098bd0d2d1db02edc7808af101cdf8a2e38f0aa0ec99e0a50631c20a8b28000c35010faaa4d0bd8304e7cedfa3e910dcabcebafb0699d5dda1e108e0cc8dd3e709a1fdb0f7b5062e9d09ed29000c01c10102020203000601b70102060007ddc3ccc90111d7069d020300890a84d0b6a60103ba851f931c000801b5015185cdceeb42c3fe87d10184ef939db376adc3d69911a98bcdd72e9787d5f50602aad619cd250006630118d3bac4cf06cad78ebd1b9683eccf098da0b6bd05bed9abd318f1d091990656ab8a019be125001001b70119d2a7f1e28316f582b0cc8913d4edfddabb10f7c8bcc4c13899bdbbf702bab6ec99bd0626bf099c280006540106000200052101cc93dbc70110cc06940203008902a8d3fdb501039ef91ee8020300890302020001cffffbbc855e8d8abae72fba84f6dd01b89797f8af6fa3b3ddf90192e986f2eb060298af19aa0202008903021b9af4daf106c7fdd9db18ac8df4c903d996f3b3218cfef5ad0c93eaf3ff065185e3019a8c0202008900000079000504010302020300280101000100
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block38 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨151,1,false⟩],183,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block37 (.nil))
      16 512 0x1cc2d7b7cf1a85a3a1cd0d83ebb9fb0ac6b7a3f90a86f9d2df22e8dbc4d9067a950dc923000c03fc017283cd9d01249907bb09000601c40131e9e0c70104e0b925a80a000c01c50101818fa7e2c702cbfffdf55afcb3c8a70187d2f5a4dd07cfc7cffb10a0ed98e90602ebf51ed626000801bd0111a7e8a2fb12a7da8c8905bbb1aca306bba395b106d4ed90e706d9fbf6a5060181b8b701bacc26001201bd0117cce9a3fb1cc7f5a2fd19dec1f8e31ed9cdf7e516f0a5bec31e90aed2c5066fb00d9423000602c201020002000602be0103020200020206000dfbf0af011d9f0791110007018501b08dcb880104ec8323d80a000c01850156f5aacb2bbac899679bee953be18be3728af5c57cf9d7bf0602f8851dab1e00080187010de2a9f1911c98bcb1b30dcaa08de11c80b2ce831ef1cff4bd1286c1aebf060185a1a801b2bb26000659010c01850106d0b595e3011b9806f802030089030201bce688d70104e6db22dc02031d000a5a013aca8cd953f5f8d36fd185810188fcf0fb018e85d3ad2b96fa87060383c61cc42000062e0103020efddcc5a51deac1b19f08bec189a517aba5f59f13ccfcd79920a2a2b8bb060184e0ce01adcc02020089000000000302023300052f011d81959c8732f1c9dd9123daf8c3b339cbad84bd0f96ec95ef06d992b2f90648f20bb502020089030206000302022e00180101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block39 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨151,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block38 (.nil))
      17 432 0x1595efd10135e308a3020300890cc4908b82990103e88c29b0020300891d0006440104aedee7fb779eb8fdf15ae4de98d3429d8cd4d1758ba7b7e763aff0eced0602f4fe22812400066e011288ac96f9016be8d801cef10c001202eb0113bc80af0132c7088f09000602970117e8b9a0d70104848d28ce0b000c02970118fdf0dced7e9ed8f4ef2ce8ad869501ac89f38715cc9edea136cbd8afc306038da521b024000661011dc6a8d2e90ef286859b1d8ce8d1b10eb8c683e304e6e88db509cac5f6970672ebdb01cb86020227001001e4011ea8f2f5bb01c5cefee50f909bf4db1286f1c3b91fa98088c708cea1deed0601b2a40fc224000c2f0101c3cfc5bb12a186ca9d698fb9ef11c6c6bed11bd9ce8ce702c2aa81950601a0c80efe23000630010601000557010e9da8aec704ad8fdd910dccb68bcb03dc9dba950983b79b8b11afa7ecbd060194a90ebd02020089030202000202060003e3dbfe990127e707da3a0006270101bdd88d8c0104bea726c4020300890f00082a0109edefb30103a2b01fd602030089030218b0ab8ac90178f88e01c0d70203008920000501010504010302020300160101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightVal2Compactcomponent_25Block40 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨149,2,true⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      45 444 0x1091f1d6299aa6a61e80a6f10305ea972287020300891caffbe821c389b427fafab30305b8d621f10203008929a3a0a025eef7e116fcb4ec0304edd920f40203008913e586dd1898e7c21388b09a0304c1f020810203008918c080a213bacbf517e4fae30304b2de1fdd020300890e88fdbb10d7fecd299d80d00304a49f1fcb0203018200064301060003020202060013b1f7e5b624faa6d19c21dcd2d5d30b8a9ff0e8118befaac1039dd3fbc91697a6e5bc1fb6ca9ade0a95bbb4800903e3cb1ee53b00064101030203020202020201a6ae8faf18e394afae10ee849be328aaeabbe229fec2fce907f59093cb01e4fdceb80bade6a38a059dd3ddf70902f7e81cdc3b00061b011aa6e3fdbf21aedde2a70ff3c2e5e30302e0e41cb51500063d010202030212baa8f4df24c4bdbf9707afdfadf219b9f3f8aa0285bfa1d11d94de91a525b0d09bed2b90f9d6b933acebe1810902a6e91b82370006520128f2a781831c9696e4972fd8f294970302869f1aa30202008913fae7fbf1368efdaacc29b78cfef913b6e8a3d32dd8a7b4cc0cd7f0abd31c9b9cfb880b8092add31ac3befd880901fa931a85020200890302010300815600570101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block41 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩],151,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block39 (.cons rankEightVal2Compactcomponent_25Block32 (.cons rankEightVal2Compactcomponent_25Block31 (.cons rankEightVal2Compactcomponent_25Block35 (.nil)))))
      18 398 0x3bbc89d8d0130d007fb020300890ee2bc971dd6898d1ddbe4820309bfd827e92000080299016febcfdb1c84a3ad50edcdb576f6aacd35b4eadb0ff7dc8306039eb720de1e0006670113e7f29195189c9a82a50f81c78eb913b5eeffc906adffb3cd03dfcfbe810677e5f301c79025001802a4010dd6a7b0cf1aeebc87cb1caae1bffb07a8cdfec91ebd9db89715b6ea86e10601a5940ef824000c3001019edcff8f04fceddc951a9797c8e11df5a8a5e71ed4f8b8b5109183d697060194df0eb624000630010601000501ba011ff4a5a4af25a9c69c8d08fceab7cf0eb28bafad0fbcdee0f30fd8bc9e81060189b30df802022600062c010202060005d1d69ee50124f007b5020300891ae396f31b96ba9412b193ce030799ff258b020300890302020027fdbd88b376f8b69a996482b7859305d882cdb501a08ebfa5b3019cabc2a8a50602f7ad1ebe5200062e0103020cfaa0c8c7229e9fc3a121819597f7128df1a7ed0f90b6f7eb0ec491d4d1060185eab801b9ba020200892c000501010504010302020300180101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block42 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨137,1,false⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 45 0x200a01093c011110010612010c100102020603000c140109080103020500030202000202060b003a0101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block43 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨137,1,false⟩],225,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block42 (.nil))
      32 213 0xa5c010fd9defe1c88a2dc0e91be9b0dceddfa040383fb1ac90202180006340108daeeff34dab6ee1df0f18f0302edac1a8f02031400067a015e8cbad40aa1ba9b60bfe9a00302d8ad19bb0203008916000e01800169e3e4a22b8dd1ad2194e79f5aeec58d1cbbb49b569592894c9ca7fb0dc6958652a4e58e13ced29909d5e88b43afc5f972cab5d333f4a2de04fcb5873ed692f553d3ef9d6df182cf1202a4e3189f0202008903020655001634010706010202060300150a01141601020202000a0a0103020302050003020209003a0101000100
      (by decide) ⟨112, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block44 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨137,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block43 (.nil))
      25 82 0x302030247bf09ee080012160150ca08c10400121601579607c6008203020209000d0e0106000200111e011e32010d1e01051801070a01020002020605000b0a0103020302050003020209002c0101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block45 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨131,1,false⟩],333,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 150 0xa81ce8cbcb90be0cfa195f102d0e69fc5a504afe7b49edd09f0eec4b7c9039f98e8e5a70640dc0d9f29000b54010a1001125001053a01019187a4c6d304cdc7eec08107f581848b03c4b5cafdb909ecb2b09aef0b8dfec4baad0637a50cd8020200892c00071601090601060e01070c010c1801081001050401020206000302050003020200030206000104008114003b0101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block46 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨131,1,false⟩],235,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block45 (.nil))
      31 473 0x329ab8d838e5d5825392c6aa59dde2d41eda95e825a5b2923fd2a3ba469dbfe406a9ea9c0cf586c627a1f7ee2ded949864eea28f6bb9beb95ffe99b366c9b5dd05ddd2c330b5f1cd1202e8901a85020200890202060018d894f2ff11b2e2b6810c85edb3de018de1d8a10fadc5e6b7088893a9b902db9ea79616f199faac1588d39da60a90c7c1e904e3d2bfc61ccca7b19b1be6aefbfa14c0fcbefc0bde8490de65f8b5a10bcfd997bc03d2d99ebf0ebcba80da137d8f0fd401b9000e019a01050e01051a011301bf0105060103020202060016d48da09f13aee2fde002f48fd1a50febabddf314fed8a4cf11d9ae8290019edad5d50e95f6e2a31cd4eeb2f105edd3bee61991b7938415ec8cf0c511d3eeadaf0eaec48af01affb9b7a104989ec39602d8dce28513c1f0d1cc1282aef0bb13619e0ece6a0016390115dd95a0c10fe8e5afed0df68cc39b0881dcd2c706eab9bc830df2e9d8a1065ba30eba2300164a01020202000b3e01e5fda995af21b7f4aff10683a3dedfe501bedea9faa705b097eae9a503e0f2ebd7b9064ca40ddf27000c3e010302020008340104c1d5c5f99308818fbfbfdd09b1b6cdfef31b8781e6b10b8680d1f3e305cea6b88a990643ed0dae02020089030205000302023300380101000100
      (by decide) ⟨117, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block47 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨131,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block46 (.nil))
      27 307 0x81a014f8d098204000d4001092601060100122e010801a8010802ba01820302618206d70082030202000d001201ee0111f8daf7cc0b95b4aab5029d90bf8d04c4a596d00fe1d8f19c08feb2a485068eb8dd02ada390a008bfd8d6f30ae6edaeb601eec9c38e1483c08cc20bb3d4e4bc04d0ae97a506a8d6d0c308cfeba88605c5ce90cd0fede1f1f10ce3c4dab81301c78811c064000b440108019c01090192010202060013bea4e0c51094e0cdd10393e3e1e31b8ad4cebd14fbefcae30ea5d0e3db0601a0ed10de28000c300109f4a5d4e310d083ecf114b8ae8afb1b948ca3891cc085c1bf1ce2b7adfd060195c210a4020200892800070a0105280105000302020020bec5990de5acb70fe6f9d515b0d58a040395dd1b9602020089020206000302030202000302062d00300101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightVal2Compactcomponent_25Block48 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩],133,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block41 (.cons rankEightVal2Compactcomponent_25Block40 (.cons rankEightVal2Compactcomponent_25Block44 (.nil))))
      23 226 0xd0e010501840105000302020002020609000801cb010bd5fd29fd0cda020300890b000801d6011b83ce9920d5b29927dbcf990301f6e411b202031400064201109886e315f3b98012b4c7be0308f78a26930203008913cdbdb8f703f4decaef0bacc0f7a516f3d3eb9f13e1f488b71391c7a7ef0601d6f610df020200893e000c0601030202000302020206001ff3b2f71895bdce19919ba10306ce9423c40203008917a9f8e42685f0b62396c5b0030699c622cb020300891282969d26c4a0ae0b819bc4030681b022b4020300894c001d010105040102020503000a0101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block49 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨127,1,false⟩],367,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      27 366 0xdfcc7d30102aaec1dc10a000502a10184deeba98178c682c3fb66d7a2f8895abeba93835886a598b520eeecd1bf0601c9f618a024000670010cce8fcda502eec595c7128ea68acd08aedbd2ef11db87dba913caaa909b063aaf970193c625000601a5010501a30108019f010637010206000ab1cfec978b18a782cbc5c924eebaab8ae3099dfcd984a103dad6e29cc7139cafab83b50611f607b0020200893000086a0111a8afdda4ed2284be8ae6db038c85d2b7f103558f109f020200890202060022c4bbb1010280fc1caf0203008974b5acefeb0193b0f0dfe9259999cdc34494ddbdc10185c19783a70192ca88f7d50601add017a954001153010d650124e2cbf90101e1ba1bc60203008901d8e1b6d28302a2bacd96f102a496c1f79b34a284cb8904a4abc29f39b4aabdbd060198ab16d202020089003a000504010616010600098ad58d0101d79b1b950203008903020200030202170005040102020600010400810800310101000100
      (by decide) ⟨183, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block50 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨127,1,false⟩],285,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block49 (.nil))
      22 627 0xe9287b7ee8305e0cbdfe7f106d1bec5b29b16cae4f1f78910859292cd9f0eddceb2debd0626e709d229000e04e7010695f08ff39b15aeeffeb4f913d8b6e3faf307bcf390dfd11afb8281be9713f2b6e492a50621e4098b29000c01b90106b0a29ead0110bf06b2020300892b82c3edab01039ca71ffa19000901b901cbc4c5f0e701dbb9abdcfd019fb597d19f01afa9fdbdb55595fbc6d371e7d38ed9060296ca1aa22700066401138ef5e3e307b5baaa9112cfadc1fb06f5f288a91b968fa3ff19c9d19fdd0650c3d6019fe325001001b90115f3a791e2f30c90ab95e7c110afd4efb88b06ccd8f3bcd915ddbf98c2cf01fceebcb4cd061edf08f529000c02bc010492ecadef010ed5069b0203008921fdcfb8cd0102eedf1f8919000801840101e5dd90e0ed01b4d5f68edf3492b7a4d5038b9cd2c701bed3f2aa910181bdafc7d30601f7e619c528000601830117cfd792c114a9b3f5bb14f7d2a0c911d1af83c316cfebedf50ca9d6d5ff0647d0d5019baf25001001830108a0e4e2f5010dff0694020300890cc38cc9f70102ddeb1ee5020300890302020028afce87bf0186fef8c6c501a8d288e2b70c8a83bebd1f80a5cb8b01b9bfc989810601ecb019a848000664010ef3fcf49b1787f9d6f9069de5c3f30eb1e2a6d11082c8879715ffa0a4a50644a9f40199fd0202008900000000030202300005350117e4e29b828321e8b1bf83f10eb3edb68f9b18b7bcda91890ce5d4d4949f0abbd9b9aebd0618ab089229000c3b01030100053b0105acdcd8a4cb08a29fe5d48911eac4dc82a314e087e9b1e1079bb2e6a28720dfcd8aeaf50616ee088002020089030206000302020002020202063a002a0101000100
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block51 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨127,1,false⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block50 (.nil))
      24 731 0x49f8a2862f86dbbe0db8e3a403038a8e1b90020314000602960118a497d845e0f39f21aabdad4ee798f41ee7f7cf4ca4d39627ee9da455aaf8eb0bd7bb82399496c914dde0d7429abc9e2befb7bd59ac9384129b9af93fd7f6c05a92e58929acf1df1202f3bb1ab90202008952000502b6018ab5e8d5011b8607a4020300891886e8e6bb0104a1e824b5020300891c000643011096acca010387b91df70a000602a2010ab590b3bb09a48ed9d903b8d3b19302a7d1d7b10db0bfbfb71af1dd9b85067193d901b68a250006038401080382010503d801b0b2dd3be2cd8168fbc5ae19fdeeef21c6a0e44af8bb887891b3b52993dcf616b5ce943fe7e8b86d80e0e51e838aa63ff1fcf269a4979625cbbc9b4efdd6bf5e84a5ef70ecc98b1202bbea19974d0008310108bae39fb28b0d9a93fbf3c902eebbb9c6e307cdec9688a10188a7afa2c703c0a7a494b5063af00aff29000735010601f30181f8c8dcfb109681dda4990cd4d39bfbd3069a9492f5f108eafcb0d0f70da4b9a2f2c50636fb0adf28000d01f701020202000601ed010206000798dbc8b101158206e502030089159390d59301048dca21fb1c000801eb0101aeb9d5da5ee8cfc46debb88801c4fdf2c072d7d8ef2386d2d93289bb9d01899bf5d56fc4bfa501c6d6f9dd078ddec8018688dc8b01c9dfe2f27a8edcdc33e2c2ba018af4fcf201b1ebe49427e8c38b4edfaaad1302e38f1bf55a000664010b99f3e49f0df1c1c3e517ffc4bd971ad7929cdd0ff680b5eb13b5c0dea10666d3bd01a9eb020227000e019701079cc1a085bb0f9cf2e0ebd90affc7dd939312fff99df9b102d8cdaebbb708b19fbce585062de20a872900064c01060100055e01029db6d4df0113de06dc0203008914ceb8abc30103edae21cd020300890302020012f8dbbf019dc1c19d57d1cee70f93d2eb7fa4f4d56bc0cea50602cdad1bcf0202008903020cc2cbb5ef0160ae9601a8830203008900000059000504010302020300260101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block52 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨127,1,false⟩],183,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block51 (.nil))
      17 495 0x16d4e681cb09abdde6890dc084eea316fcd2e10bbccdc5870ddddddbf5060191a10ee623000c03d3017aa986c5012b8408910203008909f4c4fe8b0103cfe928d8020300891c0006440153ecbdd8af03caa7e7957fc49889a72fa282988d58f0d79fbb7e84e1e3910602e594212300070381011797faedf501679eed01cbbc0c001201a3010b84d1f38305a1dfe1b14082eddb1fec81e0c91ed89e909f1784c0b2bd060184b60eac020225000636010602b60105028501020600029f81d3c70122e307e4020300891a83dbba0d97d6ab1980e7e60306e5b726f52300086a013ad7b6bb4b9edaf73cd99ed94da0c3957089c99718c1b4cf0602f9c31ffe1e000601de0110e5b8efd7016d90ca01c20b000501de010e01970106e5bb899b0120a907c90203008918a5e1ac1cfcfbf822e9fd970306a89325ed02030089030202003d9be5d3f11ddec7bdcb7fdbf5a1f9609ed78bd3019cc3e6c0e50187a5deeecf0602af881f8f4e000635010302030210b2c8fbcfd510b38f96c6d717f4f6dac7fd17f5bcf5beff0e84bac9dd9929daeba19ceb0672bcce01bda4020200893300084c010302020300052f0102aa96d2f32a90fdbec1298d81fd8b1fd485a39927cf809f8f15c1a49c8d0656d50cb90202008903020600030202000003a2c11bcc020300890202063c001a0101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block53 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨127,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block52 (.nil))
      20 440 0x3022ab010df008208000702d60106410182030201cdb314cc0800085001030206ab8ebaad0bd1a8ad9f16a9dc8a951bcff5fd871784d0f0d11be28dab9306389de101e68402022900123d010aaa0982040005090186f70fbb008206000624016aa019e2008203021af1a6d0f90142f08f01e1cc020316000b6001071e010c9d08ec00820f91dac8e4df0102b69d2ca3020300891600083e01018e9212ce0082030207cd9489f90df2eb87a30db3f9f6c113d9d0f3eb0481fd898d17bc95b4c7064be1e301ddb32e001201ee010b86c4a510dee4a332c6a8c00301d3fc10f612000c1e0112d08aaf30a7bec00de6db800301bef310ab12000655010601000501ae0101ec92b69319808f99a1089dbbadab5d87e2f917e0bddeef108c9bcbed0601b0ad0fe50202250006260102020600030210c308b2008216f9d69222f0bcc41f9a97a403099fac2a820203008903020200658092f09371f9ddd4a109edf68bab16e7c0efb94fbff7d3ef75f1d6c3ad0602c78122c502020089030204fcddf0bf12f4dcd5c512bc8c80b70495b7b4bd17f382e68b1bec91f081065ec3c401d28d02020089790005010105040103020203001c0101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block54 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨113,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 443 0x6ea7e78c938d01c8c3a5ddc7a904ad8e848c94ea0587a9c2ddc98606d8b3a0e9978d07b2cedfbacba9039df0a08098df028aaf9fdd99a5084bed09ba02020089400009039401c4f8d7b805eb95dc8168f3b0b10353e6f372da13000c790104cf9aeaf455e2dc9c11d9b8b90290a58f8c01faecb88503f9b88ed80386de9e9903b5aeeaf508028cc912bf020200896bf5f9dee62592c2e98f42c9a8b48e6cceb9c3e8044dd19870be4a000e01d40105a084a6d90197a4a2a90284b082980348fe936eb315000c01e30101f599deb787d904aacdd9f581da098adbf6dab88001aaccfb8983ce05aadb8093bab107e08efbd1b4b2038adab982bbe802aadaa1a7bca50834da08b80202008941000b1001d001e9008205000a019e0102b501e4008206000801920102b5d1ddbb8f01a0bad193a903e8a69cc8dc02d38f90a0f60401c6e7119c02020089448799d1816494abadd06facd6fadc1ed1a0d1fa0439bbfa68e202020089000042000b3001fe01db00820500093401909cd8926891f4d903d087a4b20334a0bd65ba020300890302051a0007140101eb01d7008203020500030206000302050002020600010300810302051d002c0101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block55 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨113,1,false⟩],423,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 195 0x30202000501ba01a7f9e7cc8b05aade8a87ef08dd9dcddc810be081f097e504f9dae6dcf70687c4c893b70635c10dc628000e4201050401077b0102efc7dc9183089ee9efbdcb078fe9d4e3f30cbf8be890bb45e2969bcd05fbfc868d910630a40d9728000e3f010835010beeacf4f0bb07fdd1839df90384a1fe81b30cac94dbb9a108f78c9ba6d705cdfae587a5062f850d8c020200892d00071001081c010908010302050003020207000908010202060003020600010400810c003b0101000100
      (by decide) ⟨211, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightVal2Compactcomponent_25Block56 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨113,1,false⟩],319,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block55 (.nil))
      33 276 0x2a4e088a1af08a995e397fd06bba5d4b3af0387bdcce88904a1fbc5b2ff06b2c18ae8e1065b980fbf29000c350107d7d4dcafe70883c5e1eaaf02bab781e7e502e6a887a2ad02ef8bbbc7d502f0ec92e8dd0656fe0fad29001501a601115101020100063b01cce2e4a68b04d5f4b6b6e904e3c2c8d78305ecd49ae7e103fc9e9fc9d709efd9c3c1c5064aa70edb020200892c00135b011145010a96a7aa9fe905f8f1e8c59f07a0b9958aab038383d3afe104b8b6feb28902bb839bd1a7063ff20e92020200892d000a0a0107410107060103020202060009d988d2959101a8aff9d7e505fb9083a5e509ca99a8e7b3038dad97f593098185c6c4890638870dde02020089030205000302023a003c0101000100
      (by decide) ⟨159, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block57 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨113,1,false⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block56 (.nil))
      31 451 0x60a01060194010602ea01060014dbc6afc10df8cd849303a0b6f8fa10a2c9c5c20b95f0f5ff04b2f7cad110f1aa8d8506dcf48c8077c4b8f80df9d785c003a1c0faa713d5909cc60fa18ed0c808be95a59a0ec8b7cd8304b481cbfe1089e1afbd03b1bcd5d70f879cb9961301a894129466000c01b301509fb0b93e81869645a78dc30302e2fa1ad90203008903020619000d0a010a0185010202060000029ac118dc02030089020206000dc7b89d940cadc2e99d06abf7e5ca11ecffd5db15d6d2868014bcdcd2890ebb91ceb619fc99bec719bc93d7830aadabcb8d04abe0c7ba0391eb93c30ba595dbd10a8ba0a7da06fbbdc3e812bcc5b3f919988083ff0df4f2d7ff14d0ada885130182d710f877001639010e93da9dfd17c6ced9f11abfc0a48308d8fe9c910591a49ac70fa6db9be1067ad610e0230016018601020202000a7a011a80dbd9a916d2ba8a8c05eb91fdfb0feaab9cb006f8ecc1c303cacaf2a610ecba90d61aebd3af8b15c6878cdc01bc8980d00eddf89f800bafd6cfe31cfbbce6f919cd9b97dc02be97f4f60cbdb193ab1badaeccaa10dbdcbcef01c2c2cbad1366c20ff7020200896800080a010302030205000302020900380101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block58 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨113,1,false⟩],157,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block57 (.nil))
      26 329 0x4000c10011fb41689008206000a01e60127bc15e7008206001001e0010601000901c4013489b9bc10dbe1aa3b9fa2f317f1cae11acde7f434c8f0bd21e3d1ab3bded9f432af82e40f81aad239c4ec9b1697948918f3b19c32eeb9e520899ad33a84a39c309dfeb60cf0a6a437b3e7ed14868fdb16e2acee30ddb5b71df896a537f39eee2efa95b40bccbda2368ffeeb12e2a6d92ec3c7de0b95efcc35d9b19512abd983228185e53bfc8eae09b2cfc923add89237f98fe0338384f42601c69910de0202008901a2001052013dfb0e86040006240111018001092e014ca30adf0400062e010a5c01062001060100105c01820302598e089f0082030202000d00082e011492d0f2ab0cfdcfcfa908f4e1aa8301dfe0878128accce703d5c1950601c8f912f00202008926000c0a010500030202000302030202000202060f002e0101000100
      (by decide) ⟨78, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block59 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,2,true⟩,⟨37,1,false⟩],115,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block12 (.cons rankEightVal2Compactcomponent_25Block11 (.cons rankEightVal2Compactcomponent_25Block48 (.cons rankEightVal2Compactcomponent_25Block47 (.cons rankEightVal2Compactcomponent_25Block53 (.nil))))))
      17 172 0x30203e2b601f6fa00820a000c7401060100072a0117d214a90400072a010d01c00103021fdd14e20600061e0106340122f11481008206000e1201081e010202060300091a013dfa0cc40400131a0182030247d00ab60082030202000302050003020214000a01010d460107cbecce9c07d3e4d28d07daa3f89807e29bfc8907eca98cd307f4a190c407f792cc9007fae0b6cf0854fba56bf1020200890302060003020639000c0101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block60 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨107,2,true⟩],359,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 336 0x20214c6adfafd06a684b1b303b995d5f103039eb022df17000501b5010502aa0102020eb0b0b1e70390fe8bef1d9dc495a211fe91efaa18fba391c6088c97d8d218df8dfa9305cfd992fc16a2cfb4bd0902e4a821b43500053d0105750122c2c3e5a8178bfd99fe05a0d5f4bf1e8ae3a6fe22fd9196be11eba7a5bf139ea28ebf05dba3a5d5078e9e8ed50902b8ce20b8330006760109a8a48eb21cc1dcfdcb028da29e8615a6db8d9f10a0ccfecd1ab4badfc518fbedc9890985cb8ea107ccfdf7e50902aab41ffe020200893700050101020f90ba8b9617b9fbbedc228688f4d803838580df10a295e49a1ce0b7f1c320c4e1a09d2397e4cddc26fc8dfcb609028d9f1f913400061b010ee7abdea51380fdc2bb13ecc189d9030286ac1ef81500081d0113d4f7b6951ca4faafa315d0bcabed0301ed9c1e95020200890302020203020103008123005b0101000100
      (by decide) ⟨179, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block61 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨107,2,true⟩],229,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block60 (.nil))
      40 467 0x3010007019f01030100090199010fe2eb8fc80ef2acdf9d0abff4edc613c9e5fbe30ee48cb81483c389c80fd18b97f103f5def8d31192fea49605b7d284f801859a93a114dbe2f60ab190e18e09c0d2b0e301bef7a1860ac8e8afa308a3e0cfad0aeaedeef308c5e68efd1301bbc5139663000c019a01060013bc8cf214b1cafe15c4b8cd0306c79d29c3020300891800067e01020202020605000501a401060002ff81a9aa08b5dabfcd0bd689d7eb07efc88dd70ab1a6e0b40fe7fff6d71388af8ef50fa1edc4e12dd49eab14b8a1aba817d8d0c3c6059e9b82d801a4e2f7b706dbbc8dda07dff9d5b503f9b88ba1049fa58dbb099d9ae0b709c387e2d1130191e011f166000a3201030202000887a3b7fd05d2a4f38d0683d2d29f03ced48daf16d3aafe870287c9dcf5060188e811d928000701910100010006018d0110e6a09aea15d583ceb170d3c9b005dfb6fcf71afcdaf88a14e4b0858116ffbaa88a0b878ea6d00da298c9d90904bbd925d0320006510109ddbaafdd1ac4dca4ed0ce4b4a2bf0303fcc324cb0202008911f593a9a21796ab97c56a9992f8068bb1819b1cfce9adbe16ac9284cd18de919fba0bf1ef97940ea3eeb2810903e58924a10202008903020202030255004d0101000100
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block62 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨107,2,true⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block61 (.nil))
      32 272 0x80e015f9238ba00820600093601090601080a010c160106019d0117b416d004000c160102010005160126a4168f008206000901e401820100077701000dfcfeb4930ffbbfdc96099ed5aeb203f1deefbd09a694c5d60ba4d5edd904c7ebbff50ff0a5f6f302f9fff1c90ea2baa8c707c5cffae309c491a2e610cdf1decf01f78290df0ef8c6f8ff09cbd0ba8a01b3d3bac107abb7e6f80fe8ebdda21302aab115b766000c6301060003020202060010d6c196dd10a58ee49b05b7c8bbcf058696898d0ca0e9b6bf02e2c7c5f70601f18d14bf2c00082b010ccea5d58307fb999dd11eeff48b0eeb8895a902ae89a1ef03dbaab68d0601e08e13f70202008903020200030203020230003c0101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block63 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨107,1,false⟩],109,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block62 (.nil))
      38 839 0x3ceebbf49bf7fb36a3f8cda099f238dfb488bf95bc3294f0e1c3b7b304028101aa019223000505c701b1cf88eac20101d3a00dd40b000501930105320106000bafdb8a07c4cdea02b2efb114c6f9e407d69ac003eb8da006b8afd214d8c6ba0801aef20d96280009039e010202cbdaf88b03eaf9ca9303f1a2f0dd0590c1c2e502eba9b8fd048ac88b850192cc84f40490f1b1cf087bbba901828730000502a401c989f6ab01bdf8b0ee02dabc91a50374ade47f13000502e90159ff9aae948d0162c20ada0b0008440106e3d7b895849002fa95ebeba3a70390b898de968106c98585afc69b30f4dfd8b0cf03e9c1cca9e0e9038c8892ebcae603ffe3f99cd3c30854cd09fe02020089400005029e01ada98bf8038aa8c3d201a0bf98ad01fdbed08703efe7edd904cce7a5b304b0d28ea402e2fdfa8e085dbbd379912d000501c301f7a098f15efeee8804b6dcfef0019ebbd4870186dbf8c50398a1aae90befede101c698dec40802abc413c3020200895686bfe8b713969dd4c216fb95d4d239a593a9d40456caf276e649000601dd0103b68afcd204a5aac09e0190bfb3ea01ffdef7b603cba7d5f504bac799c101ef8effa701a5dc8d8d0851b39f74cb2e000501f601bcb09af9f59108cabc878eaac203cf9fa597f2ea01cde39afef1d60482f894b282a80281bc8a99819407f4fdb9d3ee9c0695e79ed08081083ae408f40202008903020600029daccf8f04e7baedcc01afec9fa80347c6ed719659000501e2010202ef01f200820202060002edfca0f5d61bc3eee5ea01b2b2e8d4c402c4d6badcf70401dddd12980202008920da9db8a606c8c59eac30ff8de4de16edb5cae404408c866ed202020089000002a2cadee801f6f38acf02eadf98d3033c8dfa6bda0203008901f9f0c4fc02e9bfc8e1028aefecd302fabef0b803cac8d5c304ba97d9a802aceebc8103dbc7fd9a083aa3cf6b930202008901b6c190ea04ecd2f88204a1a0919902adcb9ba403e7a9ebea01f3d4f5f504ccf7b4ea01a8a28f8c0838c2da6a8702020089049ba4ffec02d797c5dc6286dd880334e2d769c201dd00051901a0f2828004e9dbb0f101b0bed78e032f8bdc66bc0203008902e3f2ca8103dab48b9104eec5fcc5032be2ed63d7020300893100450101050401030205000400
      (by decide) ⟨54, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightVal2Compactcomponent_25Block64 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨103,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 301 0x8f4b1a1c010849f83a04ed99bdf07dec6fdbf03ddbf9cd70aedacfeb70280c3f0b40db581f78d081ff28e4fd52d000c01ea0101d0c0bb88011dbcfa4eee0b000901ea010501cf01020202bbe6f0cb01018dbcbb01b1cf02030089001400053b010193e1e58b63ec89d10232e8fd6aba0f0006650101e7024e17060e2522062b18190a05021000062d012b2b792f5a121a1210010a00000002020800000001e502044a12172848060901010a0501e3020327000c7c010302030204b3e0e2e503e8c5a3cf020183c08c01ace3020200891a00065601019ec5dc9e09caa29dd8019ce59edd09c8c1e0970795f998e10fc1d5da9b0199a4a3db079498dba00814efd6459102020089030206000302060004e5e4bedf0114949244c402020089020206000202065000140101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block65 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨103,1,false⟩,⟨181,1,false⟩],183,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 264 0x71001e104010004000501b301030202000512018d040103000701c601e904010000020207001701fe01051a0103df02010400067101543714305b26473871490a0b00087c01b7230d024f0444333e1602010c000000121706077940403249060a1b00060101077f0106570103cd0200055701bd022a223d0c4f187123486e0a0503bb021801a001961a2e0d22018814010c010c050400000302070003020202070001aa1a141b2d3c10424a4d700f3c000626010302080001070600092601ff01000526011d035642363672374c3d0c0b020e0e00050c0108000106008100000000020202dd04010000039fb2b29302a3c68fe10204b0bd1fc302020089030228001b0101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block66 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨103,1,true⟩,⟨163,1,true⟩],195,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 107 0x175201f1020200052f01f004020000302f1b1006181f2009064e0a01020e00000001aa0f273578040c04082100080101063801d101000c3801061201050401132e0102020700020500052e01020202af0401000700190c0102020080030207000302070b002a0101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block67 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨103,1,true⟩,⟨163,2,false⟩],179,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      30 126 0x52e01051801048f020009180107320100010005280103bf040104000e3f01320c01a31c241001470a01ab120c06010e00000002020800000002f50201000002d502081301c711250707155d040a05020032000a0c010b1c01020100051c01000002b302010007000d060103020302070002020202070b00380101000100
      (by decide) ⟨89, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block68 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨103,1,false⟩,⟨163,1,false⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block66 (.cons rankEightVal2Compactcomponent_25Block67 (.nil)))
      20 171 0x302018ad7ccdb0192a6bc910257ec9c798f02020089000003021a0006180103020703000901010d58010c4c0105400102020700020207070005160103020800216f1d1010520132101e0b260c0000000015000b4801048504028705000548010282040300000202008003020700030207003f0b282f101c25420654060501010e00002300080c010504010202080300091901020203b70401df020100020201db04031000190101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block69 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨103,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block64 (.cons rankEightVal2Compactcomponent_25Block65 (.nil)))
      22 385 0x4ca93f6ab06f59996a807d3b29cf409feb7bcf108a19197a70acc96b7a46ed392e50baaafbdf0083386985dfc2d000c390108bc8990950cd5e18bcf7ca8d491059680cfcb05bcc5e39b09d69dded50ddcd390a70becdb81a6082dfcdb5adb02022f000a01a10104e5dee5d40bc5ccc6ae04f59180c50bd4fee19f01ad93f4d1088d81d5ab0593f5b6a701bcc68fc2082abc8a57d6020200890202060002370005630101b0ba8e8701b6fa879b024595d172f81000062a016a869adf53e9bcd50227aea056da020200897cbadbe68b56d488e1b10237d4b4a3098ec2020226000801a9010ce2bbe4da0cde958fd308bbf4a7880322fdce529502030089190006040106000302020202df020900050a01de040200051001020202c104010000020203020c000e0101061c0104cb9e80eb03e69ba9e10201af8a9701b9db0202140006390103027fbffeaf6eb7c5f7023ef2a16fa70202008900006187bead0121c8a051a80203008970d38891950132cdf8f008e9d5020300893500190101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block70 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨103,1,true⟩,⟨157,1,true⟩],201,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 105 0x202039304010000204729090f18092109200d1812070e1900090101053b01ed040103000b3b010a5d01133101020207000400053701c7010005080102c604020005001b0c010080030300050e010700020300090a0103020202070002020709002a0101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block71 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨103,2,false⟩,⟨157,1,true⟩],195,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 169 0xc44010f0f2a78183e0a2b12019c0a000d000616010202080300084c010203a30401000002020800000002fb0f00063e01fa04020004000a0c010638010944013d1648018a65072a25032024180605010110120007580102d1020000020202d00402000c000a0601050c0103020700020500050601030202020700029d020d2d4805063538141c5808010c05029b0227550d18050c0b18285010090c05029902052c00350101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightVal2Compactcomponent_25Block72 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨103,1,true⟩,⟨157,1,false⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block70 (.nil))
      19 192 0x599b80f5013da6d263fb0203008907b31000060f01b204020000000007930900056e010792046548181c1807041f292410010c050100020203c917000f63010c5701054b010b018401054d013d060196250b120a1a1201ab0e320c0f00050801020208030009640104cd0200052f0104cc0402b30500052f0102a602000d2f010535010302080003020800000003eb020000020203ea0401fb020100020201f50404000002020080250006040107000302020207000202070b00200101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block73 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨103,1,true⟩,⟨157,1,true⟩],173,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 247 0x2020b8f06000801960108db0200061301da0402000002060005310108870203000501b101860402000701d90107f30200050d0107f20402000006a108000501a40106a0040204000854011d177a13045008191710403c02030e0f000518010000407a5319081c36390106012f10010e001200056701020802000b0101070a01ef0401030006370105c5040100000302070003020202070f00062d01981301b80d01902a120d0800000001070081001300051801083e01020204b50401000002020800010600810000000003ef020000020203ee0402000003a5cd98ab7eba9ef10205869421ed02020089030236001f0101000100
      (by decide) ⟨86, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block74 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨103,1,false⟩,⟨157,1,false⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block73 (.nil))
      24 178 0x3021af90400052d011af80402000500060601051601070100052101070100056d0108db0200066d01030206a9040005130106a804020400066201030204d50400060f01d4040200000302048709000508010486040300054d01030202002a010106400116e302000540010508010302020300050f0115bb020005110115ba04020400062a0114b1020000020214b0040a9b02010002020a9804040000000002020fe90401000003020724000e0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block75 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨103,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block69 (.cons rankEightVal2Compactcomponent_25Block68 (.nil)))
      25 118 0x30202000506010518010701000523010700020006210106f502000721010205a9030005100105a80402000003020202030b00050f01048b04010400053b01cf0100060801ce040200000202030209001e01010a2201030203eff2aae903f6b9e6bb0201f4c5bd01ca8a020200891800090101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block76 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨103,1,true⟩,⟨151,1,true⟩],213,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 85 0x3930200050801039202000d7d010a5a01132e01083801054501e30401000400180c010d2d01020100060a01051f0105040102070002ab050005080102aa04020000020200800302070003020711002e0101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block77 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨103,1,true⟩,⟨151,1,true⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block76 (.nil))
      21 164 0xb0c010c5301054701080180012c082112072e371a100c0c3054060403100000000015000831010701860105b30200052f0105b20402db0500062f01d901000d2f01073901030208030005310104af0200053b0104ae0402990500053b01029704040000020200800a000604010700030202020700020207000000000f0005040102020800000003c1020000020203c00401e3020100020201e004041b001f0101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block78 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨103,1,true⟩,⟨151,2,false⟩],199,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      29 152 0x652014301b236161935070e3a4823260c00000001db4009205b2201b4010a090a1e00070a010302080300070101050d01c904010000039b0200000202039a04020011000a0c010627010a3301e902111d1c212328680c0c190a0502e702030013000c060108180105060103020202070002af0201000003020302070002a702057417255001250d0c0d0a0502a502032500370101000100
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block79 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨103,1,true⟩,⟨151,1,true⟩],175,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 228 0xc8d02000508010c8c02000501bd01052e010aef0200061101ee0402000701d9010acb02000546010aca040200000600053c01e901000c46010800305304018c1f2e0a084040172a0f00065b0103020803000f019c01079f0200055301079e04030005018201020206df040100000302070003020202071100063f01a33302520e0614615e5f180b0005110154282901913a0c033d780602010c0e000601010919010593020005080105920403000511010800010600810000000004b5020000020204b4040200004cc8c5b95bdef48b02059feb22c20202008903022b001d0101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightVal2Compactcomponent_25Block80 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨103,1,false⟩,⟨151,1,false⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block77 (.cons rankEightVal2Compactcomponent_25Block78 (.nil)))
      21 201 0x30201a2e5fcf50164eef47deb0203008911000611010de7020006018401e6010006510107019901e301000928010722010302020300071c01010700810000060006710105c704010400081b01020208030005170104bd020005330104bc0402000003020302070b001301010e60010ddd0200050f010ddc0402000000000ce90a000523010ce80406b5020100020206b4040400001000050f01d904010000000009a3020000020209a2040f131b04200f31041b10060b0c050100020204d1040427000d0101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block81 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨103,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block75 (.cons rankEightVal2Compactcomponent_25Block74 (.cons rankEightVal2Compactcomponent_25Block72 (.cons rankEightVal2Compactcomponent_25Block71 (.nil)))))
      19 84 0x302030200050005480107e704010400073801073201030202020700082f230f0d0c4001953c53016c1e070e160009240104ef020300051001ee0402000003020302070000000202048104011300230101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block82 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨103,1,true⟩,⟨127,1,true⟩],271,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 154 0x302020300055901070100063f01d90100103f010d0c1b1232013003240207253b0d00054f012d01a818240c0d0936110201010c0e00090101054101c9040103000f41010201000c330147162421040f1401c7390194190201010e1100094401038d0200050801038c040204000e230102f3020300050a01f2040200000000020202eb0401000002020080030207000302071a002a0101000100
      (by decide) ⟨135, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block83 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨103,1,true⟩,⟨127,1,true⟩],213,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block82 (.nil))
      21 122 0x202080002036c1b12123c246d2906010c1100060101094e0106a5040399020100020203920c000c5901051201067101134f010c59010302080300075101020204fb04040823055b201109060e31020c050100020202bd0403001c001b0c01008003020700030700050601020207000202070700240101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block84 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨103,1,true⟩,⟨127,2,false⟩],253,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      30 174 0x50601096a010201000901b40123024f14354d55017001ae020c0005790173430191616e020d1921250a0000002b4001806a392c012c04010a1b00070101086501051301e701000b6301d70100061b01d601000a1b0102020200074801970200000202039604020a0008350126334107130502dd1d420303010c0e00050801080000000400050e01fb04010000010700810000020202f30401000003020302070003020202071e00380101000100
      (by decide) ⟨126, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block85 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨103,1,true⟩,⟨127,2,false⟩],183,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block84 (.nil))
      22 149 0x827017d330a4001c623011149430a0c000d4a0110850200104a010202020006300108b7040100001a0901b101380f04018d0d1d0c130c1500050c010302080002020807000d5d01020206cf04010007000c0c01073701030202020700242245220d0e3a018501b41e0220020402011000000001070081000000000595020000020205940402000003020302073600280101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block86 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨103,2,false⟩,⟨127,1,true⟩],243,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 104 0xb06010920010201000d6a01051801ef01000c180108000000000500061801dd01000a1801020202000610010513019b04010300092001810100050d0103800402000002f9020000020202f8040200000302030207000302020207000107008123003b0101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block87 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨103,2,false⟩,⟨127,1,true⟩],181,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block86 (.nil))
      24 153 0x3020202040008470144e104010400071701052f01119502000562011194020010620102022004401341056740033d31100c0f000525010000020008600108dd0401000004114a266754422301030d01c90c00000000180005370102020803000b440106e7020000020206e60402000c000f0c010301000506010202070003020800010700810c00060c01020205a304010600270101000100
      (by decide) ⟨90, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightVal2Compactcomponent_25Block88 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨103,1,false⟩,⟨127,1,false⟩],175,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block83 (.cons rankEightVal2Compactcomponent_25Block85 (.cons rankEightVal2Compactcomponent_25Block87 (.nil))))
      17 189 0x3020200050c01071d0103020203000701960108100135db04010400080101063201087a012c9f0200050f012c9e04020000000025e10a0005230125e00412f1050005770112f0040404000e3e010efd020300051001fc040203000625010001000535010e9f040a4b340b45070d02180806030c0501000202078f04030000020200801f0006040107000302020207000202070000000202088b04010000000007f5020000020207f40403fd020100020203fa04042d001b0101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block89 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨103,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block81 (.cons rankEightVal2Compactcomponent_25Block80 (.cons rankEightVal2Compactcomponent_25Block79 (.nil))))
      21 209 0x295939ee505a19cf0f301ffa9dfb5058bb3b1c301e485f09904f08fc2a701d3d6e0d501ce9cb0e90868e1ac77e6020200893200050a01051d01030100052501060002b785d7860155c78370f3020200890202060015000606010202060002020600030203c8888304b398910202d08c14d8020200890000000058b9220005490158b802000649010302030204000c460103020202000006000614013b9d041dd102010002021dce0403000000000202209f0401180006110111a9020000020211a8040200000302071000240101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block90 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨103,1,false⟩],525,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 84 0x2d8fa7b10101aaba1afe0a00101a010adea3f70101a5c71aeb0203008903020011000a3801061c010b1001000100081c01061001090c01060002020605000d0401080801030202000103008108002f0101000100
      (by decide) ⟨262, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block91 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨103,1,false⟩],451,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block90 (.nil))
      26 422 0x1fad9fe50101efb61dae0203008976bced98b701a9c9ae8df501b2d7e0bc9701e5e4a1b1d512e2b6829b01fd8df0cb810601a1e318913600067e0104e6c8bcc310b0a9fcd909afa98fab14f98acfc104f3f4dcbf0af08585b5062ee1d70192e92500120283010591049f008206000801fd011394d5ab0101e9a41d960203008911a69381c950bee2ec931480f08ed15399bff99b01cff3d7b8dd78e3d4ceb706019dd017fd330006520102b4bcab8d12a5f5d9d70683bca3b515f4f5d1ff14c09d94f901eec8bc8b062dc89a0191ef25001001850109e6d5dff9b52dad84ccd2fb16aecbc8eeb1033cad0f8317000801950132caaab4f1cd34b094aee7cb34de8ffab2b10338b60ed302020089020206000fb7e3930101d2f91c2800077e01030203e69fed8514d8d388cf09c5f791c503bfb6cda71086d5c5f90dfcde97db062999e1018e9d0202008900002d00055101070a010302060300074301052301ccd2d9cea503c1ad9ed39b1ae29cb3b0e90330fa0dfa0202008903020600020206000302060021b4abff0101b2a31bb902030089030200370005040103020203002c0101000100
      (by decide) ⟨225, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block92 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨103,1,false⟩],375,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block91 (.nil))
      26 561 0x601e6011286d0a9b9c30eff94a8c5810ffabbdbaeab0cf2ffdab9e90ca4da8dbc8f19d5adc1aacd06168c089829000d01ab01f3a6afd2dd0490b7ccd1fb2083f1d19de10368fa128516000801b1011cd1eda90102bcec1fc00203008901cacbbc93bb2fbd9196b10199c68fa6fb01eedffefab90fbcfad49742f99e86ad0601d68b19f23500074b01a3bbe0f1013df1a4019dc302030d000e01c9011bc8ebf2e79b1ae8d0e096d90ab489e5bca309d3eed2ebe110f3e6bea4bf12adb1d3e38506139607e929000701b7010b02b10114b5e0a4e3d518efbec6b2b309cdb5acbfe90355a710e017000802b10125f59591010295fe1ecc020300895082a784bb27fbaafed901a887ada1e3018080b19c814583fcb0bf06a3a2ca9d0601bbea1993340006520105d2f6c8ff02fa8dfa8d0ed1f4b7d70bf98be8e514caf1ffab03fac3b7990636a5e40198fc250010019d0106a0b8a98eb514df989ae8b328de94f280e9034eb110a41700064b010600030208a004ec00820588a2a8f1a5010289ae1e9502030089030202002994b3c5c701ddecd8f9fd4d8db4a7ef0281e5d9dca50188d9eb86db3c89adc4c10601b3a618e60202008903020db1c1c5d30ee5de8e990bafdb8b930ce3f7d3d9169edeeef70aaee1a1a50633ea8501966f00052d010000000300080401000302020206002bce9be4e6dd29f49b9a99db20c4f3e7e1b90347c70feb1e00081f0102bfc98fa2f516bfd18fbaab23e2eaf1c3a10344b70fd0020200890202061e00300101000100
      (by decide) ⟨187, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block93 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨103,1,false⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block92 (.nil))
      20 567 0xfabc7f9f4f30ea1c9e2dfa915e5d5b089cb14dbd798f4810fefe380ede705d395eee8e50625f409f329000702e301087c0199069b008204f6e6e1f70103c49922c01000087c0101c9ce92cd01bae2bbfb01d1f5e38501c38a8cb301f1baa58301c9b1b3990602a3d81cae24000601b20114a4baad8903fbc4d7ab16e3e6c7f906baf0f29b10fb9ee7ad09f1acf2870654a8d201acc225000601b2010e03a3010f8a068b008221c68aa5a10103afac229911000802a7014dcbd9ab6de2e48713bee9f043e1b9fa01a9a19f8301c9b8a9df6f94afc8019fb6ffd218cf83d748f1d3e101e9e589ad0ee4e4a665b4fad00185cc85ac74a4c9af01a4c799b957ec8cf901eb8beab5019eb0ddf51302a3ba1c8d5a0006660104f8fb85d30dd0dcd2e114b39490bb069281fde107f0af8d9711b3cce9e506549fe401aafd25000601f3010c01f1010d92aaedc7eb11bfd9e5a6a1089c8aaf92bb0cc9b9a6f0f118c3fddb91bf04dffbe09695061e8109852900073a010b01bc0115f7afd9d6e306b0e682a6e10ff3ddb6b5bb2d93df85b919f6a0fcc5b702add4b9ef85061c9808f22800065301060100057e010201000501820103020ede05c700823488fde2d30102f0bd20e2020300890302020033fedcf3e91bbfbec3b301a18ff2d2f10188d0d4a2bb2aecfca6fd188c9df4d70601f8fc1af7020200890302139de6acf50dea93ecd709a5abb3dd03f1d8f3bf0bfe90a6c90dcdb4fdcb0647fc8501a3eb0202008900000073000804010003020202060600220101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block94 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨103,1,false⟩],257,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block93 (.nil))
      24 547 0xf9bc6a992ab0ece8fbf8fd90ade9ab89aab0a90e3ce97d90d86f293ede70dd1dbbbb29d0648cc0c9b29000735010601a001ddadfdafeb07dbe89cebf90ab7ccc6e4c30db686e6a0d107d2ce9690b706bedcb9a6e50643e30bf728000701a0010867010206000890caf90ba9d4c72aacc8c316caafd30402b5f819f302020089021e000578010dfd07c400820881acebe0b10102ddc225db02030089160008250101bcb60a980082030211ee81b7a1014f9b9c01bccb1500120382010498cfd28c9b03b9e9cb89811192c4cdd1cb10b3dec6ceb105abfac9aff70ab48282f0f50638b70b9529000f01e8019607ba00820e9ab8c7e30104e0a925a810000801e80171dda8baa50190fff4a6e70197e4cec3cd0bc9dafeff56b683c1f965b28bcfab060297b61ed6260006650112e3e6c6c110bce2f1cb0ce3e187a10abcddb2ab1398be94bd10aca0e1df0650e2dc01baca020227001001cf0108cdcac8bf8b4586dbb6b91386bebee0d30afdfad1d8810da9ccffe8ef0de5c3efb985062fec0adb28000c3601020206e7de8482d30bd6b1918ab1118e90d2d7c315fce3dfdfa156d0dbad9f0e9df8e599a50629d30a8b2a00064d010601000761010efa06d6008218a383a9f40103fcb023bd02030089030202000dc18195d70186d3abe88516fbda99a701908e84ebd510d4e991cb68f78595f106029fa71d9502020089030208b3b29a95015386ab01b1b50203008955000501010504010302020300240101000100
      (by decide) ⟨128, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block95 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨103,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block94 (.nil))
      21 462 0x30218d10ff6008208000701f7010801be010703e001055001c299139d04000b5001ae94e1a90ddccbeabb1684a4c8d10db2dbd1e314ecaec6dd03fdc8f7ef0633bda901d88a020226000b370107330109bf08b30082030201f0b00ed300820f0008510116b1f5859b013ca2e001d2980c00120285010488d4b38b1191acae850dada9b3cf1ab681aec91d84c693fb0dc6dd94ed066aee0de923000702b0010701ad01030202000202060004f3f4f6ff07b5c5b389239385d39f25d4d68fa915a6e4968309ccf2e1c10661980dbc020200892f0006780106003ac793d33384dff614fb91820db8dda513fcdfb60cbaabd95bc5aeec5482fb8f35cf9bd72e8ce7fa1083998608c0e5a933fcc9832cba95a60f84e7ba07c2b3dd0edad6f632fe97b71203ca831dae020200890202060003020bc2088a008203f58bfedde50102a38d28b7020300897000082501018c940fd7008203020eabb0c09d0145d28701ca97020300891900050101050401030202002ac3c9da47ae8adf42a89e905f92df9555e3a98272cdea876dc7fdb81282cdda13bb8fb130a5d0b62b9fe3e7488aa4ec33f2f6ef50ddb7f43edaeed95bc5afde45999cff47ae81e1120385b51bfb020200890302065900240101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightVal2Compactcomponent_25Block96 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨103,1,false⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block89 (.cons rankEightVal2Compactcomponent_25Block88 (.nil)))
      15 177 0x3022ab70400052b012ab60402040006480111eb04010000020208001201a70124970200050d0124960402000010d1080005080110d0040300051f0110790102020203000567011c9502000516011c94040e9302010002020e8a040400000311000511010fa1040104000642010edb02000002020eda040834160c200507246d3024030920100110050100020207ad0404000001f6b3cde102d7d6b4c302069ee625d10202008903023c00170101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block97 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨103,1,false⟩],109,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block96 (.cons rankEightVal2Compactcomponent_25Block95 (.nil)))
      29 223 0x61c010001b7ba9d018ffd020300890202060f00063901074f0102ccffb7e602de8bfbe005efbdc3ae030197f0cf018af1020300891b0009018b01050a01073401140601090e01095701070e01030202000202060700067f018259cad0c0ff52dea68885539f98a9df4cb2edf0e54b83cbe5b360dde4adb10612afaf01e9a6020200892a0005530107100114b510b600820302060900073f0161a229f90082000003020c99de9db312f6caebc909acb2c0a310899f8eb903d3a2caff0ef7b5c3e50622d9e801e1f702020089330005010105040103020203002e0101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block98 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨101,2,true⟩],391,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 410 0x1c3e9c8f01eae9b8dc813f8fbaaeb12a5c2abe41c91aac3970ab59fe2dd1aa5b4ab821088d1e1b301bafbe5f909038ff423b23300053d01057501209a9bc39a0aa4eb84ac1abbf0c8ef04c6c08a8110d98399e2109289d3880eff9ad4990afad89fb709e7e9a0c80902deee22af330006750117c2bfceb61d92cde3830388aceaa408d8bafef10182daf98b1a8aa0f8df1cd1caa5820de7a9d6ba10aed382dd0902cef521f20202008937000501010203cbdbefce1d81cce38510dca689a9078890e7b31ae3c6cccd0ca5a6d9dc07f3b4a7b204ea8ad0fb38989ed10902ae9820fe3300061b011fa587c88d15fa9db19b22a6e7f0e10302a6b820e31500081d010cddf0989122e2d1d4cb10e0a5fbb103028a9f1ffa020200891900060401020203021ef2b9efa727e4a0b08919c0fda5870301e1801eeb02020089239eb9f5fb2881d68ad61b9cabad9b1fffc7c1f61ab1a3dbe60ce5aaddbb0b988e9bdb12af95938610e1f8d1a60901d7911ea9020200890aa1dec6d502c4fcecbd22c98fb3ed0301d0fa1e930202008903020103008173005b0101000100
      (by decide) ⟨195, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block99 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨101,2,true⟩],253,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block98 (.nil))
      43 362 0x30202000a7f01020202020605000501a501060014d8b5b9e201b6b7f8ca0bc7c4d5a103f9fbd48012c7b8daaa14caeeb9d509b6c7f5e901e8fef4c814dadc93aa0d8d93928901f8ecce9d03fca2adc80ea5bf9bba10a8f4fae512c9dfb3f20afc96b2d111d9b195b109d0fee0cc10ae99c3ac1301a3ca12f967000a320103020200088bca9e9d0f9ec0e0f7038edcc0a70aa1d3838114b2a9a5df0ddbfbfdd9060199c712df28000701930100010006018f010e829bbfc517acbde5a408fea48bc612a8c6b1a50cb1fbb0a20eae99d9de16fcdfc1ed07ae83fca30ffcc9e4b2090581d127ee33000652010eb496d28309a2a2fb950393ddf0e10304bade26e1020200890aa8cdc0d50b8fe6f0f9058bb7bde805f2d0ee8c04e9c9aadb0684afb39114c2daaa9f19be8299ff0e8ade9efc0904a0b626b502020089035100072101118cd580d517b4fc95d30290b9ead90303d18924e80202008902020202030202022100530101000100
      (by decide) ⟨126, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block100 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨101,2,true⟩],147,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block99 (.nil))
      36 277 0x202418d39e20082020265c239b1008210001406010a1401020100070292010c160106740119f016d8008203020209000601f2018201000a70010f86cf8bc30ecf98e6af0ca5d7ac930beea186ff08c3c08dc90b8de99abd06028ecd15db2400082c0104b49bb3b3098890bdf106f3dd80fb0bc7d28bb90cbee9c0df05e8a189ed0601fbc4158f24000c018401020100060c0107780103020202060006efd6a0d70bce83ccba10e1aa84c80ecccff4ec10f2b3e2ee038ca4ebf0089fcba3fe068af194a209d9e187f107c586f8950cd8adb0a311b6dadc8612b3b2c4bb04cda3cdbd019882a7a711c7e4baac0ba580ca8a06f387bbbf50a3cb9d1301d2be14a8020200890302020003020302067700440101000100
      (by decide) ⟨73, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block101 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨101,2,true⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block100 (.nil))
      37 803 0x2a6b29ac101f2ccb7fa02c9e7c89f030195bda8018bf70203008903febe9cd40485b2c582039cc4af9203a3b8d7c004d280dd9b04d8f585c901d8d0d48e03f086efd908018ac8dc0189e44d000534018aa5eece03eede8dd602de8ceb9004c2c58a980196f8efe702fbb18eef0485dae49401eadfeca9080182cbf30186dd2f00053301eb8583ad03b7c1ffdb02d0a8cda6039ce5c9d403c6efb59b0493acb1c9029aefe19803ac92ff94087889d30185e12e00054101a998bec6b28503b284f496b2e502bfee9f81f5a403c8dad4d1f68404abbfc39b8cf905b4abf8eb8dd902ed99dff8fbe204c295a3d6d098085efa0aca02020089400005039801da9d9e9904caf0eea904b8c584cf49afa6e802fec28dd703ef95dde70195aba3c403dce9f48d0802eaf3158c020200891ff7e0bdf23b99a18bc0068d8087d921aec0d5a70468f3a60180aa4b000602b40103e5f4fecb03dafeba9602b5aff996036196e47ded15000501ce0181b0d1af03b9f6968d02bcd0d0de03f59695bc01eedea4bb03a7a3e99903b390cfbc02a9fea3ea085badf97bc20202008905f8a3e78fdad007ffec8189abed05feaeaeef92eb0885f6c8e8e4880481dfc9a1a6e50689a7e39af882068ac3beae83a10487ea9180df800841fc09b8020200897200056301afdfd4f803f4d9da8b01d680d7ba049afadccd04b5ded1c8029aefa8e402a2c2dcbe04dbffd48a0850a7ae77f202020089020203ce028400820202060001ece4c9f602f3dad782049caea7b10347f7df759b02030089020202dd01f85c00064d0101eea1cca49d03c1a3daf5860292c7ccf29918faefdbeb0401e2a312d40202008931e1ca8a970cd482d4d843f18dc0d21ee3c68b930441b49e71c1020200890000020202ba01f300820302060003020202060003c4aa8ab70197a288e301b59cede003e7fe9a8304da9083a802ad8881d401f6ebe2a902cb82e6d10834ed946cc80202008903ccc481f3cb03acd4eeedc10201a9fa11ae020200890107008100000302060002e7d785c1038ad49084029eb691da032ecdef689a0203008904afcbd6ae039bae8ccb02fa83bbed032cd4a067a70203008901d700470101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block102 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,2,true⟩,⟨37,1,false⟩],103,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block63 (.cons rankEightVal2Compactcomponent_25Block59 (.cons rankEightVal2Compactcomponent_25Block54 (.cons rankEightVal2Compactcomponent_25Block58 (.cons rankEightVal2Compactcomponent_25Block97 (.nil))))))
      20 386 0x601cf01000001d387c68f01edbbb9b202c186c38a02dbbab6ad04f4fef6c7058fb2e9ea049d84bd80399796b50802b4e7188e020200891a83e1e2d21f98baa0d84ba4d1dcbf50b9aa9ac50459a1e40192d54e00053b01074f010502ad0107670104ed8bc6d1a4fe18f0849af585a33dde8bd8f28bd305ceafcdf38cd90401cd01a1018f23000501af010194e4d20189bb19c602030089020e000501f0010501001206010c0a0105120102020603000722010671010201001a01da018201d899c8ce7bfe94d375d0e7db19b5b3e001b8b6e7f65c9bb3fb05a8c38ba055ee87830802d8da14c7020200895f9be1f1ad2584caf5b729b7e4bab8608995c3f30463d2847d8902020089000000000302055300054701309bd7a58988058af6ddab9c9f04b0d1e7f4f08402e993d5d9b0ec038efca4b6feb001c7be929bbf98068fa4f0f2ebcd6d999ce592fd086c950ae13b0006220106000200061e010302060003020500018d81d2f2dfe50158aa0a9102020089030205000202061f001c0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block103 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨97,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 389 0x2ee99b30101c69d12ca02030089020203e2b8b9f303b1eca2fd0201969cc901b7832200084101020201dc9094df0195d0b6f50239a6ce7185120006270146cff8e1011aabeb4cd20a00057d0199e8eab3bb60d7a2e3d9022bb6a1b108d9a912000a7e0105af99d306bfaaf90201b8a112890e000616010292fd9ea704e5d4a6950203e3871da2100006018701081b0103020200050c01057d010700030203020707000d01ee0146e893e5011795c248c20203008901b7f7b9e3af01ae80c0c6ad0228aebece08bafa0202008926000601bb0114a096ec8303859ff2a70ad2d4f9a911a5909ba20ac8bbd7e3119af6f9dc0fa583afca7af9e589081694f7479f2d0009430105060108730117cbf2f2b913dc8bfca810c6b7e1bd0cd6d0ebac07dfcdeca203efe6f69102bbc1bfc55a92dba60814948545b402020089030206000302060007d1c0a7e10fed9986b005e09bf5b80dfbf4d4870a80ceb2bb129ca7918a01fdd390e6088faa80920812ffe343d502020089020206000202067200160101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightVal2Compactcomponent_25Block104 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨97,1,true⟩,⟨181,1,true⟩],199,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      22 123 0x301000965011b031f0e02211801807d190a000000193107261a39400184080301010c1d000e1f01ef040100000352019b24161b161a30010a1100090101053b01cf04010300103b01050401133101020100051d01070002af040005080102ae0402000500190c0102020080030207000302070b00260101000100
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block105 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨97,2,false⟩,⟨181,1,false⟩],183,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      29 95 0x3020200070c010c3d01073101080100050101051301fd0401000002020800000002dd0d00062901dc04020004000a35010a23010529010107008102b9020000020202b804020010000d060103020302070002020202070b00360101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block106 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨97,1,false⟩,⟨181,1,false⟩],183,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block105 (.cons rankEightVal2Compactcomponent_25Block104 (.nil)))
      18 170 0x3fce59c01028de7148802030089030f00051701059d040104000c170104dd020005230104dc04020005000a018301051901010600810400051501f10100061501f0040200050d0108010005270103b9020000020203b80402000002f6e4aedb22898ff10204d39320be02020089030222000b010111440168d795df45b7c1c90229e5f359ac020200891200081601061201060401070002020080030207000302070d00100101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block107 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨97,1,true⟩,⟨163,1,true⟩],225,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 80 0x135001132e01053801085b01f10401000400180c010d2d01020100060a01051f0105040102070002b5020600051601b4040200000202008003020700030207000000020202ad040119002d0101000100
      (by decide) ⟨112, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block108 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨97,1,true⟩,⟨163,1,true⟩],167,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block107 (.nil))
      21 189 0x90c010c018901077d01087101072b0435313c0c0c300d23032d010e0f0005120116410c1906453830101b4d0b000b019a010302080000000007000d018a0105eb042822040702213f092027070702010e050100020202f50403001c001316010612010080020006040107000302020207000202070003d9020f00053a01d80401ef020100020201ec040400003434112b04284808240b011a00051001512a1f1b67030133510309010c0d000b1101020203a504010600210101000100
      (by decide) ⟨83, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block109 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨97,2,false⟩,⟨163,1,true⟩],199,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 130 0x53f0109150103f10200063701f004020000020600077801052501b904010004000a31010a1f01062501810100052b01038004020005000c0601071f0102010005060103020202070002bf020900052601be04020000030203020700400803330f0a513824387c010c0000000302081e00050b01020202b704010600370101000100
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block110 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨97,1,true⟩,⟨163,1,false⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 268 0x301000511013b8d020008570116f5020005110116f4040204000646010ecb02000508010eca040200000207000535010ceb020300050e01ea040203000a01be010cb704069d0201000202069b0403000f00063901e501000d140105250107b90401000003020700030202020700020230019f131d57302b4f2e39030d0c2000050e01080001070081060008630105c50401000008102a0c020184521101af1206130005110101823e510906114f303a46100c000517010653014e02090630474960018a0402010c000000344501f8083e02400514140b090c1f00070b01010600810400082501020204d904010000258597d702dc93dec5020594ef229e0202008903021d00270101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block111 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨97,1,false⟩,⟨163,1,false⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block110 (.nil))
      22 79 0x3020200050601071601030202020700000002020ef704010000030203020715000524010202030205ff0600060f01fe04020000030205830900050801058204020000020203020a00290101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightVal2Compactcomponent_25Block112 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨97,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block106 (.cons rankEightVal2Compactcomponent_25Block103 (.nil)))
      16 259 0x8cc9ac1890c8198ebfb08f6ade7b20cabac92a4068d9f81bd09c29dacaf09cad4b48406b7b2a7e608369aae60eb2e000c01cb01079084f18903a2f8b49008eec18bc40330e8db5dbd15000c5a0101a1e4fcaf04cd959b8805fe8480dc09a9b49fb508968ef8d30bc1bf97ac49d2d3b10cf2adfd80082d8caa5aac2d000c38010598fb9cc606b0c390f410a7ddfef2032592ca54d5020317000a500104a0d9d7880123d28053e50b000c50010786c1f0b50adcc9db9253c8a6d904a9d091b60ad18b8add0ea792f5ba05eaeff3b8049e91c1810821eece528b020200893100050401020600039f86fbc0011fa6ab51a2020200890202060002020619001a0101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block113 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨97,1,true⟩,⟨157,1,true⟩],229,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 85 0x75301133101093b0195010005080103940402000500180c010e2d01060a01051f0105040102070002cd0500061901cc010010190102c5020005080102c404020000020200800302070003020711002c0101000100
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block114 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨97,1,true⟩,⟨157,2,false⟩],213,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 122 0x20208030005750103dd020000020203dc0402000c000a3d010a2b010631019b023130102d2f0c180815291a1816030e05039902030017000c0601083301050601030202020700401225171001a12e062427216c120c04010101121a00071e0102d102000a0c0102c90201000003020302070b00340101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block115 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨97,1,true⟩,⟨157,1,true⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block113 (.nil))
      24 191 0x20210f304010009000701b6010fd10407f10500054b0107e802000d01c3010c55010749010b3d01000100050f01a10401000000000789090005430107880403c9050005430103c40404000500161601096201065e01020207000202070004930200000202049204028d020100020202890404000001642b6e234c09121e010a0000000302083000052f01020203d304080f20055b2011061812021b01020e050100020201e90403000002020080030207000302072a002a0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block116 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨97,2,false⟩,⟨157,1,true⟩],199,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 134 0x54d0106250107230104b104010000019a320946394d0c484725130110010e0000000302080000001f00052501eb04010004000a31010a1f01062501a70100052b0103a604020005000c0601071f0102010005060103020202070002d9020900051401d804020300081401010700810000020202cf04010000030203020713003a0101000100
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block117 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨97,1,true⟩,⟨157,1,false⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block115 (.cons rankEightVal2Compactcomponent_25Block114 (.nil)))
      24 121 0x3020200060184011181040104000723010f1d01000007ab020000020207aa0402000e000a0c010506010302070003020202070031416177241235250e7b05150005270168132e220a50282e2701484824250e0f000715011126018b0e035e6e0c7e3622030c0e000d13010202049d04010600250101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block118 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨97,1,true⟩,⟨157,1,true⟩],169,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 187 0x20248a50600054401074a0119e504010000020700073601060e0114e3040104000a018b0113e10409fd020100020209f004030e000677010bf502000d140105630109c9040100000302070003020202070002020d16296945080701522e1c2004010e000000002500050801020208000302080700114d0106d3020000020206d204020000030203020800010700811700082501020205bb040100007cc1fec30284b9bee50205ae9022f10202008903021d00210101000100
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block119 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨97,1,false⟩,⟨157,1,false⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block118 (.nil))
      21 83 0x30202000c19011af70200051c011af6040200000302030900070601070003020202030700050f0107a504010000030205f30a0005080105f204020000020203020a001e010106080103020200050101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightVal2Compactcomponent_25Block120 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨97,1,false⟩,⟨157,1,false⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block119 (.cons rankEightVal2Compactcomponent_25Block117 (.cons rankEightVal2Compactcomponent_25Block116 (.nil))))
      19 67 0x30203020202060006440113e7020000020213e604020b000720010f1a0100000000020207e7040100000302030f000506010202070003020302070900220101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block121 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨97,1,true⟩,⟨151,1,true⟩],241,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 99 0x3c3020005080103c20402000500180c010e5401060a01051f01020100054401070002eb0400062701ea0402000005000f350105040103020800000002e1080005080102e00402000006000c0e01020202020080030207000302070d002a0101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block122 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨97,1,true⟩,⟨151,1,true⟩],181,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block121 (.nil))
      21 152 0x50f01bd0401000000000993020000020209920404cb130005680104c904040005000e1601117c010562010966012f270615022e6f0c0e6a0e0b0c0d000718010302080003020202080900090101071401e30402b30400061401b10403000000000202049104028d0201000202028804030018000f1601050401070c01030207000305000508010080020207000202070900240101000100
      (by decide) ⟨90, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block123 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨97,1,true⟩,⟨151,2,false⟩],225,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 129 0x936010a2401072a0108010007018701020203cb04010007000c060108290105060103020202070002f10236353a161d0f22172c0301010c0502ef19000c21010800000002e702200330371e2312434f050a0502e10203000019000708010203020302070002bf0201ab15112f0917514b1c090a0502bd02031b003b0101000100
      (by decide) ⟨112, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block124 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨97,1,true⟩,⟨151,2,false⟩],157,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block123 (.nil))
      23 112 0x3020203000701800126950200055e012694040204000720010e1a01055901020209d104010007000a0c010506010302070003020202070026025b103801a224150a3b355506010e1a0009250104f50200061101f40402000001060081049f0200000202049e04021400290101000100
      (by decide) ⟨78, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block125 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨97,1,false⟩,⟨151,1,false⟩],157,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 104 0x6350101c9f10464fb020100020264f804030000030203140005060102020700030203020700020b00050c0109c30401000003020000020207a304011000062201180101061f01020203020000000003a0a9e5d1010285c1e101d8ad020300891900050101000100
      (by decide) ⟨78, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block126 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨97,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block120 (.cons rankEightVal2Compactcomponent_25Block112 (.cons rankEightVal2Compactcomponent_25Block111 (.cons rankEightVal2Compactcomponent_25Block108 (.cons rankEightVal2Compactcomponent_25Block109 (.nil))))))
      21 76 0x30202000506010f210101070081000006ab020000020206aa04020000030203160005060102020700030203020709000b0101101e016782e0a5013af8df639b020300890e000f0101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block127 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨97,1,true⟩,⟨127,1,true⟩],313,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 118 0x48702000508010486040204000b4301086301db040100005e4f0f061b112d2d10270a000000231a411f531101871003040a1f00080101063601cf04010004000a1601193401020100061401052a01020203a10401000700080a01051201060401070002020080030207000302070d002c0101000100
      (by decide) ⟨156, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightVal2Compactcomponent_25Block128 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨97,1,true⟩,⟨127,1,true⟩],243,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block127 (.nil))
      23 148 0x170c010e019e01060a01054e0102010005018e01070057592f11230d0f40340e0a0d00051c010800061010615b08190e6a0c1e070e000e360105930402cb020600054201c901001042010933301b020d661b151c44010c0d000b4201020204f304021e240b131c060301800403020c050100020202b9040300001e000c0e01020202020080030207000302070d00280101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block129 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨97,1,true⟩,⟨127,2,false⟩],279,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 114 0x8530108000000058d0200000202058c04020010000946010302030300074401049702000a220101060200070e01e904010000010700810900052201dd01000622010301000f2201020100072201020203ab040100000302020b00060c010506010302070003020202070900420101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block130 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨97,1,true⟩,⟨127,2,false⟩],195,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block129 (.nil))
      30 123 0x302020300052b01030200000400083b0117c10200063b0100000dab0400056e010daa04020005000a36010a2401082a01075001020208bf04010007000a0601050c01030207000205000506010302020207005515127b5f102405018b12181804030e160009140105af020000020205ae04020b00330101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block131 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨97,2,false⟩,⟨127,1,true⟩],295,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      30 185 0x2020200064d01152f130f23077b018758143c0c01480e0000000601af0301d82c491f200b1a0a000000196b3c0f3b1b321d0c18200602010e000034000d450104a302000b4501f50100065701f40402000001db2b690b37306a1e04030a00000063092b15056640560193020b170b1a0e2400090101052501e70401000003020308000f2501020100061301b5020000020203b4040200000302020f00060c0105060103020700030202020700010700810e00370101000100
      (by decide) ⟨147, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block132 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨97,2,false⟩,⟨127,1,true⟩],213,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block131 (.nil))
      29 117 0x826010eb304010005000a32010a2001072601065b0108f504010005000c060107250102010005060103020202070002020800000005c5020f00052a01c404020300082a0143344855480c2e622b1e47010c0d000509010106008104000613010202059f0401000003020302070d00340101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block133 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨97,1,true⟩,⟨127,1,false⟩],195,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block130 (.cons rankEightVal2Compactcomponent_25Block128 (.nil)))
      24 203 0x85d01055901085d01051001158304010400063d0106140113eb0409fd050005230109f5040300000600050f01b90401000000000c8902000002020c88040685020100020206840404001d000f1601050401070c010302070003050005080100800202070002020700383e4c49072c340e091603010c1700053c01080011392206175d0c233316181602011000061801030208002e1b03482e0305180c30481204030e1300112c01020207fb0424280b05110e05010a0f01610c050100020203fd04031b00210101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block134 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨97,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block126 (.cons rankEightVal2Compactcomponent_25Block125 (.cons rankEightVal2Compactcomponent_25Block124 (.cons rankEightVal2Compactcomponent_25Block122 (.nil)))))
      24 283 0x1c8d781cd1ed8b9e90286cbc0d95cccf8f502d3fd8fc801a9fec7e40382b4bef10391f1ced40802948414a50202008930dcc6c1b64acbb5f4a7018a9093a5f10cc7a4d4f3044fe5947bb902024d00067801050a01051d01030100055401060002879ba68b015aecb474ac0d000c390106d7da98ee029a9fb2d208ebd2ace504ae97c6c908faf5ccb804bdbae69c02ecf6efcc68a1fba8084e81f16cc4020200890202060002020600030201a1be98cd016dc5d60185d0020300894b00060101062a0103fec50401ffaf070005280101ffa20403000025870900050801258604020400061a010000000002021fbb040fe102010002020fdd0403001500110c010302070003050005080100800202070002020709002a0101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block135 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨97,1,false⟩],603,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      27 75 0xb0c01081801081401050c01020206000302000700072901060003d2c6f2b3011992da7fc6020300891100060e010510010400810300060401020003020302010300810a00330101000100
      (by decide) ⟨301, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightVal2Compactcomponent_25Block136 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨97,1,false⟩],525,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block135 (.nil))
      24 241 0x30ffb0830101b4ff1be70a0008470110c9ef86af1595d8b1ab0d86f4beb311d2dde9af09f5a7e0c70cd8f5dad90623acf6018b87250010470118a887fd0101afe61bd40a00087b0113c7abd9f115bee6a4c905d1d4c6bd07c98f919510cdccb1c105b8b4ddef0622aaf9018aa50202008929000c520120d192f4abfb0aa5bbf9b5f513a2b0cce4950326aa0cfe020200891b00060c0104c504be0082030206090009230108e8c3a2f10101a2c91b890b000633010302000004000a2f01020100050401060100071f0106000202060002d0c9b5f7010192e91ab10203008903020018000504010302020300280101000100
      (by decide) ⟨262, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block137 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨97,1,false⟩],451,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block136 (.nil))
      27 536 0x16d8a7db0101fe9e1ea10a0005018001a1a3adc7835f83bb92c12ae6feb2d101ed92ae879d77d4a392d701c8b2e1e5b50601abe418ef2600067f010cb1adcdd90ca4daa4ab0fd8a89f890fcbd4f5db0fc99187850b9f918ecd0631d3f60197a625001202960108b90588008206000802900126989aed0101f7db1e880a00050194018eddd2c2cf36b5e0cdb501a2d4be9bd74aaccca6bd38d7e8dbeb3593d4e6c10601a7b018db25000639010bda988d810130b0fa0196a802030e000e01b00112b199dbfdf716d8848f849b17c699b2ebef03408b0fbe17000801c0010ef7f0cfa5d71bfbb9d3fdef14cffae6f5a5033bf50f8c17000801c00118c4f0cd0101dfff1da80203008901b0b18392df019ea4f5abad01b498a7c70284fc98b98d01c9e8f9a5eb01f5c2dca0c9060197ac188c370006620113b7ecca9710e2b0e0f910e7d7d8f90e929befdb09a4b791fb0cd1c8c7f5062bdffc0192c825000b01b401070a0103020603000801a60102060021e6dfa282d934eaf3f5ceb722daf18d8cd90333fe0eb01a00083e011dc7e4f9ddf504b4c1d1a7950acdf7f58d830331cc0e9a02020089020206002691bfd18da726d9a3e7d5d703c2a69587e5032f940df0020200890302060015c8ba850101bda61ca402030089030203020fc4c3aaef0b83a3d1d307b6c88dc302f5a8b4a713a7ebc5a309cf88a1e10624fcc9018db7020200890000007c0005040103020203002c0101000100
      (by decide) ⟨225, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block138 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨97,1,false⟩],381,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block137 (.nil))
      24 533 0x4f81b0abcd0bec98a6c3dd06c2998291d111dfaff8a9e10dd0c1a8b2ef0ce791cbcea50617bb08b828000701b9010601840198c08b83c70ca0baf0c4951083d0e59589036fb912cb16000501bf01050196010cf006ba008213d4dde7fe0102d0b920bb11000802b80101d2b3dececf52b792f8d7408bc1bdab01a2c8c090ed0188fcb0ffd501b192a39e8f0601e3aa1ad72800064b0108ede893db0141dba101a2aa0c001001b3011a87f09a91a91686bbf38f870887b2cad4e50485fea3d2c31894f3fcc0fb159badcbf6ad0614ae088829000701a101077a01051f01c8fed28bef02f281b186d31fb3d1b1e1cf035aca11a1160008029c010c9af7df0102a7971fc302030089019ffe84a69701ae90f59ced01dad4fddaad01e8e7eed18301bbcface38752c588a8870601c7b919f5370006390105b6be92a90139d3d5019dd102030e000e019e0119f9bab1ccf910c7f8ff9db31ee5b7d9e1e903539e10e31700064c01060003020ba205f800822cb3f1c19f95010299e31f8b02030089030202000fd9f8a6af0193bae7fbeb01959aa2e4a92283e0a3df01d0c594dbd501f3b8d2b3d30601beb119c602020089030201e4e3b0ad0fc1eb88b902dd9bebd710baa3c3e301f3dbcc970bfbd7c1c9063784b2019bb7020200890000007800080401000302000525011bf48d99f5bb18c7c8bcea9528f3f5fdf1fb034bfd10a90202008902020600020202020624002c0101000100
      (by decide) ⟨190, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block139 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨97,1,false⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block138 (.nil))
      21 422 0xff6b6b6cd0f8fc88685a11493b3fcb0850dacace1dfd310aca3bebc9715a799e6a1d90628a00a9a28000701d601084401b0078d008206dcd2d7eb0103e09623c710000b4401a5f40a9e008203020e8b82d1bb0146b1f801b1e3020316001202d3010cbe0785008225d2dcdbbb0103ca84239e020300891500063e0101a7c409f20082030212d48397eb13def380b30abfe88ff10bcad7f8b90393bce2ad0a8ecfa2c50646db8d01b0982e001201f60116af9b92afb303fce192e1831799878c889f04e6cd8cb9ef0bc8f3d9b5d30cf69582b4e7061fee09a92900073b010b01c10109f29ea3e4dd0dd6f5abfaeb19c7cdbea5b302a8ef8fafa30389e6f7b3d918ecdcebbeaf061df70994290006550106010005018201020100070186010ce306df00820982e5efa5010387a321e202030089030202000193d5febf8f78bcc9b9a5019ba3a7aea7018089f2a8bd7ad1ce8ddb01a3b6c093f10601f8b21be002020089030210c5b4c8a904e0cac2b309ff9aeb8313e9ecd0cf0d92cbb9f70394c6bdcb0647e6c101a8ea02020089700005010108040107060103020202060500260101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block140 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨97,1,false⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block139 (.nil))
      24 437 0x3021bce0ae800820302060b00087f0102060013dc929a1fa7beb91d87d0c8209690820402c98e1ad802020089021e00050190010a9b07e200821cc0d8aace8f010281bc26ef020300891600083d017a9b10d20082030215c3b69ec909e7f3ec9b07a7c48fa1119bbdc8b50ac68adc8504f1f4cabb063e9bf701c2ab02022f000b79010601ad01c08fa096a703b289eaac9f108cdeb8f5dd10fed9838bd50ddedef9a79702e7a8adbeef063bf60bc128000e01af010ac307d7008221aed0c5a7010585fa26b911000b01af0181850fb200820302079dc8f7b5013efcd701c0a10203008918000e01d201748a9cb5950390ba95c2d708c894d6efc50ae4c4cffd8703e3c1e598e511a3f3d5eca30632e70b8428000c37010202099488cbb8cd01bddec8d08707aed39881ef14d6c4edc2c302ad8cd9bfed0fbcfe82c6d7062c9d0ab30202008903020632000763010bee07a7008203d7dbde8501049be924c8020300891500064801019cba0bc60082030203020ec0f28af4a104f2e3b6e0972fb1a3b7f69d25e394e3e2930ed1c7f784c914cf83f5d1eb0644d0cf01b6e8020200893a000701010504010302020300220101000100
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block141 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨97,1,false⟩],197,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block140 (.nil))
      21 241 0x4000901ab010d019101379c2cc300820000030212f7e0fafd128dd4d38f05d9e0ecd304efd4c4e50983f7d2a912c1b099d10619ffec01ded5020231000f3401096e0170e8219004000b6f01bb8f82810124b2b501d8cb0b000d6f0107100115e40e9e040005018901075b0105200105100117bb0def0400061001065f0118e00dc30400061701020206030006280182030201b1f813b300820a00061e0103020688e9bfb1012fedf601d0ac0203008912000637010302020300052a013fd9af8107daadda5897b98503039dc11ce8020300891600060c011bb70bc40082030206000302020d00240101000100
      (by decide) ⟨98, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block142 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨97,1,false⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block134 (.cons rankEightVal2Compactcomponent_25Block133 (.cons rankEightVal2Compactcomponent_25Block132 (.cons rankEightVal2Compactcomponent_25Block141 (.nil)))))
      19 105 0x1106010910010a1e010b0a01086e01820302020002020608001901010a310102020200082301020202000619013d8dcbe7018c8dca950206d09a26e402020089031400091601030100051701070002000501010913011b8902000002021b8804020b00150101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block143 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨97,1,true⟩,⟨103,1,true⟩],489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      33 134 0x2020302070500130181010d7101052e0105cf0200065001ce04020300072101af04010000220101d722043c01390e0606010c0000000302080000001c00052501a50401000400192b010585020000020205840402000003020210000f080103020700020200800202070004e102590f143b091b181114110a0504df02031f003f0101000100
      (by decide) ⟨244, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightVal2Compactcomponent_25Block144 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨97,1,true⟩,⟨103,1,true⟩],399,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block143 (.nil))
      29 130 0xb390117540108b3020005270108b204049d05000527010499040404000a5101030207000107008107ed020000020207ec0403f7020100020203f6040400000320000616010b3a01060601020207000400092c01ff0100091201081a01e9040100040005080103020700020200800202070000000202069f04011400370101000100
      (by decide) ⟨199, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block145 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨97,1,true⟩,⟨103,1,true⟩],333,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block144 (.nil))
      27 148 0x302000016fb060005470116fa040bbf05000501a3010bbd04040005000a16011a50010b300100000db70400055c010db60430190e30302021080702050a0c050100020206db0404000003021d000a2201050401070c010302070003050005080100800202070002020700030208000202081100071c0109f7020000020209f6040581020100020204fb040415002b0101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block146 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨97,1,true⟩,⟨103,2,false⟩],505,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      33 140 0xc5e01401e02b4240513651206010a0c000508010800020006170106810401000005df0800065101de0402000400061c01d30401000400132201052b01ad0401000003020208000b06010302070003050005310103020800000005870200000202058604020000010700811700050a01ff040100000000020204f904010000020202020714003e0101000100
      (by decide) ⟨252, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block147 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨97,1,true⟩,⟨103,2,false⟩],423,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block146 (.nil))
      28 129 0x302030300051c0100010007680108d3040100000302020900093c01020202030007170107d10200061901d001000c19010000000007b7020000020207b6040200000312000b2c0137453e0a6024423624104b360c0000000302081300051e01020206df040100000202030b000506010202070003020302070900340101000100
      (by decide) ⟨211, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block148 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨97,1,true⟩,⟨103,2,false⟩],347,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block147 (.nil))
      30 140 0x3020303000f290102010007170100000fff04000559010ffe04020005000c5f010d4d011e2a2b060e690c24390b0406661210031011000514010302792e593d0e1515244a6a24010c0f000f4d010ba102000533010ba00402000003020309000906010302020207001b02330b027114360c070a110009140109ab020000020209aa04020b00330101000100
      (by decide) ⟨173, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block149 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨97,2,false⟩,⟨103,1,true⟩],509,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      33 148 0xc660106890200050d0106880402000005e50800064001e4040200000500053601d90401000400133c015d1b01f62010240260242b0a00000e00072d01000005b30400063301b20402000003020208000b0601030100093401010700810400050d018b0401000005850700050d0105840402000004ff080005080104fe04020000020700050601030202020705003e0101000100
      (by decide) ⟨254, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block150 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨97,2,false⟩,⟨103,1,true⟩],423,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block149 (.nil))
      28 143 0x663010182403b3c081940084c21210842010e100005370101060081000008e3080005350108e20200063501020100094501020100053f015c654b0f1334602511246c490c0d0009500107dd020300051001dc0402000400093501020207c1040100000309000b190106e9020005080106e80402000002020309000506010202070003020302070900360101000100
      (by decide) ⟨211, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block151 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨97,2,false⟩,⟨103,1,true⟩],339,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block150 (.nil))
      32 132 0x3020303000f2f01020100081d01077e0110b1020000020210b00402000c000c44010d320119794e130b16253a0872180606010e0f00050901010600810400083f010bb904010000030203090009060103020202070016034b1e192f01d81b2d0c1d1e1f061e040201121a00050701030202000a1001020209bb04010600350101000100
      (by decide) ⟨169, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightVal2Compactcomponent_25Block152 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨97,1,true⟩,⟨103,1,false⟩],303,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block145 (.cons rankEightVal2Compactcomponent_25Block148 (.nil)))
      16 171 0x383c703000524010383c60401c1e9070005018a0101c1e3040400000302030207000202000028b5130005080128b40403000560011a030d207b0809651c3320100e030e0f00050f0101ee18511d05601001080a00111a011fd1040104001462010202020010270144eb020005270144ea0422b9050005270122b504040000020200800a000604010700030200001ba102000002021ba0040dd302010002020dd004041b00150101000100
      (by decide) ⟨151, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block153 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨97,1,false⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block142 (.cons rankEightVal2Compactcomponent_25Block152 (.cons rankEightVal2Compactcomponent_25Block151 (.nil))))
      19 347 0x20200000285fff4cb03a2c8ddb604a2d5e1df5fb59cd302a6d7dca103c3a0c58c03fc988e9004c3adc9b5080287971aa90202008902a3b984af2ec9d6dbdb17b9d480ba43dff1d7e6044c89ee01a08f50000c01e2010801fc01063a0101a8fca3f70fae9ac50204e2a62b8802020089030215000a53010000020207abb10403d5df020100020203d5d80403000003020302071c00090e012b850401000006000627010202219d04010600160101076001086801000495b1aae503c7fee9f70484d0f4ab03b79eb3bd019ae581dc4db2c0ee03e39087b7018a84cba20802999d18ec0202008959999ee6cb4f83c8aadc5283e8cba747ee928fb80451a5be019791020200890000005400054d01064501060100071c010001c2e6de0194ae02030089020206000211000a2f018203cfa4f2e402ebf4f59503add9f1bd0301a1a390018f8e0203008903020600030202000302062700120101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block154 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨89,2,true⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 745 0x29ccc86b101aeb1a6ff028089919d0191eeb1eb01dcb5bee46e9adfb201c783a6f501bff2c9d00803809417f8020200891ca0ce8289359eddc4a03fdbbb92f412c68698b2046f86850191d14c00086e0102d9ddf0d201b18690f102c0d2dda2037d9398018ee916000502ea01bca0f6d303a9b2ca9e67ec9ffb02d4fdf3c603d6f88eb001ebbc87980397d0cdae0382c3b7d8080388f417850202008922ad86b88e208dbbd1a83acbfca1d138acb1baeb0471c9d3018c964b000603e70100004ab4f0d0c6850df0b5f782a401b989bdcaabec7cc582f0e88b7988f5b387c23cc4bad9c3e10396b2d7bdf7ba01e7ddc2aceda90854fb0adb020200893e000502c601e3baf8d5fff902e09fb0cae6cc03e1dac4b4a5da02debefca98cad0286b79096b2da01839bc88b99ad03de99dbf0f19c0284d6dbf4d8bb084cc20aac02020089400005029301ebfbe5950393bcbebd03c4edae8f0362ed8a0185e1150005019001f2b1f1af01c0debff202c590c690035cd28f018582020300890697eebaacd634c4e5d2efd3059bbcd086afd805c9e9c79ef2d507c593e1f3a0a907f3c0d98be3a607a498c2fa8fb904b8caf39afd88083a9c09af020200890302060001caf19cea01d784dd8403d2c3fad603549e900180e80203008901fdf8d38303a3b1ac950385f1ae9a0351d9847fc0018b00051901e3f1bb9503b9a5dac601c1ccddd9034ca39a7eee1400053201cdb485d003d5fa86c60394aadaa8034488ba7b990203008903a5b797fa02b792f4cb02a3b8ff89033fa2ae77eb02030089020202bc028937000612010302020300060c01a102850082030206000202029602820082020206000380e4c7a0e502d78cb1a29101879af0e0855dc2dae1b10401b79412f90202008933bc8dedd308849e95b12fe3ee87bf04abfeaf9d0434f8ff73a3020200890000030206006bacc1e502918fe3e20297eedb9603bdd1fd93018d8796e902b2eab8e60198a5b39502b9c9b09a082fb18e6fd10202008901030081018f00430101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block155 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨89,2,true⟩],589,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 475 0x30202021cbef7f0ce1ba991cbd116c9a8a3c415b3c1fec718b6f9f9a504dfe9a88d0ade8989b012c1aaac9b18bfca8dbe0901e0df20d20202008911cdc0bbe508c294ead30df8b584990301dcac20be020200890edae4ade604f9a6b4de02bfc0ad8d1da6ada2ac118c82fd9d02b9e687d10ed1a39a8204f0defcc411889c8ef50901d8e320a9018700063101020202b39683fbfb02bdfbedec8103cdb39196d303d898fb86d90896b7fe9af706eb9fa1b9d50628c50e9f2b00062e010485d9dbaaf72fc1e3c8c508ecf0eac7ff0596d8f2e5cd06dc90d0c3af04e092bab1bd0627b50e8e28000a01910108e585df98eb02a29ddfc4a10ac68e9be3a30483a69c8ed909df98f7af8d069aaaeefb8d0624ee0df50202008907dfbadac4f905909e80e1b307eadbd8d889059bbefef4c302a7b2e0f79f08f090cbe78d0623fe0de6560008310101a2f6febcd30998ba8c92f509c9fbb087e305a1c08bb49901f9e7e0b4db01a589a4ceb50621ed0dce2900065f01030203020be9f1c1a3d307aedb8d869109e2f48cccab05a7ddd8aee90c91fc93c8e705e4ac8cfaf5061ee20da30202008906aae0dcddd109fec394afeb1088ccef8b03e3eb84c1a504c1b1f684f709ecc1e4c4f5061ea20d9c0202008903025f00590101000100
      (by decide) ⟨294, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block156 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨89,2,true⟩],423,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block155 (.nil))
      47 327 0x3020aaf8590b819819ce8b30686c6d3b114d8deabac09f5c2cee412fad6958217a1e9d4d805cd8491dd09f497d1b30903afa926bb020200893900050101020f81d6a48a1498b1c0841ae3ebb58804d7addff10cf5d6929614d7defc8d1784fce5f318d7eba3941b85898cfa0903859525b83400061b0106e1fed1d5149fb6bec30bf1dee8890302fb9825981500091d01e6fcdee518c0f2a9cb1cd2f09ef90302d6f124a2140006730102010005710103020de1bbf3c102ff8fcead19e6f1be810302a1e322ff020200890fefd3ff9d15eebdcbe1038a8fc5a80988f991ec09e68fd3d312e4ae86b909e2c6ded11da48ba6f114a2a3ff890902958722b4020200890b93f7fae30ac99598f503f6e1e39d03028d8c229c020200890302030202021795b3a69307c3ced7d91fd3b3c89f0301f8ed21bf0202008902020302018e005b0101000100
      (by decide) ⟨211, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block157 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨89,2,true⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block156 (.nil))
      43 375 0x3020200060c0127b115a20082030202000a000708010203020302020002d0cbeefb089ac483dc11b2d9bcd810b4ec84b50f81ddfe8801f292e4800b8aa89cfc0a8cbae4d90ab3939cf709b5a5e4d412cdbb9dd005bdf083c802b0fbbed007faf3d3b1048ae1fd9b038cf4c4f807ab82dea206c7e5cd840ae5f3e6ae1301a5a2149d6c000754010003020291b3b4bd5ae585b1109eedb4ed0305df822bfe020200890ad4f086d851f8a6f512fef79fd608fbffbff306dfd2e99601e3bdabe40fc2c9ad8d0f89da829408d8a9def80905bd902bcc4d00055e010720010cc7a4cdad69f2b8bb1081deadd10304d6f829e302020089020202020302020205d1b7cec0318ba2940f9fb3dca609ff87affa10dc84d39b08ebc290d90ae1c1ad8702d096969604c695b2c40904838228950202008903020202020209c79ecc891d8baef10b99cdad9301efba8ffb0382daedc20e94a1c2a50ebeaaefa704d589cecc04ff92fbce0903c3ed278002020089019200530101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block158 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨89,2,true⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block157 (.nil))
      32 87 0x202748e39da00820800051601073401092401090601064c01061c01020100061c01082801063401820100080c0106010007060103020302020002070007060102020600030223dc15bf00820302020f003c0101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block159 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨89,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block158 (.cons rankEightVal2Compactcomponent_25Block154 (.nil)))
      23 470 0x183acd2c5bcf618b5f5f9bdd83dcdaaf994975edbe1cfa0b20405a4028501bb200006290102026cf110ab00820eaac0e5ce139e8eeec832dda0f3c137d0eefcbb0436f88501b5da020225000a3d0105efbf8a058fcfe907ffd1ef0303869511dc1200077f0105038a0101a6a10a8900820cf1cfcfa7014698ad01b0aa13000801be010302020003b5d2d3e58608e5f987a3970aa1d8e0dfc904f1c09796890ae0b193938005b098c9c9c002b8e780c5ad06ebf8a385f20802c8bf10dc02023c0007380102060008baba880af6b8840e81b5bf0302b1ac10b515000501ce0102060002abf48405d386d905fc90f40301fce50feb02031700067a0103d0f3a0f301e9b1e6e22bfc9ff7029d88c0c903cf82f4a201e7c1ba910193a9d3c52a8bf3a60802dbc91a8d020200893c95aac6850164bca4019ee60203008940000501af01dcd4d8fb01abc0b98703c899b7a502978597b102e2a8bfe801b1949ff401c6d5999603cded9e920801aeaf0dd4020200890302060002f7c0f8b801c3ffad8f02c687d3860301a897b90198f20203008901dcc0a2dc02b896ceb003aae2c4f903019ad1d80197e50203008902d9a1f8980286d6ec810295ccb3bd03018eacd70192ce02030089018600270101050401020205000400
      (by decide) ⟨45, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightVal2Compactcomponent_25Block160 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨83,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 252 0x2e5add487ab0285c5eac1d10201fbd4159002020089030223e7b5a7c6b73dc5b8a5a2c50248dfc30180c02b00060184010c01820103ac02aa04000c01a201052001061001fc02a503000d6801e802a00082050009018801ee9d8e919c019992dbafd25dcbb7ebab08c18589e10401d2cc14a90202008928d3c4b6fa1a9190c7f32ec0a282d41ffdee93cd043cf09b7bce0202008900000302054200082001b5029800820500085501020202a402950082030900091c010296029100820600073901060801072d01020206000180c5e6d901e7b283e902e7f9a89d032fa7db73a60203008903020520000508010302060003020507002e0101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block161 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨83,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block160 (.nil))
      23 793 0x202028401ef008201d9c0d38a028be0b69279f0bfdf01ac90a2e702b6eff0d502e98fd3dd02d5ffcfee01d79fddaa0802faa919d6020200890d8fbb8bb62ba9fb9a9909c289eeec27dcc9fdcf046dae90019c955400126401028801eb0082028aeb92a476d39ff902f3b0d1a601df98defb02a8afe4d6019497f2ab01a98c98c50390f5a3d8080380c819960202008925c1b7d4e206d5bddfad1be992b2d43a859dce9e046f94ec01999352000b65010803b001fe01e60082028687fd8a02b791a4c901ef8bfbe102a095a3a002b99ce7e702eaa68fa601c193f98f02a2a0e6be0802f2b418da3300056b0194ff81e636afe8ab931786c6829a0d99aa9ac8046b898a0196a7020200890000000022000802830161d8fff295b60593f8bf8be3d9039fc0bfb7c08d0291a5bfd0cdd3029cb5ffcde4f4018e9affe6f2ba02dad4ffc1d4de04da9dbf938fcb0861d80bbe3c000d028301a5ecb88ceef305a2a48fe8e8fe01a180fbbbe0db049db8d397dae605eee4cee4d29002f7b2a7b2a988058b9481a7e7be04e9f99293c3f80857fe0b8b3c000801ba01056e01ed8cb8d3999c0192bfcce8b5ce059ff5fde1818502c5a991f69db705b599d7d5c79c02daccebeae3ce01dcc89689e2a63f82aaf0c0d40851a30adc020200893f00090288010201fd01da008202f8a2f1980294ebfbc701ffb3969b036ac2c2018ed102031f000a018b0105f3c5eae6cc9903d2cad8b3a3943edf9de6a4cf05b6c8faf3baef04c1f6a4e6d28a02a0fb92b3a9850486dbe2e6d48506a5f4c7a6e9e50842f90a863c00064301060002000601920101e601d40082029fe7d4cf02ebadb2e40293c9c8ff02df8fa7940284a3fabb02cfe9d8d001fb8db1df01f885eeeb0860edaa018a9035000c018e01079adc93b9d39507cff0a5ffc6c604be98cf82f9fc04f3ace1c8edad06e989d59dde99079e9de7e3d1ca06d8c3c0bf8cc5048cc690e78580083d8409de3d000a450106000302030205000202060002a6b9e2c502d29ab6c10285e89ae802b1c8eee402c3ee8eed02efcee2e901c4c58bae02a39cc790084ea1cf01848d02020089030205000302054600280101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block162 : (⟨[⟨3,2,true⟩,⟨5,4,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨83,1,false⟩],909,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      43 35 0x100a010e0e01060a01080e010608010302030203020500010300810c00510101000100
      (by decide) ⟨454, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block163 : (⟨[⟨3,2,true⟩,⟨5,4,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨83,1,false⟩],745,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block162 (.nil))
      43 157 0x4ea6d9dbf303e4c1bef5a106aa8587e68b09c09fecffb905c0fe80fdaf04daddd1e3ad0621950e802800082f0108e0c18f97c91593fbbaaf71b3dbff8903fb91acffa5029fa1f5ecd306c8c3938ea50620dd0df9020200892b000c3001098107ae0400081001050e01a6079e03000a0e010889079604000e120107b5078504000e120106ff06f80082030205000a000602010302050300520101000100
      (by decide) ⟨372, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block164 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨83,1,false⟩],617,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block163 (.nil))
      38 384 0x87c0102000302020206002a8cc79fbb08f8c2d79c9106d6baa7a5d305c7fe88b7b103b2c1c5d8df02fb829edfb5062ece0fa33000073601073c0104f2ebb2ffaf07c1bff690c104eaec888302d3bfaf99950791ebb983e7068780a398dd062da90f91020200892c000a0c0103020200086701060009d5fbea85f705f6e2ccc8bb09d5d7afb0b705f6be91f2fb09a09ee6f5ab01e299f5a5a3062ab10ef62b0008300106ecf180b6ef4fd9c1d7b709b9b6cd9fe1039c9f8ec0a90aa2f3f1c3b907c4b1daac950629b00ee52800083501053701b1b9eacbe304e0ab99adcd0994f3eaa4db05c3e59986c506f7b18dc6cb09abf5c399bd0626f60ecc28000c6601030208d38196a08b038785df8999359adbd2f306839e94dfd90792ebd3af875395b68ff50623b00e9d290008310107d0a0f9bead0987d8cbb0e302c6ffe2fc8f03feb7b4eec50281facdfbfd08b2f9b8e7e70622e70e9602020089030205000302030235003b01010815010197919502b7a04e95020200890d00070101000100
      (by decide) ⟨308, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block165 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨83,1,false⟩],505,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block164 (.nil))
      32 368 0x501b6010701a0010597ccac8fa305ae8282b69103b2c29ccdbb03c8f7f2f4a930c7a8be8702fbdfa8be850642d110e428000c32013dcfa09f9704c5eeeccaf71fe8b3c9b504a887fff59506e5d19fbdbb4f87b1b491063fdb1025000d02b7010195a78e8bc705f988c4d4b904f0fb81f6cf019da582f69d3fe0cff69305b4dacca28d063df010b4020200892c00105a010e3a0110c4dfcbdb07f4ad86aabd03c3a29d87c702c0affdeeed0487c4ec81e704afafb59f9906399d1087020200892c000a100102010005100108400103020302060003020202060007c9adb3c6f903818eb1d38f07b0fe85b7ad02e8df83c3c306ddf7bc8f0587b4e4f1e10633d70fd334000c3501069199d0adb306e6c4bf87c101dbcca1b1eb02b0f7908bf906a185e5cfef01b5d997d2cd0632d50fc929000c340105b4dee999b313ddcc95d107b9aa9dd9fb0298a980d6990383cdc8978d08eedcf1cfbb0631ec0fc0020200890302050003020233003c0101000100
      (by decide) ⟨252, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block166 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨83,1,false⟩],403,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block165 (.nil))
      33 271 0xc7b0104d5dbae92a103dec8c6bde10386f8c1f187028fe5da9cc704c4bb9294e306a8b8ea8afd0667f412da29001201bd010686bfb79efb03f0d1da81fd0287cb8185c506c8cdebd6b904e687e4a18937e9b7d4bb06639812b828000b45010a0601097d010698efcb949703e59fbc8fd503a2e2f5bbbd6f92e6b6fb31cfc9e9a104c2cdf984950659bf11fa2700177e01e1b9aaf0a33ba8bba9a105e4ea95f7db02bed9a6b0d903a188b5ddcf04ebc4aba1dd06579911eb27000b4001065001084401fcaa8b9dcb07ccc0df99038ff39da7a306dcb59fbed902f7e2d8a9bf03d78bd9b6b5064eec11b2020200892b00070a01051001050003020200030202020600030203020611003e0101000100
      (by decide) ⟨201, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block167 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨83,1,false⟩],309,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block166 (.nil))
      33 65 0xe018e011c200117eb14f304001356011126010201001416010910010a160102020600030229a111ef00820c00080a0103020302050003020209003c0101000100
      (by decide) ⟨154, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightVal2Compactcomponent_25Block168 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨83,1,false⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block167 (.nil))
      32 131 0xb0601091e0141b42291008202020600020249f91eb5008212000a2a010a500137cbacfe6ffcfbd51fff91860303e3a11f93020300890317000f3001030202020600149dabe326a3e4c01690d88d0796daec040380d01cec02020089020206000000260007100108170182030200050d01030205000302020002020a003d0101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block169 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨83,1,false⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block168 (.cons rankEightVal2Compactcomponent_25Block161 (.nil)))
      21 398 0x89afcb908e58ec313a8d3a40303c0ce12ff020314000f6301087701e1d7fdd102f6d4efc10390f0fded0302ce919401bd8a020318000601e7010612010501000534014691098e04000a34010801c901069d88d20102df8b11cd020200890202060012000a02bc01020250e3078600820302020b0008019d010602a6018202da88aaf301accbd5a301ff85ad8d51c8d7bd02daf9aba001adbcd5d048ffb1c101fff6adba0802c6df1bff02020089358d9f89f42aee9dedaf1dcaf68af213abf4eead045eb9c401aaa402020089000000530005040105018701dc8582c745eec49c1da09ebe01a2b996f80190fdc5f1029696beab01d6b5c3f601edc898cd0801c8be0ed32b0011380180e7d8e54cfb9ff547f8a4f4148bec8467d8f1e033ecb8f002f1c8f3f72ee9bdef0801b4d60e802700081b01030206000302050001a6caf3df0101a3dd0de713000c3a0106f4ede1ae0a9ea8be8905bbb8d7da08e4f3b4b503d3d6abd106fd9188ac02c8cec4b2029aa1a1fd08018ccd0cf002020089030205000202063900240101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block170 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨71,2,true⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      34 463 0x27a3d1e09619a086ebc5019e80b0c8fc018ffce5d4ab04029fe717e0020200890db8b7b3cb18d0eb93f720bbc2cac92bd3f6aaf5045398e50190c03b0008029b0106da038b0400090c01e6038403000801b401059102fd04000601a8010195a3acaa01d6e7d6ec019edef09601e0a39ad801aac9a4fd01ec8dcfbf01b1d5f7ee01b484e8e9084584a40188e30202310009630182aeabf58e01d4f19c94a602b889d0f6c8028accc195e00401dfd51694020200892294e289bc2993a3c38120ce8b80d227ccccba970440d3da0186e43c00077b01a3c0c4f0028be2aa9901a2d88aac033fa4a00185e9020300890302021c00050c0103a502e30400070e0102020202fb02d70700074d019b91899ec301d0b8c1c7a42d94eecaec02d4b9e9c6ea0401afbb14ec0202008911c099cad901d482e3ec1eeeac9be40f8295b4f70432dc917ee63a00064801020202dc02d30082030206000280cad5ae01f5c5eeef019cabb0a0032d8ee07ba62100053c01a9d4c9a38c0186bae29e8b3c85cff5a802a78d82fbd0040194f0148b02020089000001b1e8d7970295d885d501fbdaa2e20329c78978b6020300890202060001caff9f8e01d3b8e3cf0192cc9ae00327db8277b3020300895800410101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block171 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨71,2,true⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block170 (.nil))
      30 461 0x19da8daf9ee01b4f5daa88430c0deb6a1488ddde4b70402a9a51d1b000502db011caac4a5cc2be6a5d78e24dbd4cddb07b4a0f18a0455f7df01b3841b000902bc01bf939d87e111b0a5c6c30202b3e61cf1020200892bbfc1c8df0bfca2cea40ca597bfd119c58dd3a90458fcd901afda2f000a670145e305920400080c01459a04e804000801a90144ce04c504000601a901018e88f5e0b10edeffd2ff018c87dbc1f70cdde5b4c50402d3f01bb40202008903e5f39ae00f9debc2fa0ea4aedca219dca784bc04629fc301a6df3b000a4e0141d1048f0400064e015ccebccca6019dc0acdcc2148796ec8854f986fca40402d6fe1ac50202008904f9ee83d2239595e7f00bc58fdff229e0b7c490046392bd01a1bd3a00084f01020240ca03f906000801970140e703f30400060197014bc583e2b361d9eec4f10202e28f19b1020200890bfaba858917d6dac8a809bfa6e3c1159bc7a6e00466aeba019ab72f00063801000001b6e2e6b4f358ccc4fca90202d7f518d9020200891bc9e987d204f7d8f7dd14b6e99cf22ac7ee9b900463b58a01969c02020089000002021d9703af3e000612010302020300050c010dee03a500820302060002020b87039c00820202061500380101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block172 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨71,2,true⟩],579,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 189 0x302030202020ddbc8ba8b0ef59acb8110b8e09add11d2b2abd313c6e9afa615ada4c8d715f38fdc8116a4818ff816e9eca3a20902e19328f60202008906dfd9b0a502ad9ceb930adbf897c90302da9e28dc020200890d9e9dc29e0395c0deea7b9193e50e9dcfbb9e11a7bae093029aafcb85178baecccd0584aeb1da02ca92a8b50902d4cf28c202020089030202018f00131e010a1401130c018203020302030207001b0101202b0102bec227f813f1020200890b001f0101000100
      (by decide) ⟨289, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block173 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨71,2,true⟩],419,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block172 (.nil))
      47 278 0x202020248ae30f100820302020259e7309a008214000501010211accee6ee09d8908a980ccce2e28404f8a485ae08ca8bb3950ebfcce38f038d8ad8b003ea9faeab09ebfcdec70904e3c12ef63400061b010ae0ce82bd05b4a9edab0ef5f7aee90304d3ea2ecf1500081d010a87ea91dd019ab1e2f306edb0e3c903049ae32dbb1500067201020100057001030231c282c7099b8fbec912f8e3f7c70303c7a92bef02020089118ec0d2be02ce87b8bb06cff99ee10cdcb5e0ef07b8a992d610cb83f5eb069fe093b811c6d7bb8a079bb3d8d70903b3ac2b90020200891283f991c112fad997bb0efd9ce1970303a6eb2af2020200890302030202020fe8aeba870103878329fd0203008902020181005b0101000100
      (by decide) ⟨209, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block174 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,2,true⟩,⟨37,1,false⟩],73,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block159 (.cons rankEightVal2Compactcomponent_25Block153 (.cons rankEightVal2Compactcomponent_25Block102 (.cons rankEightVal2Compactcomponent_25Block101 (.cons rankEightVal2Compactcomponent_25Block169 (.nil))))))
      21 373 0xbbdb4a0d9a407b0cfa7a78e04c1a29f90e534bda5decf0411b803ae01f41e0005390105d6829e01f5bd21b009000c390144f299c1889532c0ead9d98f3786a0b0fccf24d4f1c9cdc9040ba402e601dc1f0005450104a6a2c401dda61fd5020300890d000a02a0010201000a0284018203021def8afbab298192838930e7b0c8be3bf9b7d09c041ffde901c2eb0202008900000025000508010302020003020507000b01d101000004ce9fd0ba04d190feaf04d3bf98a604d6b0c69b04da86d28d04dcf8808204ddfea7fe04dfa699f90801e1d390019bb13200063e01020006b581de91ce0c9695abad9f0386fcffeadd08e890cd86ae02a881968acb088994e3a69c0a959bf3dee80ce4a4e8a5c70801ff890ede3800084901030206000e93c487f10101ed8c0ebb0202008902020600020206000fedbed70cfaeab50783a0a90490cc8705e5a8c402f2d4a208fcbff610c8e6bf0801c4a50dfa0202008903020648000e01010504010202050300160101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightVal2Compactcomponent_25Block175 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,2,true⟩,⟨37,1,false⟩],63,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightVal2Compactcomponent_25Block174 (.cons rankEightVal2Compactcomponent_25Block171 (.cons rankEightVal2Compactcomponent_25Block173 (.nil))))
      23 244 0x1bbf2caa5cf079fce96c301a3cacbedde029f89b2fcb139949580b901b4d2fc8f8c72facefdfc20ec96c8c8081f8b049a0292330005670108c2ad99029a9023ac020300890d0006040105000200060e01065501090a01820302020205001801a80116d7deddfd1896e5ffb907a88984b508e790a5f1042f9db401c7871b00086701020233d00bab0600080c013abb098e0082030700050c013bed08ca0400060c010202428b06e200820202060055c28b8fc338cfa3d6d5020293951e810202008902e2dad1c20896e1eda41defd5dffd23a3dcfbdf044fc59d01b6c7020200893f001f01010504010302050300080101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)
end

theorem rankEightVal2Compactcomponent_25_closed : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,2,true⟩,⟨37,1,false⟩],63,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  rankEightVal2Compactcomponent_25Block175

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H4_R1.H2 := by
  change rawFangClosedBelow [(3, 2, true), (5, 2, false), (17, 2, true), (37, 1, false)] 63 4 (10 ^ 21)
  exact box_closedBelow_iff_raw.mp rankEightVal2Compactcomponent_25_closed
