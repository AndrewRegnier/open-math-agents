import Mathlib

/-!
# $\Omega^2(S) \cong \tau(S)$ for simple modules

Source: https://mathoverflow.net/questions/314352
Credit: @samuelkahessay

Let `A` be an Artin algebra over a commutative Artinian ring `R` (so `A` is a finitely generated
`R`-module). The question asks whether `Ω²(S) ≅ τ(S)` for every simple left `A`-module `S` implies
that `A` is quasi-Frobenius (= self-injective). Here `Ω²(S)` is the second syzygy of `S` (the
kernel of `f` in a minimal projective presentation `P₁ →[f] P₀ →[p] S → 0`) and `τ(S) = D(Tr(S))`
is the Auslander-Reiten translate, where `Tr(S) = coker(Hom_A(f, A))` and `D = Hom_R(-, E)` is the
standard Artin-algebra duality with respect to an injective envelope `E` of `R / J(R)`.

We state the affirmative answer: `A` is left self-injective (`Module.Injective A A`), which for an
Artinian ring is equivalent to being quasi-Frobenius.
-/

namespace OMA.S_mo_314352

universe u

/-- A monomorphism `ι : M →ₗ[R] E` is essential if every nonzero submodule of `E` meets
`range ι` nontrivially. -/
def IsEssentialMono {R M E : Type u} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup E] [Module R E] (ι : M →ₗ[R] E) : Prop :=
  Function.Injective ι ∧ ∀ K : Submodule R E, K ≠ ⊥ → K ⊓ LinearMap.range ι ≠ ⊥

/-- An `R`-module `E` is an injective envelope of `M` if `E` is injective and admits an
essential monomorphism from `M`. -/
def IsInjectiveEnvelope (R M E : Type u) [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup E] [Module R E] : Prop :=
  Module.Injective R E ∧ ∃ ι : M →ₗ[R] E, IsEssentialMono ι

/-- A submodule `K ≤ P` is superfluous (small) if `L ⊔ K = ⊤` implies `L = ⊤`. -/
def IsSuperfluous {A P : Type u} [Ring A] [AddCommGroup P] [Module A P]
    (K : Submodule A P) : Prop :=
  ∀ L : Submodule A P, L ⊔ K = ⊤ → L = ⊤

/-- A projective cover `p : P →ₗ[A] M` is a surjection from a finitely generated projective
module whose kernel is superfluous. -/
def IsProjectiveCover {A P M : Type u} [Ring A] [AddCommGroup P] [Module A P]
    [AddCommGroup M] [Module A M] (p : P →ₗ[A] M) : Prop :=
  Module.Projective A P ∧ Module.Finite A P ∧ Function.Surjective p ∧
    IsSuperfluous (LinearMap.ker p)

/-- A minimal projective presentation `P₁ →[f] P₀ →[p] M → 0` consists of a projective cover `p`
of `M` together with a projective cover `f` of `ker p`. -/
def IsMinimalProjectivePresentation {A P₀ P₁ M : Type u} [Ring A]
    [AddCommGroup P₀] [Module A P₀] [AddCommGroup P₁] [Module A P₁]
    [AddCommGroup M] [Module A M] (f : P₁ →ₗ[A] P₀) (p : P₀ →ₗ[A] M) : Prop :=
  IsProjectiveCover p ∧ Module.Projective A P₁ ∧ Module.Finite A P₁ ∧
    LinearMap.range f = LinearMap.ker p ∧ IsSuperfluous (LinearMap.ker f)

/-- The `A`-dual `Hom_A(P, A)` viewed as a right `A`-module (left `Aᵐᵒᵖ`-module). -/
structure LinearDual (A P : Type u) [Ring A] [AddCommGroup P] [Module A P] : Type u where
  toLinearMap : P →ₗ[A] A

instance instAddCommGroupLinearDual (A P : Type u) [Ring A] [AddCommGroup P] [Module A P] :
    AddCommGroup (LinearDual A P) where
  add φ ψ := ⟨φ.toLinearMap + ψ.toLinearMap⟩
  add_assoc φ ψ χ := congrArg LinearDual.mk (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add φ := by cases φ; exact congrArg LinearDual.mk (zero_add _)
  add_zero φ := by cases φ; exact congrArg LinearDual.mk (add_zero _)
  nsmul n φ := ⟨n • φ.toLinearMap⟩
  nsmul_zero φ := congrArg LinearDual.mk (zero_smul ℕ _)
  nsmul_succ n φ := congrArg LinearDual.mk (succ_nsmul _ _)
  neg φ := ⟨-φ.toLinearMap⟩
  zsmul z φ := ⟨z • φ.toLinearMap⟩
  zsmul_zero' φ := congrArg LinearDual.mk (zero_smul ℤ _)
  zsmul_succ' n φ := congrArg LinearDual.mk (by
    show ((n.succ : ℕ) : ℤ) • φ.toLinearMap = (n : ℤ) • φ.toLinearMap + φ.toLinearMap
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n φ := congrArg LinearDual.mk (by
    show Int.negSucc n • φ.toLinearMap = -(((n.succ : ℕ) : ℤ) • φ.toLinearMap)
    rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel φ := congrArg LinearDual.mk (neg_add_cancel _)
  add_comm φ ψ := congrArg LinearDual.mk (add_comm _ _)

instance instModuleOpLinearDual (A P : Type u) [Ring A] [AddCommGroup P] [Module A P] :
    Module Aᵐᵒᵖ (LinearDual A P) where
  smul a φ :=
    ⟨{ toFun := fun x => φ.toLinearMap x * MulOpposite.unop a
       map_add' := fun x y => by simp [add_mul]
       map_smul' := fun r x => by simp [mul_assoc] }⟩
  one_smul φ := by cases φ; exact congrArg LinearDual.mk (LinearMap.ext fun x => mul_one _)
  mul_smul a b φ := congrArg LinearDual.mk (LinearMap.ext fun x => (mul_assoc _ _ _).symm)
  smul_zero a := congrArg LinearDual.mk (LinearMap.ext fun x => zero_mul _)
  smul_add a φ ψ := congrArg LinearDual.mk (LinearMap.ext fun x => add_mul _ _ _)
  add_smul a b φ := congrArg LinearDual.mk (LinearMap.ext fun x => mul_add _ _ _)
  zero_smul φ := congrArg LinearDual.mk (LinearMap.ext fun x => mul_zero _)

instance instModuleBaseLinearDual (R A P : Type u) [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup P] [Module A P] : Module R (LinearDual A P) where
  smul r φ :=
    ⟨{ toFun := fun x => algebraMap R A r * φ.toLinearMap x
       map_add' := fun x y => by simp [mul_add]
       map_smul' := fun a x => by
         simp only [LinearMap.map_smul, smul_eq_mul, RingHom.id_apply]
         rw [← mul_assoc, Algebra.commutes, mul_assoc] }⟩
  one_smul φ := by
    cases φ
    exact congrArg LinearDual.mk (LinearMap.ext fun x => by
      show algebraMap R A 1 * _ = _
      rw [map_one, one_mul])
  mul_smul r s φ := congrArg LinearDual.mk (LinearMap.ext fun x => by
    show algebraMap R A (r * s) * φ.toLinearMap x =
      algebraMap R A r * (algebraMap R A s * φ.toLinearMap x)
    rw [map_mul, mul_assoc])
  smul_zero r := congrArg LinearDual.mk (LinearMap.ext fun x => mul_zero _)
  smul_add r φ ψ := congrArg LinearDual.mk (LinearMap.ext fun x => mul_add _ _ _)
  add_smul r s φ := congrArg LinearDual.mk (LinearMap.ext fun x => by
    show algebraMap R A (r + s) * φ.toLinearMap x =
      algebraMap R A r * φ.toLinearMap x + algebraMap R A s * φ.toLinearMap x
    rw [map_add, add_mul])
  zero_smul φ := congrArg LinearDual.mk (LinearMap.ext fun x => by
    show algebraMap R A 0 * φ.toLinearMap x = 0
    rw [map_zero, zero_mul])

instance instIsScalarTowerLinearDual (R A P : Type u) [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup P] [Module A P] : IsScalarTower R Aᵐᵒᵖ (LinearDual A P) where
  smul_assoc r a φ := congrArg LinearDual.mk (LinearMap.ext fun x => by
    show φ.toLinearMap x * (r • MulOpposite.unop a) =
      algebraMap R A r * (φ.toLinearMap x * MulOpposite.unop a)
    rw [Algebra.smul_def, ← mul_assoc, ← Algebra.commutes, mul_assoc])

/-- The contravariant dual map `f* : Hom_A(P₀, A) →ₗ[Aᵐᵒᵖ] Hom_A(P₁, A)`. -/
def dualMap {A P₀ P₁ : Type u} [Ring A] [AddCommGroup P₀] [Module A P₀]
    [AddCommGroup P₁] [Module A P₁] (f : P₁ →ₗ[A] P₀) :
    LinearDual A P₀ →ₗ[Aᵐᵒᵖ] LinearDual A P₁ where
  toFun φ := ⟨LinearMap.comp φ.toLinearMap f⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The Auslander-Bridger transpose `Tr(f) = coker(f*)`, as a right `A`-module. -/
abbrev Transpose {A P₀ P₁ : Type u} [Ring A] [AddCommGroup P₀] [Module A P₀]
    [AddCommGroup P₁] [Module A P₁] (f : P₁ →ₗ[A] P₀) : Type u :=
  LinearDual A P₁ ⧸ LinearMap.range (dualMap f)

/-- Standard Artin-algebra duality `D(X) = Hom_R(X, E)` turning a right `A`-module into a
left `A`-module. -/
structure MatlisDual (R A E X : Type u) [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup E] [Module R E] [AddCommGroup X] [Module Aᵐᵒᵖ X] [Module R X]
    [IsScalarTower R Aᵐᵒᵖ X] : Type u where
  toLinearMap : X →ₗ[R] E

instance instAddCommGroupMatlisDual (R A E X : Type u) [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup E] [Module R E] [AddCommGroup X] [Module Aᵐᵒᵖ X] [Module R X]
    [IsScalarTower R Aᵐᵒᵖ X] : AddCommGroup (MatlisDual R A E X) where
  add ψ₁ ψ₂ := ⟨ψ₁.toLinearMap + ψ₂.toLinearMap⟩
  add_assoc ψ₁ ψ₂ ψ₃ := congrArg MatlisDual.mk (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add ψ := by cases ψ; exact congrArg MatlisDual.mk (zero_add _)
  add_zero ψ := by cases ψ; exact congrArg MatlisDual.mk (add_zero _)
  nsmul n ψ := ⟨n • ψ.toLinearMap⟩
  nsmul_zero ψ := congrArg MatlisDual.mk (zero_smul ℕ _)
  nsmul_succ n ψ := congrArg MatlisDual.mk (succ_nsmul _ _)
  neg ψ := ⟨-ψ.toLinearMap⟩
  zsmul z ψ := ⟨z • ψ.toLinearMap⟩
  zsmul_zero' ψ := congrArg MatlisDual.mk (zero_smul ℤ _)
  zsmul_succ' n ψ := congrArg MatlisDual.mk (by
    show ((n.succ : ℕ) : ℤ) • ψ.toLinearMap = (n : ℤ) • ψ.toLinearMap + ψ.toLinearMap
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n ψ := congrArg MatlisDual.mk (by
    show Int.negSucc n • ψ.toLinearMap = -(((n.succ : ℕ) : ℤ) • ψ.toLinearMap)
    rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel ψ := congrArg MatlisDual.mk (neg_add_cancel _)
  add_comm ψ₁ ψ₂ := congrArg MatlisDual.mk (add_comm _ _)

instance instModuleMatlisDual (R A E X : Type u) [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup E] [Module R E] [AddCommGroup X] [Module Aᵐᵒᵖ X] [Module R X]
    [IsScalarTower R Aᵐᵒᵖ X] : Module A (MatlisDual R A E X) where
  smul a ψ :=
    ⟨{ toFun := fun x => ψ.toLinearMap (MulOpposite.op a • x)
       map_add' := fun x y => by simp
       map_smul' := fun r x => by
         have hcomm : MulOpposite.op a • (r • x) = r • (MulOpposite.op a • x) := by
           calc MulOpposite.op a • (r • x)
               = MulOpposite.op a • ((r • (1 : Aᵐᵒᵖ)) • x) := by rw [smul_assoc, one_smul]
             _ = (MulOpposite.op a * (r • (1 : Aᵐᵒᵖ))) • x := by rw [mul_smul]
             _ = (r • MulOpposite.op a) • x := by
                 congr 1
                 apply MulOpposite.unop_injective
                 simp [Algebra.smul_def, Algebra.commutes]
             _ = r • (MulOpposite.op a • x) := by rw [smul_assoc]
         simp [hcomm] }⟩
  one_smul ψ := by
    cases ψ with
    | mk f =>
      exact congrArg MatlisDual.mk (LinearMap.ext fun x => by
        show f (MulOpposite.op (1 : A) • x) = f x
        rw [MulOpposite.op_one, one_smul])
  mul_smul a b ψ := congrArg MatlisDual.mk (LinearMap.ext fun x => by
    show ψ.toLinearMap (MulOpposite.op (a * b) • x) =
      ψ.toLinearMap (MulOpposite.op b • (MulOpposite.op a • x))
    rw [MulOpposite.op_mul, mul_smul])
  smul_zero a := congrArg MatlisDual.mk (LinearMap.ext fun x => rfl)
  smul_add a ψ₁ ψ₂ := congrArg MatlisDual.mk (LinearMap.ext fun x => rfl)
  add_smul a b ψ := congrArg MatlisDual.mk (LinearMap.ext fun x => by
    show ψ.toLinearMap (MulOpposite.op (a + b) • x) =
      ψ.toLinearMap (MulOpposite.op a • x) + ψ.toLinearMap (MulOpposite.op b • x)
    rw [MulOpposite.op_add, add_smul, map_add])
  zero_smul ψ := congrArg MatlisDual.mk (LinearMap.ext fun x => by
    show ψ.toLinearMap (MulOpposite.op (0 : A) • x) = 0
    rw [MulOpposite.op_zero, zero_smul, map_zero])

/-- The Auslander-Reiten translate `τ = D ∘ Tr` associated to a presentation map `f`. -/
abbrev ARTranslate (R A E : Type u) [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup E] [Module R E]
    {P₀ P₁ : Type u} [AddCommGroup P₀] [Module A P₀] [AddCommGroup P₁] [Module A P₁]
    (f : P₁ →ₗ[A] P₀) : Type u :=
  MatlisDual R A E (Transpose f)

/-- MathOverflow 314352: if an Artin algebra `A` satisfies `Ω²(S) ≅ τ(S)` for every simple
left `A`-module `S`, then `A` is quasi-Frobenius (self-injective). -/
theorem main :
    ∀ (R A : Type u) [CommRing R] [IsArtinianRing R] [Ring A] [Algebra R A] [Module.Finite R A]
      (E : Type u) [AddCommGroup E] [Module R E],
      IsInjectiveEnvelope R (R ⧸ Ring.jacobson R) E →
      (∀ (S : Type u) [AddCommGroup S] [Module A S] [IsSimpleModule A S],
        ∃ (P₀ P₁ : Type u) (_ : AddCommGroup P₀) (_ : Module A P₀)
          (_ : AddCommGroup P₁) (_ : Module A P₁)
          (f : P₁ →ₗ[A] P₀) (p : P₀ →ₗ[A] S),
          IsMinimalProjectivePresentation f p ∧
          Nonempty (LinearMap.ker f ≃ₗ[A] ARTranslate R A E f)) →
      Module.Injective A A := by
  sorry

end OMA.S_mo_314352
