/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.Flat
import Mathlib.Data.Nat.Choose.Sum

/-!
# Tensor product of connections

For a derivation `d : Derivation R A Ω` and connections `c₁ : ModuleConnection d M` and
`c₂ : ModuleConnection d N`, the **tensor product connection**
`c₁.tensor c₂ : ModuleConnection d (M ⊗[A] N)` is characterized on pure tensors by
`(c₁.tensor c₂) (m ⊗ₜ n) = rightComm A M Ω N (c₁ m ⊗ₜ n) + (assoc A M N Ω).symm (m ⊗ₜ c₂ n)`.

We also prove uniqueness (`ext_tmul`, `eq_tensor_iff`), pure-tensor horizontality
(`isHorizontal_iff_tmul`), horizontality of the symmetric monoidal structure maps on `A`-modules
(`TensorProduct.map`, `TensorProduct.comm`, `TensorProduct.assoc`, `TensorProduct.lid`,
`TensorProduct.rid`), the directional covariant derivative `evalDerivation` and its iterated
Leibniz formula on pure tensors, and flatness of the tensor product of flat connections.

## Main definitions

* `TauCeti.ModuleConnection.tensor`: tensor product connection on `M ⊗[A] N`.

## Main results

* `TauCeti.ModuleConnection.tensor_tmul`: formula on pure tensors `m ⊗ₜ[A] n`.
* `TauCeti.ModuleConnection.ext_tmul`, `TauCeti.ModuleConnection.eq_tensor_iff`: uniqueness and
  characterization of the tensor product connection on pure tensors.
* `TauCeti.ModuleConnection.isHorizontal_iff_tmul`: horizontality out of a tensor product tested
  on pure tensors.
* `TauCeti.ModuleConnection.IsHorizontal.tensor_map`,
  `TauCeti.ModuleConnection.isHorizontal_tensor_comm`,
  `TauCeti.ModuleConnection.isHorizontal_tensor_assoc`,
  `TauCeti.ModuleConnection.isHorizontal_tensor_lid`,
  `TauCeti.ModuleConnection.isHorizontal_tensor_rid`: horizontality of the symmetric monoidal
  structure maps.
* `TauCeti.ModuleConnection.evalDerivation_tensor_tmul`: directional covariant derivative on pure
  tensors: `∇_D(m ⊗ n) = ∇_D(m) ⊗ n + m ⊗ ∇_D(n)`.
* `TauCeti.ModuleConnection.evalDerivation_tensor_pow_tmul`: iterated Leibniz rule for
  `(c₁.tensor c₂).evalDerivation D ^ k` on pure tensors.
* `TauCeti.ModuleConnection.IsFlat.tensor`: the tensor product of flat connections is flat.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, Publ. Math. IHÉS **39** (1970),
  §1.
-/

public section

open TensorProduct
open scoped KaehlerDifferential

namespace TauCeti.ModuleConnection

section Tensor

variable {R A Ω M N : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid Ω] [Module A Ω] [Module R Ω]
  [AddCommMonoid M] [Module A M]
  [AddCommMonoid N] [Module A N]

private theorem apply_rightComm_tmul {Q : Type*} [AddCommMonoid Q] [Module A Q]
    (F : (M ⊗[A] N) ⊗[A] Ω →ₗ[A] Q) (G : M ⊗[A] Ω →ₗ[A] Q) (n : N)
    (h : ∀ m ω, F ((m ⊗ₜ[A] n) ⊗ₜ[A] ω) = G (m ⊗ₜ[A] ω)) (u : M ⊗[A] Ω) :
    F (TensorProduct.rightComm A M Ω N (u ⊗ₜ[A] n)) = G u := by
  induction u using TensorProduct.inductionOn with
  | tmul m ω => simpa using h m ω
  | add u v ihu ihv => simp only [add_tmul, map_add, ihu, ihv]

private theorem apply_assoc_symm_tmul {Q : Type*} [AddCommMonoid Q] [Module A Q]
    (F : (M ⊗[A] N) ⊗[A] Ω →ₗ[A] Q) (G : N ⊗[A] Ω →ₗ[A] Q) (m : M)
    (h : ∀ n ω, F ((m ⊗ₜ[A] n) ⊗ₜ[A] ω) = G (n ⊗ₜ[A] ω)) (v : N ⊗[A] Ω) :
    F ((TensorProduct.assoc A M N Ω).symm (m ⊗ₜ[A] v)) = G v := by
  induction v using TensorProduct.inductionOn with
  | tmul n ω => simpa using h n ω
  | add u v ihu ihv => simp only [tmul_add, map_add, ihu, ihv]

private noncomputable def tensorBil {d : Derivation R A Ω} (c₁ : ModuleConnection d M)
    (c₂ : ModuleConnection d N) : M →+ (N →+ (M ⊗[A] N) ⊗[A] Ω) where
  toFun m :=
    { toFun := fun n ↦
        TensorProduct.rightComm A M Ω N (c₁ m ⊗ₜ[A] n) +
          (TensorProduct.assoc A M N Ω).symm (m ⊗ₜ[A] c₂ n)
      map_zero' := by simp
      map_add' := fun n₁ n₂ ↦ by
        simp only [tmul_add, map_add]
        exact add_add_add_comm _ _ _ _ }
  map_zero' := by
    ext n
    simp
  map_add' m₁ m₂ := by
    ext n
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.add_apply, map_add, add_tmul]
    exact add_add_add_comm _ _ _ _

private theorem tensorBil_apply {d : Derivation R A Ω} (c₁ : ModuleConnection d M)
    (c₂ : ModuleConnection d N) (m : M) (n : N) :
    tensorBil c₁ c₂ m n =
      TensorProduct.rightComm A M Ω N (c₁ m ⊗ₜ[A] n) +
        (TensorProduct.assoc A M N Ω).symm (m ⊗ₜ[A] c₂ n) :=
  rfl

private theorem tensorBil_smul {d : Derivation R A Ω} (c₁ : ModuleConnection d M)
    (c₂ : ModuleConnection d N) (a : A) (m : M) (n : N) :
    tensorBil c₁ c₂ (a • m) n = tensorBil c₁ c₂ m (a • n) := by
  simp only [tensorBil_apply, c₁.leibniz, c₂.leibniz, add_tmul, tmul_add, map_add,
    smul_tmul, TensorProduct.rightComm_tmul, TensorProduct.assoc_symm_tmul]
  rw [add_assoc, add_comm ((m ⊗ₜ[A] n) ⊗ₜ[A] d a)]

/-- The **tensor product connection** `c₁.tensor c₂` on `M ⊗[A] N`. -/
noncomputable def tensor {d : Derivation R A Ω} (c₁ : ModuleConnection d M)
    (c₂ : ModuleConnection d N) : ModuleConnection d (M ⊗[A] N) where
  toAddMonoidHom := TensorProduct.liftAddHom (tensorBil c₁ c₂) (tensorBil_smul c₁ c₂)
  leibniz' a x := by
    induction x using TensorProduct.inductionOn with
    | tmul m n =>
      simp only [smul_tmul', TensorProduct.liftAddHom_tmul, tensorBil_apply, c₁.leibniz,
        add_tmul, map_add, TensorProduct.rightComm_tmul, smul_add]
      rw [← smul_tmul', ← smul_tmul', map_smul, map_smul]
      exact add_right_comm _ _ _
    | add x y ihx ihy =>
      simp only [smul_add, map_add, ihx, ihy, add_tmul]
      exact add_add_add_comm _ _ _ _

/-- Evaluation of `c₁.tensor c₂` on a pure tensor `m ⊗ₜ[A] n`. -/
@[simp]
theorem tensor_tmul {d : Derivation R A Ω} (c₁ : ModuleConnection d M)
    (c₂ : ModuleConnection d N) (m : M) (n : N) :
    (c₁.tensor c₂) (m ⊗ₜ[A] n) =
      TensorProduct.rightComm A M Ω N (c₁ m ⊗ₜ[A] n) +
        (TensorProduct.assoc A M N Ω).symm (m ⊗ₜ[A] c₂ n) :=
  TensorProduct.liftAddHom_tmul (tensorBil c₁ c₂) (tensorBil_smul c₁ c₂) m n

/-- Two connections on a tensor product agree if they agree on all pure tensors `m ⊗ₜ[A] n`. -/
theorem ext_tmul {d : Derivation R A Ω} {c₁ c₂ : ModuleConnection d (M ⊗[A] N)}
    (h : ∀ m n, c₁ (m ⊗ₜ[A] n) = c₂ (m ⊗ₜ[A] n)) : c₁ = c₂ := by
  ext x
  induction x using TensorProduct.inductionOn with
  | tmul m n => exact h m n
  | add x y ihx ihy => simp only [map_add, ihx, ihy]

/-- Characterization of the tensor product connection `c₁.tensor c₂` on pure tensors. -/
theorem eq_tensor_iff {d : Derivation R A Ω} (c₁ : ModuleConnection d M)
    (c₂ : ModuleConnection d N) (c : ModuleConnection d (M ⊗[A] N)) :
    c = c₁.tensor c₂ ↔
      ∀ m n, c (m ⊗ₜ[A] n) =
        TensorProduct.rightComm A M Ω N (c₁ m ⊗ₜ[A] n) +
          (TensorProduct.assoc A M N Ω).symm (m ⊗ₜ[A] c₂ n) := by
  constructor
  · rintro rfl m n
    exact tensor_tmul c₁ c₂ m n
  · intro h
    refine ext_tmul fun m n ↦ ?_
    rw [tensor_tmul, h]

/-- Horizontality of an `A`-linear map out of a tensor product can be tested on pure tensors. -/
theorem isHorizontal_iff_tmul {P : Type*} [AddCommMonoid P] [Module A P]
    {d : Derivation R A Ω} (c₁ : ModuleConnection d (M ⊗[A] N))
    (c₂ : ModuleConnection d P) (f : M ⊗[A] N →ₗ[A] P) :
    c₁.IsHorizontal c₂ f ↔
      ∀ m n, c₂ (f (m ⊗ₜ[A] n)) = f.rTensor Ω (c₁ (m ⊗ₜ[A] n)) := by
  rw [isHorizontal_iff]
  refine ⟨fun h m n ↦ h _, fun h x ↦ ?_⟩
  induction x using TensorProduct.inductionOn with
  | tmul m n => exact h m n
  | add x y ihx ihy => simp only [map_add, ihx, ihy]

/-- Tensor products of horizontal maps are horizontal. -/
theorem IsHorizontal.tensor_map {M' N' : Type*} [AddCommMonoid M'] [Module A M']
    [AddCommMonoid N'] [Module A N'] {d : Derivation R A Ω}
    {c₁ : ModuleConnection d M} {c₁' : ModuleConnection d M'}
    {c₂ : ModuleConnection d N} {c₂' : ModuleConnection d N'}
    {f : M →ₗ[A] M'} {g : N →ₗ[A] N'}
    (hf : c₁.IsHorizontal c₁' f) (hg : c₂.IsHorizontal c₂' g) :
    (c₁.tensor c₂).IsHorizontal (c₁'.tensor c₂') (TensorProduct.map f g) := by
  rw [isHorizontal_iff_tmul]
  intro m n
  rw [TensorProduct.map_tmul, tensor_tmul, tensor_tmul, map_add,
    (isHorizontal_iff _ _ _).mp hf m, (isHorizontal_iff _ _ _).mp hg n]
  congr 1
  · exact (apply_rightComm_tmul ((TensorProduct.map f g).rTensor Ω)
      ((TensorProduct.rightComm A M' Ω N').toLinearMap ∘ₗ
        ((TensorProduct.mk A (M' ⊗[A] Ω) N').flip (g n)) ∘ₗ f.rTensor Ω)
      n (fun m₁ ω ↦ by simp) (c₁ m)).symm
  · exact (apply_assoc_symm_tmul ((TensorProduct.map f g).rTensor Ω)
      ((TensorProduct.assoc A M' N' Ω).symm.toLinearMap ∘ₗ
        (TensorProduct.mk A M' (N' ⊗[A] Ω) (f m)) ∘ₗ g.rTensor Ω)
      m (fun n₁ ω ↦ by simp) (c₂ n)).symm

/-- The braiding `TensorProduct.comm A M N` is horizontal for the tensor product connection. -/
theorem isHorizontal_tensor_comm {d : Derivation R A Ω} (c₁ : ModuleConnection d M)
    (c₂ : ModuleConnection d N) :
    (c₁.tensor c₂).IsHorizontal (c₂.tensor c₁) (TensorProduct.comm A M N).toLinearMap := by
  rw [isHorizontal_iff_tmul]
  intro m n
  simp only [LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul, tensor_tmul, map_add]
  rw [add_comm]
  congr 1
  · exact (apply_rightComm_tmul ((TensorProduct.comm A M N).toLinearMap.rTensor Ω)
      ((TensorProduct.assoc A N M Ω).symm.toLinearMap ∘ₗ
        TensorProduct.mk A N (M ⊗[A] Ω) n)
      n (fun m₁ ω ↦ by simp) (c₁ m)).symm
  · exact (apply_assoc_symm_tmul ((TensorProduct.comm A M N).toLinearMap.rTensor Ω)
      ((TensorProduct.rightComm A N Ω M).toLinearMap ∘ₗ
        (TensorProduct.mk A (N ⊗[A] Ω) M).flip m)
      m (fun n₁ ω ↦ by simp) (c₂ n)).symm

/-- The associator `TensorProduct.assoc A M N P` is horizontal for the tensor product
connection. -/
theorem isHorizontal_tensor_assoc {P : Type*} [AddCommMonoid P] [Module A P]
    {d : Derivation R A Ω} (c₁ : ModuleConnection d M) (c₂ : ModuleConnection d N)
    (c₃ : ModuleConnection d P) :
    ((c₁.tensor c₂).tensor c₃).IsHorizontal (c₁.tensor (c₂.tensor c₃))
      (TensorProduct.assoc A M N P).toLinearMap := by
  rw [isHorizontal_iff_tmul]
  intro mn p
  induction mn using TensorProduct.inductionOn with
  | tmul m n =>
    simp only [LinearEquiv.coe_toLinearMap, TensorProduct.assoc_tmul, tensor_tmul,
      add_tmul, tmul_add, map_add]
    rw [add_assoc]
    congr 1
    · exact (apply_rightComm_tmul
        (((TensorProduct.assoc A M N P).toLinearMap.rTensor Ω) ∘ₗ
          (TensorProduct.rightComm A (M ⊗[A] N) Ω P).toLinearMap ∘ₗ
          (TensorProduct.mk A ((M ⊗[A] N) ⊗[A] Ω) P).flip p)
        ((TensorProduct.rightComm A M Ω (N ⊗[A] P)).toLinearMap ∘ₗ
          (TensorProduct.mk A (M ⊗[A] Ω) (N ⊗[A] P)).flip (n ⊗ₜ[A] p))
        n (fun m₁ ω ↦ by simp) (c₁ m)).symm
    · congr 1
      · exact (apply_assoc_symm_tmul
          (((TensorProduct.assoc A M N P).toLinearMap.rTensor Ω) ∘ₗ
            (TensorProduct.rightComm A (M ⊗[A] N) Ω P).toLinearMap ∘ₗ
            (TensorProduct.mk A ((M ⊗[A] N) ⊗[A] Ω) P).flip p)
          ((TensorProduct.assoc A M (N ⊗[A] P) Ω).symm.toLinearMap ∘ₗ
            (TensorProduct.mk A M ((N ⊗[A] P) ⊗[A] Ω) m) ∘ₗ
            (TensorProduct.rightComm A N Ω P).toLinearMap ∘ₗ
            (TensorProduct.mk A (N ⊗[A] Ω) P).flip p)
          m (fun n₁ ω ↦ by simp) (c₂ n)).symm
      · exact (apply_assoc_symm_tmul ((TensorProduct.assoc A M N P).toLinearMap.rTensor Ω)
          ((TensorProduct.assoc A M (N ⊗[A] P) Ω).symm.toLinearMap ∘ₗ
            (TensorProduct.mk A M ((N ⊗[A] P) ⊗[A] Ω) m) ∘ₗ
            (TensorProduct.assoc A N P Ω).symm.toLinearMap ∘ₗ
            TensorProduct.mk A N (P ⊗[A] Ω) n)
          (m ⊗ₜ[A] n) (fun p₁ ω ↦ by simp) (c₃ p)).symm
  | add u v ihu ihv => simp only [add_tmul, map_add, ihu, ihv]

/-- The left unitor `TensorProduct.lid A M` is horizontal for `d.moduleConnection.tensor c`. -/
theorem isHorizontal_tensor_lid {d : Derivation R A Ω} (c : ModuleConnection d M) :
    (d.moduleConnection.tensor c).IsHorizontal c (TensorProduct.lid A M).toLinearMap := by
  rw [isHorizontal_iff_tmul]
  intro a m
  simp only [LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, tensor_tmul,
    Derivation.moduleConnection_apply, TensorProduct.rightComm_tmul, map_add, c.leibniz]
  rw [add_comm]
  congr 1
  · simp
  · exact (apply_assoc_symm_tmul ((TensorProduct.lid A M).toLinearMap.rTensor Ω)
      (a • LinearMap.id) a (fun m₁ ω ↦ by simp [smul_tmul']) (c m)).symm

/-- The right unitor `TensorProduct.rid A M` is horizontal for `c.tensor d.moduleConnection`. -/
theorem isHorizontal_tensor_rid {d : Derivation R A Ω} (c : ModuleConnection d M) :
    (c.tensor d.moduleConnection).IsHorizontal c (TensorProduct.rid A M).toLinearMap := by
  rw [isHorizontal_iff_tmul]
  intro m a
  simp only [LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul, tensor_tmul,
    Derivation.moduleConnection_apply, TensorProduct.assoc_symm_tmul, map_add, c.leibniz]
  congr 1
  · exact (apply_rightComm_tmul ((TensorProduct.rid A M).toLinearMap.rTensor Ω)
      (a • LinearMap.id) a (fun m₁ ω ↦ by simp [smul_tmul']) (c m)).symm
  · simp

end Tensor

section Eval

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommMonoid N] [Module A N] [Module R N] [IsScalarTower R A N]

/-- Directional covariant derivative of `c₁.tensor c₂` on a pure tensor `m ⊗ₜ[A] n`:
`∇_D (m ⊗ n) = ∇_D(m) ⊗ n + m ⊗ ∇_D(n)`. -/
@[simp]
theorem evalDerivation_tensor_tmul (c₁ : ModuleConnection (KaehlerDifferential.D R A) M)
    (c₂ : ModuleConnection (KaehlerDifferential.D R A) N) (D : Derivation R A A) (m : M) (n : N) :
    (c₁.tensor c₂).evalDerivation D (m ⊗ₜ[A] n) =
      c₁.evalDerivation D m ⊗ₜ[A] n + m ⊗ₜ[A] c₂.evalDerivation D n := by
  rw [evalDerivation_eq_contract, evalDerivation_eq_contract, evalDerivation_eq_contract,
    contract_apply, contract_apply, contract_apply, tensor_tmul, map_add]
  congr 1
  · exact apply_rightComm_tmul (LinearMap.tensorComponent D.liftKaehlerDifferential)
      (((TensorProduct.mk A M N).flip n) ∘ₗ LinearMap.tensorComponent D.liftKaehlerDifferential)
      n (fun m' ω ↦ by simp [smul_tmul']) (c₁ m)
  · exact apply_assoc_symm_tmul (LinearMap.tensorComponent D.liftKaehlerDifferential)
      ((TensorProduct.mk A M N m) ∘ₗ LinearMap.tensorComponent D.liftKaehlerDifferential)
      m (fun n' ω ↦ by simp) (c₂ n)

/-- Iterated Leibniz formula for `(c₁.tensor c₂).evalDerivation D ^ k` on a pure tensor. -/
theorem evalDerivation_tensor_pow_tmul (c₁ : ModuleConnection (KaehlerDifferential.D R A) M)
    (c₂ : ModuleConnection (KaehlerDifferential.D R A) N) (D : Derivation R A A) (k : ℕ)
    (m : M) (n : N) :
    ((c₁.tensor c₂).evalDerivation D ^ k) (m ⊗ₜ[A] n) =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j) •
          (((c₁.evalDerivation D ^ j) m) ⊗ₜ[A] ((c₂.evalDerivation D ^ (k - j)) n)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_sum]
    simp only [map_nsmul, evalDerivation_tensor_tmul, nsmul_add, Finset.sum_add_distrib]
    rw [Finset.sum_choose_succ_nsmul (fun i j ↦
      ((c₁.evalDerivation D ^ i) m) ⊗ₜ[A] ((c₂.evalDerivation D ^ j) n)) k, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Nat.sub_add_comm hjle, pow_succ', mul_apply_eq_comp]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ', mul_apply_eq_comp]

end Eval

section Flat

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]

/-- The tensor product of two flat connections is flat. -/
theorem IsFlat.tensor {c₁ : ModuleConnection (KaehlerDifferential.D R A) M}
    {c₂ : ModuleConnection (KaehlerDifferential.D R A) N}
    (h₁ : c₁.IsFlat) (h₂ : c₂.IsFlat) : (c₁.tensor c₂).IsFlat := by
  rw [isFlat_iff]
  intro D E
  refine LinearMap.ext fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul m n =>
    have hm := LinearMap.congr_fun (h₁.evalDerivation_lie D E) m
    have hn := LinearMap.congr_fun (h₂.evalDerivation_lie D E) n
    simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp] at hm hn ⊢
    simp only [evalDerivation_tensor_tmul, map_add, hm, hn, sub_tmul, tmul_sub]
    abel
  | add x y ihx ihy =>
    simp only [map_add, ihx, ihy]

end Flat

end TauCeti.ModuleConnection
