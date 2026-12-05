module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinmay Giridhar, Philipp Vojta, Zohar
   Nussinov, Gerardo Ortiz, Andriy H. Nevidomskyy, "Algebraic Fusion in a (2+1)-dimensional
   Lattice Model with Generalized Symmetries", arXiv:2512.21436 (v1),
   https://arxiv.org/abs/2512.21436. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_21436.Defs
public import Mathlib.LinearAlgebra.Trace

/-!
# Pauli-Word Helpers and Full-Gauged Torus Duality

Provides finite-qubit Pauli-word and spin-eigenvalue helpers (`bitSpin_sq_complex`,
commutation/unitary conjugation lemmas) and formalizes Supplemental Material Sec. III.A
(`fullGaugedSpace`, `fullGaugedHam`, `fullGaussOp`, `projFullGauss`,
`finrank_range_projFullGauss`, `dualFullGaugedHam`, and `fullGaugedHam_mul_projFullGauss`).
-/

public section

namespace Papers.arxiv_2512_21436

open QuantumInformation
open scoped InnerProductSpace

section PauliWordAndDimensionHelpers

lemma bitSpin_sq_complex (b : Bool) : (bitSpin b : ℂ) ^ 2 = 1 := by
  rw [← Complex.ofReal_pow, bitSpin_sq, Complex.ofReal_one]
lemma pauliZProd_mul_pauliXProd {n : ℕ} (sx sz : Finset (Fin n)) :
    pauliZProd sz * pauliXProd sx =
      ((-1 : ℂ) ^ (sx ∩ sz).card) • (pauliXProd sx * pauliZProd sz) := by
  have h := congr_arg (((-1 : ℂ) ^ (sx ∩ sz).card) • ·) (pauliXProd_mul_pauliZProd_comm sx sz)
  rw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul] at h; exact h.symm
lemma pauliZProd_mul_pauliXProd_of_disjoint {n : ℕ} {sx sz : Finset (Fin n)}
    (h : sx ∩ sz = ∅) : pauliZProd sz * pauliXProd sx = pauliXProd sx * pauliZProd sz := by
  simpa [h] using pauliZProd_mul_pauliXProd sx sz
lemma pauliZProd_insert_of_notMem {n : ℕ} (a : Fin n) (s : Finset (Fin n))
    (ha : a ∉ s) : pauliZProd (insert a s) = pauliZOp a * pauliZProd s := by
  have hs : symmDiff {a} s = insert a s := by
    ext k; by_cases hk : k = a <;> simp [Finset.mem_symmDiff, hk, ha]
  rw [← hs, ← pauliZProd_mul, pauliZProd_singleton]
lemma pauliZProd_four_distinct {n : ℕ} {a b c d : Fin n} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    pauliZProd {a, b, c, d} = pauliZOp a * pauliZOp b * pauliZOp c * pauliZOp d := by
  rw [pauliZProd_insert_of_notMem _ _ (by simp [hab, hac, had]),
    pauliZProd_insert_of_notMem _ _ (by simp [hbc, hbd]),
    pauliZProd_insert_of_notMem _ _ (by simp [hcd]), pauliZProd_singleton, mul_assoc, mul_assoc]
lemma singleton_inter_image_of_injOn {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} {s t : Finset α} {a : α} (ha : a ∈ s) (ht : t ⊆ s) (hf : Set.InjOn f s) :
    ({f a} : Finset β) ∩ t.image f = if a ∈ t then {f a} else ∅ := by
  ext k; split_ifs with hat <;> simp only [Finset.mem_inter, Finset.mem_singleton,
    Finset.mem_image, Finset.notMem_empty, iff_false, not_and]
  · exact ⟨And.left, fun h ↦ ⟨h, a, hat, h.symm⟩⟩
  · rintro rfl ⟨r, hr, hreq⟩; exact hat (hf (ht hr) ha hreq ▸ hr)
lemma singleton_inter_image_empty {α β : Type*} [DecidableEq β] {f : α → β}
    {t : Finset α} {b : β} (hne : ∀ r ∈ t, f r ≠ b) : ({b} : Finset β) ∩ t.image f = ∅ := by
  ext k; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.mem_image, Finset.notMem_empty,
    iff_false, not_and]; rintro rfl ⟨r, hr, hreq⟩; exact hne r hr hreq
lemma pauliWord_mul_comm {n : ℕ} (sx₁ sz₁ sx₂ sz₂ : Finset (Fin n)) :
    (pauliXProd sx₁ * pauliZProd sz₁) * (pauliXProd sx₂ * pauliZProd sz₂) =
      ((-1 : ℂ) ^ ((sx₁ ∩ sz₂).card + (sx₂ ∩ sz₁).card)) •
        ((pauliXProd sx₂ * pauliZProd sz₂) * (pauliXProd sx₁ * pauliZProd sz₁)) := by
  rw [mul_assoc (pauliXProd sx₁), ← mul_assoc (pauliZProd sz₁), pauliZProd_mul_pauliXProd,
    smul_mul_assoc, mul_smul_comm]
  simp only [← mul_assoc]
  rw [pauliXProd_comm sx₁ sx₂, mul_assoc _ (pauliZProd sz₁), pauliZProd_comm sz₁ sz₂,
    mul_assoc (pauliXProd sx₂), ← mul_assoc (pauliXProd sx₁), pauliXProd_mul_pauliZProd_comm]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add, add_comm, mul_assoc]
lemma commute_disjointPauliWord {n : ℕ} {sx₁ sz₁ sx₂ sz₂ : Finset (Fin n)}
    (h12 : (sx₁ ∩ sz₂).card = (sx₂ ∩ sz₁).card) :
    Commute (pauliXProd sx₁ * pauliZProd sz₁) (pauliXProd sx₂ * pauliZProd sz₂) := by
  rw [Commute, SemiconjBy, pauliWord_mul_comm, h12, ← two_mul, pow_mul, neg_one_sq, one_pow,
    one_smul]
lemma pauliWord_mul_self_of_disjoint {n : ℕ} {sx sz : Finset (Fin n)}
    (hdisj : Disjoint sx sz) :
    (pauliXProd sx * pauliZProd sz) * (pauliXProd sx * pauliZProd sz) = 1 := by
  rw [mul_assoc, ← mul_assoc (pauliZProd sz),
    pauliZProd_mul_pauliXProd_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mp hdisj)]
  simp only [← mul_assoc]; rw [pauliXProd_mul_self, one_mul, pauliZProd_mul_self]
lemma isSymmetric_pauliWord_of_disjoint {n : ℕ} {sx sz : Finset (Fin n)}
    (hdisj : Disjoint sx sz) : (pauliXProd sx * pauliZProd sz).IsSymmetric := fun ψ φ ↦ by
  have hX : (pauliXProd sx).IsSymmetric := fun a b ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, pauliXProd_apply]
    exact Finset.sum_equiv (flipSet_involutive sx).toPerm (fun _ ↦ by simp) fun _ _ ↦ by simp
  have hZ : (pauliZProd sz).IsSymmetric := by rw [pauliZProd_def]; exact isSymmetric_diagBasisOp _
  change ⟪pauliXProd sx (pauliZProd sz ψ), φ⟫_ℂ = ⟪ψ, (pauliXProd sx * pauliZProd sz) φ⟫_ℂ
  rw [hX, hZ]; change ⟪ψ, (pauliZProd sz * pauliXProd sx) φ⟫_ℂ = _
  rw [pauliZProd_mul_pauliXProd_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mp hdisj)]
private lemma pauliX_comm_pauliZ_of_ne {n : ℕ} {p z : Fin n} (h : z ≠ p) :
    Commute (pauliXOp p) (pauliZOp z) := by
  rw [Commute, SemiconjBy, ← pauliXProd_singleton, ← pauliZProd_singleton,
    pauliXProd_mul_pauliZProd_comm]; simp [h.symm]
private lemma pauliZ_comm_pauliZ {n : ℕ} (a b : Fin n) : Commute (pauliZOp a) (pauliZOp b) := by
  rw [Commute, SemiconjBy, ← pauliZProd_singleton, ← pauliZProd_singleton, pauliZProd_comm]
private lemma pauliZ_mul_self_op {n : ℕ} (a : Fin n) : pauliZOp a * pauliZOp a = 1 := by
  rw [← pauliZProd_singleton, pauliZProd_mul_self]
private lemma comm_sq_one {M : Type*} [Monoid M] {a b : M} (hc : Commute a b) (ha : a * a = 1)
    (hb : b * b = 1) : (a * b) * (a * b) = 1 := by
  rw [mul_assoc, ← mul_assoc b, hc.symm.eq, mul_assoc, hb, mul_one, ha]
private lemma comm_pauliZ4 {n : ℕ} {A : QubitSpace n →ₗ[ℂ] QubitSpace n} {z₀ z₁ z₂ z₃ : Fin n}
    (h₀ : Commute A (pauliZOp z₀)) (h₁ : Commute A (pauliZOp z₁))
    (h₂ : Commute A (pauliZOp z₂)) (h₃ : Commute A (pauliZOp z₃)) :
    Commute A (pauliZOp z₀ * pauliZOp z₁ * pauliZOp z₂ * pauliZOp z₃) :=
  ((h₀.mul_right h₁).mul_right h₂).mul_right h₃
private lemma fourZ_mul_self {n : ℕ} (z₀ z₁ z₂ z₃ : Fin n) :
    (pauliZOp z₀ * pauliZOp z₁ * pauliZOp z₂ * pauliZOp z₃) *
      (pauliZOp z₀ * pauliZOp z₁ * pauliZOp z₂ * pauliZOp z₃) = 1 :=
  comm_sq_one (((pauliZ_comm_pauliZ z₀ z₃).mul_left (pauliZ_comm_pauliZ z₁ z₃)).mul_left
    (pauliZ_comm_pauliZ z₂ z₃)) (comm_sq_one ((pauliZ_comm_pauliZ z₀ z₂).mul_left
      (pauliZ_comm_pauliZ z₁ z₂)) (comm_sq_one (pauliZ_comm_pauliZ z₀ z₁)
        (pauliZ_mul_self_op _) (pauliZ_mul_self_op _)) (pauliZ_mul_self_op _))
    (pauliZ_mul_self_op _)
lemma pauliX_fourZ_mul_self {n : ℕ} (p z₀ z₁ z₂ z₃ : Fin n)
    (h₀ : z₀ ≠ p) (h₁ : z₁ ≠ p) (h₂ : z₂ ≠ p) (h₃ : z₃ ≠ p) :
    (pauliXOp p * pauliZOp z₀ * pauliZOp z₁ * pauliZOp z₂ * pauliZOp z₃) *
      (pauliXOp p * pauliZOp z₀ * pauliZOp z₁ * pauliZOp z₂ * pauliZOp z₃) = 1 := by
  rw [show pauliXOp p * pauliZOp z₀ * pauliZOp z₁ * pauliZOp z₂ * pauliZOp z₃ =
    pauliXOp p * (pauliZOp z₀ * pauliZOp z₁ * pauliZOp z₂ * pauliZOp z₃) by simp only [mul_assoc]]
  exact comm_sq_one (comm_pauliZ4 (pauliX_comm_pauliZ_of_ne h₀) (pauliX_comm_pauliZ_of_ne h₁)
    (pauliX_comm_pauliZ_of_ne h₂) (pauliX_comm_pauliZ_of_ne h₃))
    (by rw [← pauliXProd_singleton, pauliXProd_mul_self]) (fourZ_mul_self _ _ _ _)
lemma pauliZ_comm_pauliX_fourZ {n : ℕ} (z p z₀ z₁ z₂ z₃ : Fin n) (hz : z ≠ p) :
    Commute (pauliZOp z) (pauliXOp p * pauliZOp z₀ * pauliZOp z₁ * pauliZOp z₂ * pauliZOp z₃) :=
  ((((pauliX_comm_pauliZ_of_ne hz).symm.mul_right (pauliZ_comm_pauliZ z z₀)).mul_right
    (pauliZ_comm_pauliZ z z₁)).mul_right (pauliZ_comm_pauliZ z z₂)).mul_right
    (pauliZ_comm_pauliZ z z₃)
lemma pauliX_comm_pauliX_fourZ {n : ℕ} (q p z₀ z₁ z₂ z₃ : Fin n)
    (h₀ : z₀ ≠ q) (h₁ : z₁ ≠ q) (h₂ : z₂ ≠ q) (h₃ : z₃ ≠ q) :
    Commute (pauliXOp p * pauliZOp z₀ * pauliZOp z₁ * pauliZOp z₂ * pauliZOp z₃) (pauliXOp q) :=
  have cX : Commute (pauliXOp p) (pauliXOp q) := by
    rw [Commute, SemiconjBy, ← pauliXProd_singleton, ← pauliXProd_singleton, pauliXProd_comm]
  (((cX.mul_left (pauliX_comm_pauliZ_of_ne h₀).symm).mul_left
    (pauliX_comm_pauliZ_of_ne h₁).symm).mul_left
    (pauliX_comm_pauliZ_of_ne h₂).symm).mul_left (pauliX_comm_pauliZ_of_ne h₃).symm
lemma pauliX_fourZ_comm {n : ℕ} (p₁ p₂ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : Fin n)
    (ha₀ : a₀ ≠ p₂) (ha₁ : a₁ ≠ p₂) (ha₂ : a₂ ≠ p₂) (ha₃ : a₃ ≠ p₂)
    (hb₀ : b₀ ≠ p₁) (hb₁ : b₁ ≠ p₁) (hb₂ : b₂ ≠ p₁) (hb₃ : b₃ ≠ p₁) :
    Commute (pauliXOp p₁ * pauliZOp a₀ * pauliZOp a₁ * pauliZOp a₂ * pauliZOp a₃)
      (pauliXOp p₂ * pauliZOp b₀ * pauliZOp b₁ * pauliZOp b₂ * pauliZOp b₃) :=
  ((((pauliX_comm_pauliX_fourZ p₁ p₂ b₀ b₁ b₂ b₃ hb₀ hb₁ hb₂ hb₃).symm.mul_left
    (pauliZ_comm_pauliX_fourZ a₀ p₂ b₀ b₁ b₂ b₃ ha₀)).mul_left
    (pauliZ_comm_pauliX_fourZ a₁ p₂ b₀ b₁ b₂ b₃ ha₁)).mul_left
    (pauliZ_comm_pauliX_fourZ a₂ p₂ b₀ b₁ b₂ b₃ ha₂)).mul_left
    (pauliZ_comm_pauliX_fourZ a₃ p₂ b₀ b₁ b₂ b₃ ha₃)
lemma fourZ_mul_pauliX_fourZ {n : ℕ} (p z₀ z₁ z₂ z₃ : Fin n)
    (h₀ : z₀ ≠ p) (h₁ : z₁ ≠ p) (h₂ : z₂ ≠ p) (h₃ : z₃ ≠ p) :
    (pauliZOp z₀ * pauliZOp z₁ * pauliZOp z₂ * pauliZOp z₃) *
      (pauliXOp p * pauliZOp z₀ * pauliZOp z₁ * pauliZOp z₂ * pauliZOp z₃) = pauliXOp p := by
  let Z := pauliZOp z₀ * pauliZOp z₁ * pauliZOp z₂ * pauliZOp z₃
  have hXZ : Commute (pauliXOp p) Z := comm_pauliZ4 (pauliX_comm_pauliZ_of_ne h₀)
    (pauliX_comm_pauliZ_of_ne h₁) (pauliX_comm_pauliZ_of_ne h₂) (pauliX_comm_pauliZ_of_ne h₃)
  rw [show pauliXOp p * pauliZOp z₀ * pauliZOp z₁ * pauliZOp z₂ * pauliZOp z₃ = pauliXOp p * Z by
    simp only [Z, mul_assoc], ← mul_assoc, hXZ.symm.eq, mul_assoc, fourZ_mul_self, mul_one]
lemma pauliXSingleton_mul_pauliZProd_anticomm {n : ℕ} (a : Fin n) (s : Finset (Fin n)) :
    (pauliXProd {a} * pauliZProd s) * pauliZOp a =
      -(pauliZOp a * (pauliXProd {a} * pauliZProd s)) := by
  have hanti : pauliXProd {a} * pauliZProd {a} = -(pauliZProd {a} * pauliXProd {a}) := by
    simpa using pauliXProd_mul_pauliZProd_comm ({a} : Finset _) {a}
  rw [← pauliZProd_singleton a, mul_assoc, pauliZProd_comm s {a}, ← mul_assoc, hanti, neg_mul,
    mul_assoc]
/-- Unitary operator $X(s_x) Z(s_z)$ for disjoint support sets `sx` and `sz`. -/
noncomputable def pauliWordUnitary {n : ℕ} (sx sz : Finset (Fin n))
    (hdisj : Disjoint sx sz) : unitary (QubitSpace n →ₗ[ℂ] QubitSpace n) where
  val := pauliXProd sx * pauliZProd sz
  property := by
    rw [Unitary.mem_iff, LinearMap.star_eq_adjoint,
      (isSymmetric_pauliWord_of_disjoint hdisj).adjoint_eq, pauliWord_mul_self_of_disjoint hdisj]
    exact ⟨rfl, rfl⟩
@[simp] lemma coe_pauliWordUnitary {n : ℕ} (sx sz : Finset (Fin n))
    (hdisj : Disjoint sx sz) : ((pauliWordUnitary sx sz hdisj :
      unitary (QubitSpace n →ₗ[ℂ] QubitSpace n)) : QubitSpace n →ₗ[ℂ] QubitSpace n) =
      pauliXProd sx * pauliZProd sz := by rfl
@[simp] lemma star_pauliWordUnitary {n : ℕ} (sx sz : Finset (Fin n))
    (hdisj : Disjoint sx sz) :
    star (pauliWordUnitary sx sz hdisj) = pauliWordUnitary sx sz hdisj := Subtype.ext <| by
  rw [Unitary.coe_star, coe_pauliWordUnitary, LinearMap.star_eq_adjoint,
    (isSymmetric_pauliWord_of_disjoint hdisj).adjoint_eq]
lemma conjStarAlgAut_pauliWordUnitary {n : ℕ} {sx sz : Finset (Fin n)}
    (hdisj : Disjoint sx sz) (sx' sz' : Finset (Fin n)) :
    Unitary.conjStarAlgAut ℂ (QubitSpace n →ₗ[ℂ] QubitSpace n)
      (pauliWordUnitary sx sz hdisj) (pauliXProd sx' * pauliZProd sz') =
      ((-1 : ℂ) ^ ((sx ∩ sz').card + (sx' ∩ sz).card)) • (pauliXProd sx' * pauliZProd sz') := by
  rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, star_pauliWordUnitary,
    coe_pauliWordUnitary, pauliWord_mul_comm, smul_mul_assoc,
    mul_assoc (pauliXProd sx' * pauliZProd sz'), pauliWord_mul_self_of_disjoint hdisj, mul_one]
lemma conj_pauliWord_X {n : ℕ} {sx sz : Finset (Fin n)} (hdisj : Disjoint sx sz)
    (i : Fin n) (hi : i ∉ sz) : Unitary.conjStarAlgAut ℂ (QubitSpace n →ₗ[ℂ] QubitSpace n)
      (pauliWordUnitary sx sz hdisj) (pauliXOp i) = pauliXOp i := by
  rw [← pauliXProd_singleton, ← mul_one (pauliXProd {i}), ← pauliZProd_empty,
    conjStarAlgAut_pauliWordUnitary]; simp [hi]
lemma conj_pauliWord_Z {n : ℕ} {sx sz : Finset (Fin n)} (hdisj : Disjoint sx sz)
    (i : Fin n) (hi : i ∉ sx) : Unitary.conjStarAlgAut ℂ (QubitSpace n →ₗ[ℂ] QubitSpace n)
      (pauliWordUnitary sx sz hdisj) (pauliZOp i) = pauliZOp i := by
  rw [← pauliZProd_singleton, ← one_mul (pauliZProd {i}), ← pauliXProd_empty,
    conjStarAlgAut_pauliWordUnitary]; simp [hi]
private lemma hadamardUnitary_comm {n : ℕ} (i j : Fin n) :
    Commute (hadamardUnitary i) (hadamardUnitary j) := Subtype.ext <| by
  simp only [Submonoid.coe_mul, coe_hadamardUnitary, Module.End.mul_eq_comp]
  exact hadamardOp_comp_hadamardOp_comm i j
private lemma czUnitary_comm_all {n : ℕ} (i j a b : Fin n) :
    Commute (czUnitary i j) (czUnitary a b) := Subtype.ext <| by
  simp only [Submonoid.coe_mul, coe_czUnitary, Module.End.mul_eq_comp]
  exact czOp_comp_czOp_comm i j a b
private lemma conj_mul_unitary {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (u v : unitary (H →ₗ[ℂ] H)) (A : H →ₗ[ℂ] H) :
    Unitary.conjStarAlgAut ℂ (H →ₗ[ℂ] H) (u * v) A =
      Unitary.conjStarAlgAut ℂ (H →ₗ[ℂ] H) u (Unitary.conjStarAlgAut ℂ (H →ₗ[ℂ] H) v A) := by
  simp only [Unitary.conjStarAlgAut_apply, Submonoid.coe_mul, star_mul, mul_assoc]
private lemma conj_noncommProd_eq_of_forall {n : ℕ} {α : Type*} (s : Finset α)
    (u : α → unitary (QubitSpace n →ₗ[ℂ] QubitSpace n))
    (comm : (↑s : Set α).Pairwise (Function.onFun Commute u)) (A : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (hfix : ∀ a ∈ s, Unitary.conjStarAlgAut ℂ (QubitSpace n →ₗ[ℂ] QubitSpace n) (u a) A = A) :
    Unitary.conjStarAlgAut ℂ (QubitSpace n →ₗ[ℂ] QubitSpace n) (s.noncommProd u comm) A = A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.noncommProd_insert_of_notMem s a u comm ha, conj_mul_unitary,
        ih (comm.mono (Finset.subset_insert a s)) fun b hb ↦ hfix b (Finset.mem_insert_of_mem hb),
        hfix a (Finset.mem_insert_self a s)]
private lemma conj_pauliZProd_eq {n : ℕ} (u : unitary (QubitSpace n →ₗ[ℂ] QubitSpace n))
    (hf : ∀ i, Unitary.conjStarAlgAut ℂ (QubitSpace n →ₗ[ℂ] QubitSpace n) u (pauliZOp i) =
      pauliZOp i) (s : Finset (Fin n)) :
    Unitary.conjStarAlgAut ℂ (QubitSpace n →ₗ[ℂ] QubitSpace n) u (pauliZProd s) =
      pauliZProd s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => rw [pauliZProd_insert_of_notMem _ _ ha, map_mul, hf, ih]
private lemma conj_czUnitary_prod_pauliXOp {n : ℕ} (s : Finset (Fin n)) (i : Fin n)
    (comm : (↑s : Set (Fin n)).Pairwise (Function.onFun Commute (fun b ↦ czUnitary i b)))
    (hne : ∀ b ∈ s, i ≠ b) : Unitary.conjStarAlgAut ℂ (QubitSpace n →ₗ[ℂ] QubitSpace n)
      (s.noncommProd (fun b ↦ czUnitary i b) comm) (pauliXOp i) = pauliXOp i * pauliZProd s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hsym : symmDiff s {a} = insert a s := by
        ext k; by_cases hk : k = a <;> simp [Finset.mem_symmDiff, hk, ha]
      rw [Finset.noncommProd_insert_of_notMem s a _ comm ha, conj_mul_unitary,
        ih (comm.mono (Finset.subset_insert a s))
          (fun b hb ↦ hne b (Finset.mem_insert_of_mem hb)),
        map_mul, conjStarAlgAut_czUnitary_pauliXOp_left (hne a (Finset.mem_insert_self a s)),
        conj_pauliZProd_eq _ (fun k ↦ conjStarAlgAut_czUnitary_pauliZOp i a k) s,
        mul_assoc, ← pauliZProd_singleton a, pauliZProd_mul, symmDiff_comm, hsym]
private lemma finrank_range_conjStarAlgAut {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (u : unitary (H →ₗ[ℂ] H)) (P : H →ₗ[ℂ] H) :
    Module.finrank ℂ (LinearMap.range (Unitary.conjStarAlgAut ℂ (H →ₗ[ℂ] H) u P)) =
      Module.finrank ℂ (LinearMap.range P) := by
  let e : H ≃ₗ[ℂ] H := LinearEquiv.ofLinearMap (u : H →ₗ[ℂ] H) ((star u : unitary _) : H →ₗ[ℂ] H)
    (by rw [← Module.End.mul_eq_comp, Unitary.coe_mul_star_self]; rfl)
    (by rw [← Module.End.mul_eq_comp, Unitary.coe_star, Unitary.coe_star_mul_self]; rfl)
  have hr : Unitary.conjStarAlgAut ℂ (H →ₗ[ℂ] H) u P = (e : H →ₗ[ℂ] H) ∘ₗ P ∘ₗ e.symm := by
    ext x; simp [Unitary.conjStarAlgAut_apply, e]
  rw [hr, LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _ e.symm.range]
  exact (Submodule.equivMapOfInjective (e : H →ₗ[ℂ] H) e.injective _).symm.finrank_eq
private lemma pauliZPlusProjector_commute {n : ℕ} (a b : Fin n) :
    Commute (pauliZPlusProjector a) (pauliZPlusProjector b) := by
  simp only [Commute, SemiconjBy, Module.End.mul_eq_comp]; exact pauliZPlusProjector_comm a b
private lemma finrank_range_diagProjSubset {n : ℕ} (S : Finset (Fin n)) :
    Module.finrank ℂ (LinearMap.range (S.noncommProd pauliZPlusProjector
      (fun a _ b _ _ ↦ pauliZPlusProjector_commute a b))) = 2 ^ (n - S.card) := by
  classical
  have hprod : ∀ T : Finset (Fin n), ∀ hT, T.noncommProd pauliZPlusProjector hT =
      diagBasisOp (fun x ↦ if ∀ i ∈ T, x i = false then 1 else 0) := fun T hT ↦ by
    induction T using Finset.induction_on with
    | empty => ext ψ x; simp [diagBasisOp_apply]
    | insert a T ha ih =>
        ext ψ x; rw [Finset.noncommProd_insert_of_notMem T a _ hT ha, mul_apply_eq_comp,
          pauliZPlusProjector_apply, ih (hT.mono (Finset.subset_insert a T)), diagBasisOp_apply]
        by_cases hxa : x a = false <;> simp [hxa]
  rw [hprod S (fun a _ b _ _ ↦ pauliZPlusProjector_commute a b)]
  let extB : ({i : Fin n // i ∉ S} → Bool) → Fin n → Bool :=
    fun y i ↦ if hi : i ∉ S then y ⟨i, hi⟩ else false
  let emb : EuclideanSpace ℂ ({i : Fin n // i ∉ S} → Bool) →ₗ[ℂ] QubitSpace n :=
    { toFun := fun φ ↦ WithLp.toLp 2 (fun x ↦
        if ∀ i ∈ S, x i = false then φ.ofLp (fun j ↦ x j.1) else 0)
      map_add' := fun _ _ ↦ PiLp.ext fun _ ↦ by dsimp; split_ifs <;> simp
      map_smul' := fun _ _ ↦ PiLp.ext fun _ ↦ by dsimp; split_ifs <;> simp }
  have hemb_inj : Function.Injective emb := fun φ₁ φ₂ h ↦ by
    ext y; have hv := congr_arg (fun v : QubitSpace n ↦ v.ofLp (extB y)) h
    have hxS : ∀ i ∈ S, extB y i = false := fun i hiS ↦ by dsimp only [extB]; split_ifs; rfl
    simp only [emb, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
      ite_eq_left_iff.mpr fun h' ↦ absurd hxS h'] at hv
    rwa [show (fun j : {i // i ∉ S} ↦ extB y j.1) = y from funext fun j ↦ by
      dsimp only [extB]; split_ifs <;> first | exact absurd ‹↑j ∈ S› j.2 | rfl] at hv
  have hemb_rng : LinearMap.range emb = LinearMap.range
      (diagBasisOp (fun x : Fin n → Bool ↦ if ∀ i ∈ S, x i = false then 1 else 0)) := by
    ext ψ; refine ⟨fun ⟨φ, hφ⟩ ↦ ⟨emb φ, hφ ▸ PiLp.ext fun x ↦ ?_⟩,
      fun ⟨φ, hφ⟩ ↦ ⟨WithLp.toLp 2 (fun y ↦ φ.ofLp (extB y)), hφ ▸ PiLp.ext fun x ↦ ?_⟩⟩
    · simp only [diagBasisOp_apply, emb, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
      split_ifs <;> simp
    · simp only [diagBasisOp_apply, emb, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
      split_ifs with hx
      · rw [show extB (fun j ↦ x j.1) = x from funext fun i ↦ by
          by_cases hi : i ∈ S <;> simp [extB, hi, hx]]; simp
      · simp
  rw [← hemb_rng, LinearMap.finrank_range_of_inj hemb_inj, finrank_euclideanSpace,
    Fintype.card_fun,
    Fintype.card_bool, Fintype.card_subtype_compl (· ∈ S), Fintype.card_coe, Fintype.card_fin]
private lemma noncommProd_image_injOn {α β M : Type*} [DecidableEq β] [Monoid M]
    (s : Finset α) (g : α → β) (hg : Set.InjOn g s) (f : β → M)
    (comm : (↑(s.image g) : Set β).Pairwise (Function.onFun Commute f)) :
    (s.image g).noncommProd f comm = s.noncommProd (fun a ↦ f (g a))
      (fun _ ha₁ _ ha₂ hne ↦ comm (Finset.mem_image_of_mem g ha₁)
        (Finset.mem_image_of_mem g ha₂) (fun h ↦ hne (hg ha₁ ha₂ h))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      exact (Finset.noncommProd_congr (Finset.image_empty g) (fun _ _ ↦ rfl) comm).trans
        ((Finset.noncommProd_empty f _).trans (Finset.noncommProd_empty _ _).symm)
  | insert a s ha ih =>
      have ha' : g a ∉ s.image g := fun h ↦ by
        rcases Finset.mem_image.mp h with ⟨b, hb, hba⟩
        exact ha (hg (Finset.mem_insert_of_mem hb) (Finset.mem_insert_self a s) hba ▸ hb)
      have hc2 : (↑(insert (g a) (s.image g)) : Set β).Pairwise (Function.onFun Commute f) := by
        simpa [Finset.image_insert] using comm
      rw [Finset.noncommProd_congr (Finset.image_insert g a s) (fun _ _ ↦ rfl) comm,
        Finset.noncommProd_insert_of_notMem (s.image g) (g a) f hc2 ha',
        ih (hg.mono (Finset.subset_insert a s)) (hc2.mono (Finset.subset_insert (g a) _))]
      exact (congrArg (f (g a) * ·) (Finset.noncommProd_congr rfl (fun _ _ ↦ rfl) _)).trans
        (Finset.noncommProd_insert_of_notMem s a (fun b ↦ f (g b)) _ ha).symm
lemma mul_noncommProd_half_one_add {α H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (V : Finset α) (g : α → H →ₗ[ℂ] H) (hsq : ∀ v, g v * g v = 1)
    (hcomm : (↑V : Set α).Pairwise (Function.onFun Commute (fun v ↦ (1 / 2 : ℂ) • (1 + g v))))
    {v : α} (hv : v ∈ V) : g v * V.noncommProd (fun u ↦ (1 / 2 : ℂ) • (1 + g u)) hcomm =
      V.noncommProd (fun u ↦ (1 / 2 : ℂ) • (1 + g u)) hcomm := by
  classical
  have hsplit := (Finset.noncommProd_congr (Finset.insert_erase hv).symm (fun _ _ ↦ rfl)
    hcomm).trans (Finset.noncommProd_insert_of_notMem (V.erase v) v _ _ (Finset.notMem_erase v V))
  have hab : g v * ((1 / 2 : ℂ) • (1 + g v)) = (1 / 2 : ℂ) • (1 + g v) := by
    rw [mul_smul_comm, mul_add, mul_one, hsq v, add_comm (1 : H →ₗ[ℂ] H)]
  rw [hsplit, ← mul_assoc, hab]
lemma finrank_range_gaussProj {n : ℕ} {α : Type*} (V : Finset α)
    (physFn : α → Fin n) (ancFn : α → Finset (Fin n)) (hphys_inj : Set.InjOn physFn V)
    (hdisj : ∀ v ∈ V, ∀ u ∈ V, physFn v ∉ ancFn u)
    (hcomm : (↑V : Set α).Pairwise (Function.onFun Commute
      (fun v ↦ (1 / 2 : ℂ) • (1 + pauliXOp (physFn v) * pauliZProd (ancFn v))))) :
    Module.finrank ℂ (LinearMap.range (V.noncommProd
      (fun v ↦ (1 / 2 : ℂ) • (1 + pauliXOp (physFn v) * pauliZProd (ancFn v))) hcomm)) =
      2 ^ (n - V.card) := by
  classical
  let czBlock : α → unitary (QubitSpace n →ₗ[ℂ] QubitSpace n) := fun v ↦
    (ancFn v).noncommProd (fun b ↦ czUnitary (physFn v) b)
      (fun _ _ _ _ _ ↦ czUnitary_comm_all _ _ _ _)
  have hcz_pw : ∀ S : Finset α, (↑S : Set α).Pairwise (Function.onFun Commute czBlock) :=
    fun _ _ _ _ _ _ ↦ Finset.noncommProd_commute _ _ _ _ fun b _ ↦
      (Finset.noncommProd_commute _ _ _ _ fun a _ ↦ czUnitary_comm_all _ _ _ _).symm
  have hH_pw : ∀ T : Finset α,
      (↑T : Set α).Pairwise (Function.onFun Commute (fun b ↦ hadamardUnitary (physFn b))) :=
    fun _ _ _ _ _ _ ↦ hadamardUnitary_comm _ _
  let uCZ := V.noncommProd czBlock (hcz_pw V)
  let uDiag := V.noncommProd (fun v ↦ hadamardUnitary (physFn v)) (hH_pw V) * uCZ
  have hconj_gen : ∀ v ∈ V, Unitary.conjStarAlgAut ℂ (QubitSpace n →ₗ[ℂ] QubitSpace n)
      uDiag (pauliXOp (physFn v) * pauliZProd (ancFn v)) = pauliZOp (physFn v) := fun v hv ↦ by
    have hsplit := (Finset.noncommProd_congr (Finset.insert_erase hv).symm (fun _ _ ↦ rfl)
      (hcz_pw V)).trans (Finset.noncommProd_insert_of_notMem (V.erase v) v czBlock _
        (Finset.notMem_erase v V))
    have hHsplit := (Finset.noncommProd_congr (Finset.insert_erase hv).symm (fun _ _ ↦ rfl)
      (hH_pw V)).trans (Finset.noncommProd_insert_of_notMem (V.erase v) v _ _
        (Finset.notMem_erase v V))
    have huCZ_X : Unitary.conjStarAlgAut ℂ _ uCZ (pauliXOp (physFn v)) =
        pauliXOp (physFn v) * pauliZProd (ancFn v) := by
      dsimp only [uCZ]; rw [hsplit, conj_mul_unitary, conj_noncommProd_eq_of_forall (V.erase v)
        czBlock _ _ fun u hu ↦ conj_noncommProd_eq_of_forall (ancFn u) _ _ _ fun b hb ↦
          conjStarAlgAut_czUnitary_pauliXOp_of_ne (fun heq ↦ (Finset.mem_erase.mp hu).1.symm
            (hphys_inj hv (Finset.mem_erase.mp hu).2 heq))
            (fun heq ↦ hdisj v hv u (Finset.mem_erase.mp hu).2 (heq ▸ hb))]
      exact conj_czUnitary_prod_pauliXOp _ _ _ fun b hb heq ↦ hdisj v hv v hv (heq ▸ hb)
    have huCZ_Z : Unitary.conjStarAlgAut ℂ _ uCZ (pauliZProd (ancFn v)) = pauliZProd (ancFn v) :=
      conj_pauliZProd_eq _ (fun k ↦ conj_noncommProd_eq_of_forall V _ _ _ fun u _ ↦
        conj_noncommProd_eq_of_forall (ancFn u) _ _ _ fun b _ ↦
          conjStarAlgAut_czUnitary_pauliZOp (physFn u) b k) _
    rw [conj_mul_unitary, map_mul, huCZ_X, huCZ_Z, mul_assoc, pauliZProd_mul_self, mul_one,
      hHsplit, conj_mul_unitary, conj_noncommProd_eq_of_forall (V.erase v) _ _ _ fun b hb ↦
        conjStarAlgAut_hadamardUnitary_pauliXOp_of_ne fun heq ↦
          (Finset.mem_erase.mp hb).1 (hphys_inj (Finset.mem_erase.mp hb).2 hv heq),
      conjStarAlgAut_hadamardUnitary_pauliXOp]
  have hconj_proj : Unitary.conjStarAlgAut ℂ _ uDiag (V.noncommProd
      (fun v ↦ (1 / 2 : ℂ) • (1 + pauliXOp (physFn v) * pauliZProd (ancFn v))) hcomm) =
      (V.image physFn).noncommProd pauliZPlusProjector
        (fun _ _ _ _ _ ↦ pauliZPlusProjector_commute _ _) := by
    rw [Finset.map_noncommProd, Finset.noncommProd_congr rfl (fun v hv ↦ by
        rw [map_smul, map_add, map_one, hconj_gen v hv, ← pauliZPlusProjector_eq_half_one_add])
      (fun _ hv₁ _ hv₂ hne ↦ (hcomm hv₁ hv₂ hne).map _)]
    exact (noncommProd_image_injOn V physFn hphys_inj pauliZPlusProjector _).symm
  rw [← finrank_range_conjStarAlgAut uDiag _, hconj_proj, finrank_range_diagProjSubset,
    Finset.card_image_of_injOn hphys_inj]

end PauliWordAndDimensionHelpers

section FullGaugingTorus

/-- Full-gauged torus Hilbert space $\mathcal{H} \otimes \mathcal{H}_{\mathrm{ancilla}}$
with $L_x L_y$ matter qubits and $L_x L_y$ ancilla qubits. -/
abbrev fullGaugedSpace (Lx Ly : ℕ) := QubitSpace (Lx * Ly + Lx * Ly)
/-- Canonical equivalence `(TorusSite Lx Ly ⊕ TorusSite Lx Ly) ≃ Fin (Lx * Ly + Lx * Ly)`. -/
def fullGaugedEquivFin (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    (TorusSite Lx Ly ⊕ TorusSite Lx Ly) ≃ Fin (Lx * Ly + Lx * Ly) :=
  (Equiv.sumCongr (bareIdxEquiv Lx Ly) (bareIdxEquiv Lx Ly)).trans finSumFinEquiv
/-- Physical qubit index in `fullGaugedSpace Lx Ly`. -/
def fgPhysIdx {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (q : TorusSite Lx Ly) :
    Fin (Lx * Ly + Lx * Ly) := fullGaugedEquivFin Lx Ly (Sum.inl q)
/-- Ancilla qubit index in `fullGaugedSpace Lx Ly`. -/
def fgAncIdx {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (q : TorusSite Lx Ly) :
    Fin (Lx * Ly + Lx * Ly) := fullGaugedEquivFin Lx Ly (Sum.inr q)
lemma fgPhysIdx_injective (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    Function.Injective (fgPhysIdx (Lx := Lx) (Ly := Ly)) :=
  (fullGaugedEquivFin Lx Ly).injective.comp Sum.inl_injective
lemma fgAncIdx_injective (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    Function.Injective (fgAncIdx (Lx := Lx) (Ly := Ly)) :=
  (fullGaugedEquivFin Lx Ly).injective.comp Sum.inr_injective
@[simp] lemma fgPhysIdx_inj {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] {q₁ q₂ : TorusSite Lx Ly} :
    fgPhysIdx q₁ = fgPhysIdx q₂ ↔ q₁ = q₂ := (fgPhysIdx_injective Lx Ly).eq_iff
@[simp] lemma fgAncIdx_inj {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] {q₁ q₂ : TorusSite Lx Ly} :
    fgAncIdx q₁ = fgAncIdx q₂ ↔ q₁ = q₂ := (fgAncIdx_injective Lx Ly).eq_iff
@[simp] lemma fgPhysIdx_ne_fgAncIdx {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (q₁ q₂ : TorusSite Lx Ly) : fgPhysIdx q₁ ≠ fgAncIdx q₂ :=
  fun h ↦ by cases (fullGaugedEquivFin Lx Ly).injective h
@[simp] lemma fgAncIdx_ne_fgPhysIdx {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (q₁ q₂ : TorusSite Lx Ly) : fgAncIdx q₁ ≠ fgPhysIdx q₂ := (fgPhysIdx_ne_fgAncIdx q₂ q₁).symm

section ImplicitFG

variable {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]

/-- Physical Pauli-$X_q$ on `fullGaugedSpace Lx Ly`. -/
def fgX (q : TorusSite Lx Ly) : fullGaugedSpace Lx Ly →ₗ[ℂ] fullGaugedSpace Lx Ly :=
  pauliXOp (fgPhysIdx q)
/-- Physical Pauli-$Z_q$ on `fullGaugedSpace Lx Ly`. -/
def fgZ (q : TorusSite Lx Ly) : fullGaugedSpace Lx Ly →ₗ[ℂ] fullGaugedSpace Lx Ly :=
  pauliZOp (fgPhysIdx q)
/-- Ancilla Pauli-$\sigma^x_q$ on `fullGaugedSpace Lx Ly`. -/
def fgAncX (q : TorusSite Lx Ly) : fullGaugedSpace Lx Ly →ₗ[ℂ] fullGaugedSpace Lx Ly :=
  pauliXOp (fgAncIdx q)
/-- Ancilla Pauli-$\sigma^z_q$ on `fullGaugedSpace Lx Ly`. -/
def fgAncZ (q : TorusSite Lx Ly) : fullGaugedSpace Lx Ly →ₗ[ℂ] fullGaugedSpace Lx Ly :=
  pauliZOp (fgAncIdx q)
lemma fgX_def (q : TorusSite Lx Ly) : fgX q = pauliXOp (fgPhysIdx q) := by rfl
lemma fgZ_def (q : TorusSite Lx Ly) : fgZ q = pauliZOp (fgPhysIdx q) := by rfl
lemma fgAncX_def (q : TorusSite Lx Ly) : fgAncX q = pauliXOp (fgAncIdx q) := by rfl
lemma fgAncZ_def (q : TorusSite Lx Ly) : fgAncZ q = pauliZOp (fgAncIdx q) := by rfl
/-- Bare plaquette operator $B_q$ embedded into `fullGaugedSpace Lx Ly`. -/
def fgBarePlaquette (q : TorusSite Lx Ly) : fullGaugedSpace Lx Ly →ₗ[ℂ] fullGaugedSpace Lx Ly :=
  pauliZProd ((plaquetteCorners q).image fgPhysIdx)
lemma fgBarePlaquette_def (q : TorusSite Lx Ly) :
    fgBarePlaquette q = pauliZProd ((plaquetteCorners q).image fgPhysIdx) := by rfl
/-- Four ancilla sites $\{q, q-\hat x, q-\hat y, q-\hat x-\hat y\}$ in Gauss operator $G_q$. -/
def gaussAncCorners (q : TorusSite Lx Ly) : Finset (TorusSite Lx Ly) :=
  {q, q - (1, 0), q - (0, 1), q - (1, 1)}
omit [NeZero Lx] [NeZero Ly] in
lemma gaussAncCorners_def (q : TorusSite Lx Ly) :
    gaussAncCorners q = {q, q - (1, 0), q - (0, 1), q - (1, 1)} := by rfl
omit [NeZero Lx] [NeZero Ly] in
lemma mem_plaquetteCorners_iff_mem_gaussAncCorners {p q : TorusSite Lx Ly} :
    p ∈ plaquetteCorners q ↔ q ∈ gaussAncCorners p := by
  rw [mem_plaquetteCorners, gaussAncCorners_def]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp [Prod.ext_iff]
private lemma zmod_one_ne_zero {n : ℕ} (hn : 2 ≤ n) : (1 : ZMod n) ≠ 0 := fun h ↦ by
  have hv := congr_arg ZMod.val h; have : NeZero n := ⟨by omega⟩
  rw [ZMod.val_one'' (by omega), ZMod.val_zero] at hv; omega

end ImplicitFG

/-- Full-gauged Xu–Moore Hamiltonian $H'_{L_x L_y}$
(Eq. `eqn:xu_moore_full_gauging_hamiltonian`). -/
noncomputable def fullGaugedHam (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (g : ℝ) :
    fullGaugedSpace Lx Ly →ₗ[ℂ] fullGaugedSpace Lx Ly :=
  - ∑ q : TorusSite Lx Ly, ((g⁻¹ : ℂ) • (fgBarePlaquette q * fgAncX q) + (g : ℂ) • fgX q)
lemma fullGaugedHam_def (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (g : ℝ) : fullGaugedHam Lx Ly g =
    - ∑ q : TorusSite Lx Ly, ((g⁻¹ : ℂ) • (fgBarePlaquette q * fgAncX q) + (g : ℂ) • fgX q) := by
  rfl

section ImplicitFG2

variable {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]

/-- Local Gauss-law generator $G_q = X_q \sigma^z_q \sigma^z_{q-\hat x} \sigma^z_{q-\hat y}
\sigma^z_{q-\hat x-\hat y}$ (Eq. `eqn:gauge_symmetries`). -/
def fullGaussOp (q : TorusSite Lx Ly) : fullGaugedSpace Lx Ly →ₗ[ℂ] fullGaugedSpace Lx Ly :=
  fgX q * fgAncZ q * fgAncZ (q - (1, 0)) * fgAncZ (q - (0, 1)) * fgAncZ (q - (1, 1))
lemma fullGaussOp_def (q : TorusSite Lx Ly) : fullGaussOp q =
    fgX q * fgAncZ q * fgAncZ (q - (1, 0)) * fgAncZ (q - (0, 1)) * fgAncZ (q - (1, 1)) := by rfl
lemma fullGaussOp_eq_mul_pauliZProd (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (q : TorusSite Lx Ly) :
    fullGaussOp q = fgX q * pauliZProd ((gaussAncCorners q).image fgAncIdx) := by
  have hx1 := zmod_one_ne_zero hLx; have hy1 := zmod_one_ne_zero hLy
  rw [fullGaussOp_def, gaussAncCorners_def, Finset.image_insert, Finset.image_insert,
    Finset.image_insert, Finset.image_singleton, pauliZProd_four_distinct]
  · simp only [fgAncZ_def, mul_assoc]
  all_goals (intro h; rw [fgAncIdx_inj] at h; first
    | exact hx1 (by simpa [sub_eq_self] using congrArg Prod.fst h.symm)
    | exact hx1 (by simpa [sub_eq_self] using congrArg Prod.fst h)
    | exact hy1 (by simpa [sub_eq_self] using congrArg Prod.snd h.symm))
lemma fullGaussOp_mul_self (q : TorusSite Lx Ly) : fullGaussOp q * fullGaussOp q = 1 := by
  rw [fullGaussOp_def, fgX_def, fgAncZ_def]; exact pauliX_fourZ_mul_self _ _ _ _ _
    (fgAncIdx_ne_fgPhysIdx _ _) (fgAncIdx_ne_fgPhysIdx _ _)
    (fgAncIdx_ne_fgPhysIdx _ _) (fgAncIdx_ne_fgPhysIdx _ _)
lemma fullGaussOp_comm_fullGaussOp (q₁ q₂ : TorusSite Lx Ly) :
    Commute (fullGaussOp q₁) (fullGaussOp q₂) := by
  rw [fullGaussOp_def, fullGaussOp_def, fgX_def, fgAncZ_def]
  exact pauliX_fourZ_comm _ _ _ _ _ _ _ _ _ _ (fgAncIdx_ne_fgPhysIdx _ _)
    (fgAncIdx_ne_fgPhysIdx _ _) (fgAncIdx_ne_fgPhysIdx _ _) (fgAncIdx_ne_fgPhysIdx _ _)
    (fgAncIdx_ne_fgPhysIdx _ _) (fgAncIdx_ne_fgPhysIdx _ _) (fgAncIdx_ne_fgPhysIdx _ _)
    (fgAncIdx_ne_fgPhysIdx _ _)
/-- Gauge-invariant dressed $\tilde X_{\bar q} = B_q \sigma^x_q$
(Eq. `eqn:new_paulis_full_gauging_xm`). -/
def fgTildeX (q : TorusSite Lx Ly) : fullGaugedSpace Lx Ly →ₗ[ℂ] fullGaugedSpace Lx Ly :=
  fgBarePlaquette q * fgAncX q
/-- Gauge-invariant dressed $\tilde Z_{\bar q} = \sigma^z_q$
(Eq. `eqn:new_paulis_full_gauging_xm`). -/
def fgTildeZ (q : TorusSite Lx Ly) : fullGaugedSpace Lx Ly →ₗ[ℂ] fullGaugedSpace Lx Ly := fgAncZ q
lemma fgTildeX_def (q : TorusSite Lx Ly) : fgTildeX q = fgBarePlaquette q * fgAncX q := by rfl
lemma fgTildeZ_def (q : TorusSite Lx Ly) : fgTildeZ q = fgAncZ q := by rfl
private lemma fgTildeX_eq_pauliWord (q : TorusSite Lx Ly) :
    fgTildeX q = pauliXProd {fgAncIdx q} * pauliZProd ((plaquetteCorners q).image fgPhysIdx) := by
  rw [fgTildeX_def, fgBarePlaquette_def, fgAncX_def, ← pauliXProd_singleton]
  exact pauliZProd_mul_pauliXProd_of_disjoint
    (singleton_inter_image_empty fun _ _ ↦ fgPhysIdx_ne_fgAncIdx _ _)
lemma fgTildeX_mul_self (q : TorusSite Lx Ly) : fgTildeX q * fgTildeX q = 1 := by
  rw [fgTildeX_eq_pauliWord]; exact pauliWord_mul_self_of_disjoint
    (Finset.disjoint_iff_inter_eq_empty.mpr
      (singleton_inter_image_empty fun _ _ ↦ fgPhysIdx_ne_fgAncIdx _ _))
lemma fgTildeZ_mul_self (q : TorusSite Lx Ly) : fgTildeZ q * fgTildeZ q = 1 := by
  rw [fgTildeZ_def, fgAncZ_def, ← pauliZProd_singleton, pauliZProd_mul_self]
lemma fgTildeX_comm_fgTildeX (q₁ q₂ : TorusSite Lx Ly) : Commute (fgTildeX q₁) (fgTildeX q₂) := by
  rw [fgTildeX_eq_pauliWord, fgTildeX_eq_pauliWord]; exact commute_disjointPauliWord (by
    rw [singleton_inter_image_empty fun _ _ ↦ fgPhysIdx_ne_fgAncIdx _ _,
      singleton_inter_image_empty fun _ _ ↦ fgPhysIdx_ne_fgAncIdx _ _])
lemma fgTildeZ_comm_fgTildeZ (q₁ q₂ : TorusSite Lx Ly) : Commute (fgTildeZ q₁) (fgTildeZ q₂) := by
  rw [fgTildeZ_def, fgTildeZ_def, fgAncZ_def, fgAncZ_def]
  simp only [Commute, SemiconjBy, Module.End.mul_eq_comp]; exact pauliZOp_comp_pauliZOp_comm _ _
lemma fgTildeX_mul_fgTildeZ_same (q : TorusSite Lx Ly) :
    fgTildeX q * fgTildeZ q = -(fgTildeZ q * fgTildeX q) := by
  rw [fgTildeX_eq_pauliWord, fgTildeZ_def, fgAncZ_def]
  exact pauliXSingleton_mul_pauliZProd_anticomm _ _
lemma fgTildeX_comm_fgTildeZ_of_ne {q₁ q₂ : TorusSite Lx Ly} (hne : q₁ ≠ q₂) :
    Commute (fgTildeX q₁) (fgTildeZ q₂) := by
  rw [fgTildeX_eq_pauliWord, fgTildeZ_def, fgAncZ_def, ← pauliZProd_singleton,
    ← one_mul (pauliZProd {fgAncIdx q₂}), ← pauliXProd_empty]
  exact commute_disjointPauliWord (by
    simp [show ({fgAncIdx q₁} : Finset _) ∩ {fgAncIdx q₂} = ∅ by ext k; simp [hne]])
lemma fgTildeZ_comm_fullGaussOp (q p : TorusSite Lx Ly) :
    Commute (fgTildeZ q) (fullGaussOp p) := by
  rw [fgTildeZ_def, fullGaussOp_def, fgX_def, fgAncZ_def]
  exact pauliZ_comm_pauliX_fourZ _ _ _ _ _ _ (fgAncIdx_ne_fgPhysIdx _ _)
lemma fgTildeX_comm_fullGaussOp (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (q p : TorusSite Lx Ly) :
    Commute (fgTildeX q) (fullGaussOp p) := by
  rw [fgTildeX_eq_pauliWord, fullGaussOp_eq_mul_pauliZProd hLx hLy, fgX_def, ← pauliXProd_singleton]
  refine commute_disjointPauliWord ?_
  rw [singleton_inter_image_of_injOn (Finset.mem_univ q) (Finset.subset_univ _)
      (fgAncIdx_injective Lx Ly).injOn,
    singleton_inter_image_of_injOn (Finset.mem_univ p) (Finset.subset_univ _)
      (fgPhysIdx_injective Lx Ly).injOn]
  by_cases hp : p ∈ plaquetteCorners q
  · simp [hp, mem_plaquetteCorners_iff_mem_gaussAncCorners.mp hp]
  · simp [hp, mt mem_plaquetteCorners_iff_mem_gaussAncCorners.mpr hp]
lemma fullGaussOp_comm_fullGaugedHam (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (p : TorusSite Lx Ly)
    (g : ℝ) : Commute (fullGaussOp p) (fullGaugedHam Lx Ly g) := by
  rw [fullGaugedHam_def]; refine Commute.neg_right ?_
  rw [Commute, SemiconjBy, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ ↦ (Commute.add_right (Commute.smul_right
    (fgTildeX_comm_fullGaussOp hLx hLy q p).symm _) (Commute.smul_right (by
      rw [fullGaussOp_def, fgX_def, fgAncZ_def]; exact pauliX_comm_pauliX_fourZ _ _ _ _ _ _
        (fgAncIdx_ne_fgPhysIdx _ _) (fgAncIdx_ne_fgPhysIdx _ _)
        (fgAncIdx_ne_fgPhysIdx _ _) (fgAncIdx_ne_fgPhysIdx _ _)) _)).eq

end ImplicitFG2

/-- Gauge-sector projector $\widehat P_G = \prod_q \frac{1 + G_q}{2}$ onto $G_q = +1$. -/
noncomputable def projFullGauss (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    fullGaugedSpace Lx Ly →ₗ[ℂ] fullGaugedSpace Lx Ly :=
  Finset.univ.noncommProd (fun q : TorusSite Lx Ly ↦ (1 / 2 : ℂ) • (1 + fullGaussOp q))
    (fun q₁ _ q₂ _ _ ↦ commute_half_one_add (fullGaussOp_comm_fullGaussOp q₁ q₂))
lemma projFullGauss_def (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] : projFullGauss Lx Ly =
    Finset.univ.noncommProd (fun q : TorusSite Lx Ly ↦ (1 / 2 : ℂ) • (1 + fullGaussOp q))
      (fun q₁ _ q₂ _ _ ↦ commute_half_one_add (fullGaussOp_comm_fullGaussOp q₁ q₂)) := by rfl

section ImplicitFG3

variable {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]

lemma fullGaussOp_mul_projFullGauss (q : TorusSite Lx Ly) :
    fullGaussOp q * projFullGauss Lx Ly = projFullGauss Lx Ly :=
  mul_noncommProd_half_one_add Finset.univ fullGaussOp fullGaussOp_mul_self _ (Finset.mem_univ q)
/-- **Gauge-Reduced Hilbert-Space Dimension** (SM III.A, L3239):
$\dim(\mathrm{range}(\widehat P_G)) = 2^{L_x L_y}$. -/
theorem finrank_range_projFullGauss (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) :
    Module.finrank ℂ (LinearMap.range (projFullGauss Lx Ly)) = 2 ^ (Lx * Ly) := by
  have hcomm : (↑(Finset.univ : Finset (TorusSite Lx Ly)) : Set (TorusSite Lx Ly)).Pairwise
      (Function.onFun Commute (fun q ↦ (1 / 2 : ℂ) •
        (1 + pauliXOp (fgPhysIdx q) * pauliZProd ((gaussAncCorners q).image fgAncIdx)))) :=
    fun q₁ _ q₂ _ _ ↦ commute_half_one_add (by
      rw [← fgX_def, ← fullGaussOp_eq_mul_pauliZProd hLx hLy q₁,
        ← fgX_def, ← fullGaussOp_eq_mul_pauliZProd hLx hLy q₂]
      exact fullGaussOp_comm_fullGaussOp q₁ q₂)
  have heq : projFullGauss Lx Ly = Finset.univ.noncommProd
      (fun q ↦ (1 / 2 : ℂ) • (1 + pauliXOp (fgPhysIdx q) *
        pauliZProd ((gaussAncCorners q).image fgAncIdx))) hcomm := by
    rw [projFullGauss_def]; exact Finset.noncommProd_congr rfl (fun q _ ↦ by
      rw [← fgX_def, ← fullGaussOp_eq_mul_pauliZProd hLx hLy q]) _
  rw [heq, finrank_range_gaussProj Finset.univ fgPhysIdx
    (fun q ↦ (gaussAncCorners q).image fgAncIdx) (fgPhysIdx_injective Lx Ly).injOn
    (fun v _ u _ h ↦ by
      rcases Finset.mem_image.mp h with ⟨p, _, hp⟩; exact fgPhysIdx_ne_fgAncIdx v p hp.symm)
    hcomm]; simp [ZMod.card]
/-- Gauss-law substitution $X_q = \tilde Z_q \tilde Z_{q-\hat x} \tilde Z_{q-\hat y}
\tilde Z_{q-\hat x-\hat y}$ inside $G_q = +1$ (Eq. `eqn:gauss_law_p2`). -/
lemma fgX_mul_projFullGauss (q : TorusSite Lx Ly) : fgX q * projFullGauss Lx Ly =
    (fgTildeZ q * fgTildeZ (q - (1, 0)) * fgTildeZ (q - (0, 1)) * fgTildeZ (q - (1, 1))) *
      projFullGauss Lx Ly := by
  have hZs : (fgTildeZ q * fgTildeZ (q - (1, 0)) * fgTildeZ (q - (0, 1)) * fgTildeZ (q - (1, 1)))
      * fullGaussOp q = fgX q := by
    rw [fgTildeZ_def, fullGaussOp_def, fgX_def, fgAncZ_def]
    exact fourZ_mul_pauliX_fourZ _ _ _ _ _ (fgAncIdx_ne_fgPhysIdx _ _) (fgAncIdx_ne_fgPhysIdx _ _)
      (fgAncIdx_ne_fgPhysIdx _ _) (fgAncIdx_ne_fgPhysIdx _ _)
  have hG := congr_arg ((fgTildeZ q * fgTildeZ (q - (1, 0)) * fgTildeZ (q - (0, 1)) *
    fgTildeZ (q - (1, 1))) * ·) (fullGaussOp_mul_projFullGauss q)
  rwa [← mul_assoc, hZs] at hG

end ImplicitFG3

/-- Dual full-gauged Xu–Moore Hamiltonian on `fullGaugedSpace Lx Ly`
(Eq. `eqn:full_gauged_hamitonian_xm_p1` with $k = g^{-1}$). -/
noncomputable def dualFullGaugedHam (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (k : ℝ) :
    fullGaugedSpace Lx Ly →ₗ[ℂ] fullGaugedSpace Lx Ly :=
  ∑ q : TorusSite Lx Ly, ((k⁻¹ : ℂ) • (fgTildeZ q * fgTildeZ (q - (1, 0)) *
    fgTildeZ (q - (0, 1)) * fgTildeZ (q - (1, 1))) + (k : ℂ) • fgTildeX q)
lemma dualFullGaugedHam_def (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (k : ℝ) :
    dualFullGaugedHam Lx Ly k = ∑ q : TorusSite Lx Ly, ((k⁻¹ : ℂ) • (fgTildeZ q *
      fgTildeZ (q - (1, 0)) * fgTildeZ (q - (0, 1)) * fgTildeZ (q - (1, 1))) +
      (k : ℂ) • fgTildeX q) := by rfl
/-- Projected duality equivalence in the $G_q = +1$ gauge sector
(Eq. `eqn:full_gauged_hamitonian_xm_p1`). -/
theorem fullGaugedHam_mul_projFullGauss {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (g : ℝ) :
    fullGaugedHam Lx Ly g * projFullGauss Lx Ly =
      -(dualFullGaugedHam Lx Ly g⁻¹) * projFullGauss Lx Ly := by
  rw [fullGaugedHam_def, dualFullGaugedHam_def, neg_mul, neg_mul, Finset.sum_mul, Finset.sum_mul]
  congr 1; refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
    fgX_mul_projFullGauss,
    add_comm ((g⁻¹ : ℂ) • (fgBarePlaquette q * fgAncX q * projFullGauss Lx Ly))]
  simp only [Complex.ofReal_inv, inv_inv, fgTildeX_def]

end FullGaugingTorus


end Papers.arxiv_2512_21436
