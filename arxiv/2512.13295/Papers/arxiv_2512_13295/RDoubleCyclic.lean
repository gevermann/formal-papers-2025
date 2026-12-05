module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Divya Acharya, Prasanna Poojary, Vadiraja
   Bhatta G. R, "Reversible and Reversible-Complement Double Cyclic Codes over F4+vF4 and its
   Application to DNA Codes", arXiv:2512.13295v1, https://arxiv.org/abs/2512.13295v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13295.F4DoubleCyclic

/-!
# Double Cyclic Codes over F₄ + vF₄ and Orthogonal Idempotent Decomposition

Formalization of Section 4 of Acharya, Poojary, and Bhatta G. R on double cyclic
codes of block lengths `(m, n)` over the 16-element ring `F4v = F₄ + vF₄` (`v² = v`):

1. `F4v`-double linear codes `RDoubleLinearCode m n`, simultaneous cyclic shifts `rDoubleShift`,
   `F4v`-double cyclic codes `IsRDoubleCyclicCode`, canonical projections `rDoubleFstCode` and
   `rDoubleSndCode`, separability `IsSeparableRDoubleCode`, and the `F4v`-linear polynomial-pair
   isomorphism `rDoubleCodewordPolyEquiv`.
2. Orthogonal idempotent direct-sum decomposition `C = (1 + v) C₁ ⊕ v C₂` (`idempotentCombine`,
   `fstIdempotentCode`, `sndIdempotentCode`, `idempotentCombine_decompose`,
   `idempotentCombine_injective`, and `natCard_idempotentCombine`) decomposing every `F4v`-double
   linear code uniquely into a pair of `F4`-double linear codes.
3. Characterization of `F4v`-double cyclicity via `F4`-double cyclicity of the component codes
   `C₁` and `C₂` (`isRDoubleCyclicCode_idempotentCombine_iff`).
4. Explicit generator-pair presentation for `(1 + v) C₁ ⊕ v C₂` (`idempotentCombine_ofPolys`)
   and the general structure theorem for `F4v`-double cyclic codes
   (`exists_generators_of_isRDoubleCyclicCode`).

## Main declarations

* `Papers.arxiv_2512_13295.RDoubleLinearCode`,
  `Papers.arxiv_2512_13295.IsRDoubleCyclicCode`,
  `Papers.arxiv_2512_13295.rDoubleShift`,
  `Papers.arxiv_2512_13295.rDoubleFstCode`,
  `Papers.arxiv_2512_13295.rDoubleSndCode`,
  `Papers.arxiv_2512_13295.isCyclicCode_rDoubleFstCode`,
  `Papers.arxiv_2512_13295.isCyclicCode_rDoubleSndCode`,
  `Papers.arxiv_2512_13295.IsSeparableRDoubleCode`,
  `Papers.arxiv_2512_13295.RDoublePolyQuot`,
  `Papers.arxiv_2512_13295.rDoubleCodewordPolyEquiv`,
  `Papers.arxiv_2512_13295.rDoubleCyclicCodeOfPolys`.
* `Papers.arxiv_2512_13295.embedF4Double`,
  `Papers.arxiv_2512_13295.idempotentCombine`,
  `Papers.arxiv_2512_13295.idempotentCombine_def`,
  `Papers.arxiv_2512_13295.fstIdempotentCode`,
  `Papers.arxiv_2512_13295.sndIdempotentCode`,
  `Papers.arxiv_2512_13295.idempotentCombine_decompose`,
  `Papers.arxiv_2512_13295.idempotentCombine_injective`,
  `Papers.arxiv_2512_13295.existsUnique_idempotentCombine`,
  `Papers.arxiv_2512_13295.natCard_idempotentCombine`.
* `Papers.arxiv_2512_13295.isRDoubleCyclicCode_idempotentCombine_iff`,
  `Papers.arxiv_2512_13295.liftF4Poly`,
  `Papers.arxiv_2512_13295.idempotentCombine_ofPolys`,
  `Papers.arxiv_2512_13295.exists_generators_of_isRDoubleCyclicCode`.

## Source correspondence

* `DNA_Codes.tex`:
  `\label{Sec4}`, `\label{thm6}`.
-/

public section

namespace Papers.arxiv_2512_13295

open CodingTheory Finset Polynomial TauCeti
open scoped Papers.arxiv_2512_13295

/-! ### `F4v`-double cyclic codes, projections, and polynomial-pair module -/

/-- An `F4v`-double linear code of block lengths `(m, n)` is an `F4v`-submodule of
`(Fin m → F4v) × (Fin n → F4v)`. -/
abbrev RDoubleLinearCode (m n : ℕ) : Type :=
  DoubleLinearCode F4v m n

/-- An `F4v`-double linear code `C` of length `(m, n)` is an `F4v`-double cyclic code if it is
invariant under the simultaneous right cyclic shift on the first `m` and last `n` coordinates. -/
abbrev IsRDoubleCyclicCode {m n : ℕ} (C : RDoubleLinearCode m n) : Prop :=
  IsDoubleCyclicCode C

/-- The `i`-th simultaneous cyclic shift (`i : ℤ`) of a codeword in
`(Fin m → F4v) × (Fin n → F4v)`. -/
@[expose] noncomputable def rDoubleShift {m n : ℕ} (i : ℤ) (w : (Fin m → F4v) × (Fin n → F4v)) :
    (Fin m → F4v) × (Fin n → F4v) :=
  doubleShiftInt F4v m n i w

/-- Defining equation for `rDoubleShift`. -/
theorem rDoubleShift_def {m n : ℕ} (i : ℤ) (w : (Fin m → F4v) × (Fin n → F4v)) :
    rDoubleShift i w = doubleShiftInt F4v m n i w := (rfl)

/-- Canonical projection of an `F4v`-double linear code onto its first `m` coordinates. -/
@[expose] noncomputable def rDoubleFstCode {m n : ℕ} (C : RDoubleLinearCode m n) :
    LinearCode F4v (Fin m) :=
  doubleFstCode C

/-- Defining equation for `rDoubleFstCode`. -/
theorem rDoubleFstCode_def {m n : ℕ} (C : RDoubleLinearCode m n) :
    rDoubleFstCode C = doubleFstCode C := (rfl)

/-- Canonical projection of an `F4v`-double linear code onto its last `n` coordinates. -/
@[expose] noncomputable def rDoubleSndCode {m n : ℕ} (C : RDoubleLinearCode m n) :
    LinearCode F4v (Fin n) :=
  doubleSndCode C

/-- Defining equation for `rDoubleSndCode`. -/
theorem rDoubleSndCode_def {m n : ℕ} (C : RDoubleLinearCode m n) :
    rDoubleSndCode C = doubleSndCode C := (rfl)

/-- The canonical projection `rDoubleFstCode C` of an `F4v`-double cyclic code `C` is a cyclic code
of length `m` over `F4v`. -/
theorem isCyclicCode_rDoubleFstCode {m n : ℕ} {C : RDoubleLinearCode m n}
    (hC : IsRDoubleCyclicCode C) : IsCyclicCode (rDoubleFstCode C) :=
  hC.isCyclicCode_doubleFstCode

/-- The canonical projection `rDoubleSndCode C` of an `F4v`-double cyclic code `C` is a cyclic code
of length `n` over `F4v`. -/
theorem isCyclicCode_rDoubleSndCode {m n : ℕ} {C : RDoubleLinearCode m n}
    (hC : IsRDoubleCyclicCode C) : IsCyclicCode (rDoubleSndCode C) :=
  hC.isCyclicCode_doubleSndCode

/-- An `F4v`-double linear code `C` is separable if it equals the direct product of its canonical
projections `rDoubleFstCode C` and `rDoubleSndCode C`. -/
abbrev IsSeparableRDoubleCode {m n : ℕ} (C : RDoubleLinearCode m n) : Prop :=
  IsSeparableDoubleCode C

/-- The polynomial-pair quotient `F4v[X]`-module
`(F4v[X] / ⟨X ^ m - 1⟩) × (F4v[X] / ⟨X ^ n - 1⟩)`. -/
abbrev RDoublePolyQuot (m n : ℕ) : Type :=
  DoublePolyQuot F4v m n

/-- The `F4v`-linear isomorphism identifying `(Fin m → F4v) × (Fin n → F4v)` with
`RDoublePolyQuot m n`. -/
@[expose] noncomputable def rDoubleCodewordPolyEquiv (m n : ℕ) [NeZero m] [NeZero n] :
    ((Fin m → F4v) × (Fin n → F4v)) ≃ₗ[F4v] RDoublePolyQuot m n :=
  doubleCodewordPolyEquiv F4v m n

/-- Defining equation for `rDoubleCodewordPolyEquiv`. -/
theorem rDoubleCodewordPolyEquiv_def (m n : ℕ) [NeZero m] [NeZero n] :
    rDoubleCodewordPolyEquiv m n = doubleCodewordPolyEquiv F4v m n := (rfl)

/-- The `F4v`-double cyclic code `⟨(B(X) | 0), (L(X) | A(X))⟩` of length `(m, n)` generated by
polynomial pairs `(B | 0)` and `(L | A)` over `F4v`. -/
@[expose] noncomputable def rDoubleCyclicCodeOfPolys (m n : ℕ) [NeZero m] [NeZero n]
    (B L A : F4v[X]) : RDoubleLinearCode m n :=
  doubleCyclicCodeOfPolys m n B L A

/-- Defining equation for `rDoubleCyclicCodeOfPolys`. -/
theorem rDoubleCyclicCodeOfPolys_def (m n : ℕ) [NeZero m] [NeZero n] (B L A : F4v[X]) :
    rDoubleCyclicCodeOfPolys m n B L A = doubleCyclicCodeOfPolys m n B L A := (rfl)

/-- Every generator-pair code `rDoubleCyclicCodeOfPolys m n B L A` is an `F4v`-double cyclic
code. -/
theorem isRDoubleCyclicCode_rDoubleCyclicCodeOfPolys (m n : ℕ) [NeZero m] [NeZero n]
    (B L A : F4v[X]) :
    IsRDoubleCyclicCode (rDoubleCyclicCodeOfPolys m n B L A) :=
  isDoubleCyclicCode_doubleCyclicCodeOfPolys m n B L A

/-! ### Orthogonal idempotent decomposition `C = (1 + v) C₁ ⊕ v C₂` -/

private noncomputable def projFstHom : F4v →+* F4 :=
  (RingHom.snd F4 F4).comp grayEquiv.toRingHom

private noncomputable def projSndHom : F4v →+* F4 :=
  (RingHom.fst F4 F4).comp grayEquiv.toRingHom

private lemma projFstHom_algebraMap (x : F4) : projFstHom (algebraMap F4 F4v x) = x := by
  change (grayEquiv (algebraMap F4 F4v x)).2 = x
  rw [AlgEquiv.commutes]
  rfl

private lemma projSndHom_algebraMap (x : F4) : projSndHom (algebraMap F4 F4v x) = x := by
  change (grayEquiv (algebraMap F4 F4v x)).1 = x
  rw [AlgEquiv.commutes]
  rfl

private lemma projFstHom_one_add_vElem : projFstHom (1 + vElem) = 1 := by
  simp [projFstHom, grayEquiv_one_add_vElem]

private lemma projFstHom_vElem : projFstHom vElem = 0 := by
  simp [projFstHom]

private lemma projSndHom_one_add_vElem : projSndHom (1 + vElem) = 0 := by
  simp [projSndHom, grayEquiv_one_add_vElem]

private lemma projSndHom_vElem : projSndHom vElem = 1 := by
  simp [projSndHom]

private lemma decomp_projHom (r : F4v) :
    (1 + vElem) * algebraMap F4 F4v (projFstHom r) +
      vElem * algebraMap F4 F4v (projSndHom r) = r := by
  have h := (idempotent_decomp r).symm
  rw [constCoord_def] at h
  exact h

private lemma mul_one_add_vElem (r : F4v) (x : F4) :
    r * ((1 + vElem) * algebraMap F4 F4v x) =
      (1 + vElem) * algebraMap F4 F4v (constCoord r * x) := by
  conv_lhs => rw [← mkF4v_constCoord_vCoord r, mkF4v_def]
  rw [map_mul]
  calc (algebraMap F4 F4v (constCoord r) + algebraMap F4 F4v (vCoord r) * vElem) *
          ((1 + vElem) * algebraMap F4 F4v x)
      = (1 + vElem) * (algebraMap F4 F4v (constCoord r) * algebraMap F4 F4v x) +
          algebraMap F4 F4v (vCoord r) * algebraMap F4 F4v x * (vElem * (1 + vElem)) := by ring
    _ = (1 + vElem) * (algebraMap F4 F4v (constCoord r) * algebraMap F4 F4v x) := by
          rw [vElem_mul_one_add_vElem, mul_zero, add_zero]

private lemma mul_vElem (r : F4v) (x : F4) :
    r * (vElem * algebraMap F4 F4v x) =
      vElem * algebraMap F4 F4v ((constCoord r + vCoord r) * x) := by
  conv_lhs => rw [← mkF4v_constCoord_vCoord r, mkF4v_def]
  calc (algebraMap F4 F4v (constCoord r) + algebraMap F4 F4v (vCoord r) * vElem) *
          (vElem * algebraMap F4 F4v x)
      = vElem * (algebraMap F4 F4v (constCoord r) * algebraMap F4 F4v x) +
          vElem ^ 2 * (algebraMap F4 F4v (vCoord r) * algebraMap F4 F4v x) := by ring
    _ = vElem * (algebraMap F4 F4v (constCoord r) * algebraMap F4 F4v x +
          algebraMap F4 F4v (vCoord r) * algebraMap F4 F4v x) := by
          rw [vElem_sq]; ring
    _ = vElem * algebraMap F4 F4v ((constCoord r + vCoord r) * x) := by
          rw [map_mul, map_add]; ring

private lemma smul_idempotent_coord (r : F4v) (a b : F4) :
    (r * (1 + vElem)) * algebraMap F4 F4v a + (r * vElem) * algebraMap F4 F4v b =
      (1 + vElem) * algebraMap F4 F4v (constCoord r * a) +
        vElem * algebraMap F4 F4v ((constCoord r + vCoord r) * b) := by
  rw [mul_assoc, mul_one_add_vElem, mul_assoc, mul_vElem]

/-- Coordinatewise `F4`-linear embedding
`(Fin m → F4) × (Fin n → F4) →ₗ[F4] (Fin m → F4v) × (Fin n → F4v)`. -/
@[expose] noncomputable def embedF4Double (m n : ℕ) :
    ((Fin m → F4) × (Fin n → F4)) →ₗ[F4] ((Fin m → F4v) × (Fin n → F4v)) where
  toFun u := (fun i ↦ algebraMap F4 F4v (u.1 i), fun j ↦ algebraMap F4 F4v (u.2 j))
  map_add' u₁ u₂ := Prod.ext (funext fun _ ↦ map_add _ _ _) (funext fun _ ↦ map_add _ _ _)
  map_smul' c u := Prod.ext
    (funext fun _ ↦ by simp [Algebra.smul_def])
    (funext fun _ ↦ by simp [Algebra.smul_def])

/-- Defining equation for `embedF4Double`. -/
theorem embedF4Double_def (m n : ℕ) (u : (Fin m → F4) × (Fin n → F4)) :
    embedF4Double m n u = (fun i ↦ algebraMap F4 F4v (u.1 i), fun j ↦ algebraMap F4 F4v (u.2 j)) :=
  (rfl)

@[simp, grind =]
theorem embedF4Double_fst (m n : ℕ) (u : (Fin m → F4) × (Fin n → F4)) (i : Fin m) :
    (embedF4Double m n u).1 i = algebraMap F4 F4v (u.1 i) := (rfl)

@[simp, grind =]
theorem embedF4Double_snd (m n : ℕ) (u : (Fin m → F4) × (Fin n → F4)) (j : Fin n) :
    (embedF4Double m n u).2 j = algebraMap F4 F4v (u.2 j) := (rfl)

private lemma idempotent_double_unique {m n : ℕ} {u₁ u₂ v₁ v₂ : (Fin m → F4) × (Fin n → F4)} :
    (1 + vElem) • embedF4Double m n u₁ + vElem • embedF4Double m n u₂ =
      (1 + vElem) • embedF4Double m n v₁ + vElem • embedF4Double m n v₂ ↔
      u₁ = v₁ ∧ u₂ = v₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
  have hf : ∀ i : Fin m, u₁.1 i = v₁.1 i ∧ u₂.1 i = v₂.1 i := fun i ↦
    idempotent_decomp_unique.mp (congrFun (congrArg Prod.fst h) i)
  have hs : ∀ j : Fin n, u₁.2 j = v₁.2 j ∧ u₂.2 j = v₂.2 j := fun j ↦
    idempotent_decomp_unique.mp (congrFun (congrArg Prod.snd h) j)
  exact ⟨Prod.ext (funext fun i ↦ (hf i).1) (funext fun j ↦ (hs j).1),
    Prod.ext (funext fun i ↦ (hf i).2) (funext fun j ↦ (hs j).2)⟩

/-- The `F4v`-double linear code `(1 + v) C₁ ⊕ v C₂` formed from two `F4`-double linear codes
`C₁` and `C₂` of block lengths `(m, n)`. -/
@[expose] noncomputable def idempotentCombine {m n : ℕ} (C₁ C₂ : F4DoubleLinearCode m n) :
    RDoubleLinearCode m n where
  carrier := {w | ∃ u₁ ∈ C₁, ∃ u₂ ∈ C₂,
    w = (1 + vElem) • embedF4Double m n u₁ + vElem • embedF4Double m n u₂}
  zero_mem' := ⟨0, C₁.zero_mem, 0, C₂.zero_mem, by simp⟩
  add_mem' := by
    rintro _ _ ⟨u₁, hu₁, u₂, hu₂, rfl⟩ ⟨v₁, hv₁, v₂, hv₂, rfl⟩
    refine ⟨u₁ + v₁, C₁.add_mem hu₁ hv₁, u₂ + v₂, C₂.add_mem hu₂ hv₂, ?_⟩
    rw [map_add, map_add, smul_add, smul_add]
    abel
  smul_mem' := by
    rintro r _ ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    refine ⟨constCoord r • u₁, C₁.smul_mem (constCoord r) hu₁,
      (constCoord r + vCoord r) • u₂, C₂.smul_mem (constCoord r + vCoord r) hu₂, ?_⟩
    rw [smul_add, smul_smul, smul_smul]
    refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
    · exact smul_idempotent_coord r (u₁.1 i) (u₂.1 i)
    · exact smul_idempotent_coord r (u₁.2 j) (u₂.2 j)

/-- Membership characterization for `idempotentCombine C₁ C₂ = (1 + v) C₁ ⊕ v C₂`. -/
theorem mem_idempotentCombine_iff {m n : ℕ} {C₁ C₂ : F4DoubleLinearCode m n}
    {w : (Fin m → F4v) × (Fin n → F4v)} :
    w ∈ idempotentCombine C₁ C₂ ↔ ∃ u₁ ∈ C₁, ∃ u₂ ∈ C₂,
      w = (1 + vElem) • embedF4Double m n u₁ + vElem • embedF4Double m n u₂ := Iff.rfl

/-- Defining equation for the underlying set of `idempotentCombine C₁ C₂ = (1 + v) C₁ ⊕ v C₂`. -/
theorem idempotentCombine_def {m n : ℕ} (C₁ C₂ : F4DoubleLinearCode m n) :
    (idempotentCombine C₁ C₂ : Set ((Fin m → F4v) × (Fin n → F4v))) =
      {w | ∃ u₁ ∈ C₁, ∃ u₂ ∈ C₂,
        w = (1 + vElem) • embedF4Double m n u₁ + vElem • embedF4Double m n u₂} := (rfl)

/-- First `F4`-component code `C₁ = {u ∈ F4^m × F4^n | (1 + v) u ∈ C}` of an `F4v`-double linear
code `C`. -/
@[expose] noncomputable def fstIdempotentCode {m n : ℕ} (C : RDoubleLinearCode m n) :
    F4DoubleLinearCode m n where
  carrier := {u | (1 + vElem) • embedF4Double m n u ∈ C}
  zero_mem' := by simp [C.zero_mem]
  add_mem' := fun {u₁ u₂} hu₁ hu₂ ↦ by
    change (1 + vElem) • embedF4Double m n (u₁ + u₂) ∈ C
    rw [map_add, smul_add]
    exact C.add_mem hu₁ hu₂
  smul_mem' := fun c {u} hu ↦ by
    change (1 + vElem) • embedF4Double m n (c • u) ∈ C
    have hsmul : (1 + vElem) • embedF4Double m n (c • u) =
        algebraMap F4 F4v c • ((1 + vElem) • embedF4Double m n u) := by
      rw [map_smul, smul_comm, algebraMap_smul]
    rw [hsmul]
    exact C.smul_mem _ hu

/-- Second `F4`-component code `C₂ = {u ∈ F4^m × F4^n | v u ∈ C}` of an `F4v`-double linear
code `C`. -/
@[expose] noncomputable def sndIdempotentCode {m n : ℕ} (C : RDoubleLinearCode m n) :
    F4DoubleLinearCode m n where
  carrier := {u | vElem • embedF4Double m n u ∈ C}
  zero_mem' := by simp [C.zero_mem]
  add_mem' := fun {u₁ u₂} hu₁ hu₂ ↦ by
    change vElem • embedF4Double m n (u₁ + u₂) ∈ C
    rw [map_add, smul_add]
    exact C.add_mem hu₁ hu₂
  smul_mem' := fun c {u} hu ↦ by
    change vElem • embedF4Double m n (c • u) ∈ C
    have hsmul : vElem • embedF4Double m n (c • u) =
        algebraMap F4 F4v c • (vElem • embedF4Double m n u) := by
      rw [map_smul, smul_comm, algebraMap_smul]
    rw [hsmul]
    exact C.smul_mem _ hu

@[simp]
theorem mem_fstIdempotentCode_iff {m n : ℕ} {C : RDoubleLinearCode m n}
    {u : (Fin m → F4) × (Fin n → F4)} :
    u ∈ fstIdempotentCode C ↔ (1 + vElem) • embedF4Double m n u ∈ C := Iff.rfl

@[simp]
theorem mem_sndIdempotentCode_iff {m n : ℕ} {C : RDoubleLinearCode m n}
    {u : (Fin m → F4) × (Fin n → F4)} :
    u ∈ sndIdempotentCode C ↔ vElem • embedF4Double m n u ∈ C := Iff.rfl

/-- Every `F4v`-double linear code `C` decomposes as
`(1 + v) (fstIdempotentCode C) ⊕ v (sndIdempotentCode C)`. -/
theorem idempotentCombine_decompose {m n : ℕ} (C : RDoubleLinearCode m n) :
    idempotentCombine (fstIdempotentCode C) (sndIdempotentCode C) = C := by
  ext w
  rw [mem_idempotentCombine_iff]
  refine ⟨?_, fun hw ↦ ?_⟩
  · rintro ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    exact C.add_mem hu₁ hu₂
  · let u₁ : (Fin m → F4) × (Fin n → F4) :=
      (fun i ↦ projFstHom (w.1 i), fun j ↦ projFstHom (w.2 j))
    let u₂ : (Fin m → F4) × (Fin n → F4) :=
      (fun i ↦ projSndHom (w.1 i), fun j ↦ projSndHom (w.2 j))
    have hw_eq : w = (1 + vElem) • embedF4Double m n u₁ + vElem • embedF4Double m n u₂ := by
      refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
      · exact (decomp_projHom (w.1 i)).symm
      · exact (decomp_projHom (w.2 j)).symm
    have hu₁ : u₁ ∈ fstIdempotentCode C := by
      rw [mem_fstIdempotentCode_iff]
      have h1w : (1 + vElem) • w = (1 + vElem) • embedF4Double m n u₁ := by
        conv_lhs => rw [hw_eq]
        rw [smul_add, smul_smul, smul_smul, ← sq, one_add_vElem_sq, one_add_vElem_mul_vElem,
          zero_smul, add_zero]
      rw [← h1w]
      exact C.smul_mem (1 + vElem) hw
    have hu₂ : u₂ ∈ sndIdempotentCode C := by
      rw [mem_sndIdempotentCode_iff]
      have hvw : vElem • w = vElem • embedF4Double m n u₂ := by
        conv_lhs => rw [hw_eq]
        rw [smul_add, smul_smul, smul_smul, vElem_mul_one_add_vElem, ← sq, vElem_sq, zero_smul,
          zero_add]
      rw [← hvw]
      exact C.smul_mem vElem hw
    exact ⟨u₁, hu₁, u₂, hu₂, hw_eq⟩

/-- Uniqueness of the orthogonal idempotent decomposition `(1 + v) C₁ ⊕ v C₂`. -/
theorem idempotentCombine_injective {m n : ℕ} {C₁ C₂ D₁ D₂ : F4DoubleLinearCode m n} :
    idempotentCombine C₁ C₂ = idempotentCombine D₁ D₂ ↔ C₁ = D₁ ∧ C₂ = D₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
  · ext u
    have hmem : (1 + vElem) • embedF4Double m n u ∈ idempotentCombine C₁ C₂ ↔
        (1 + vElem) • embedF4Double m n u ∈ idempotentCombine D₁ D₂ := by rw [h]
    simp only [mem_idempotentCombine_iff] at hmem
    refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
    · obtain ⟨v₁, hv₁, v₂, _, heq⟩ :=
        hmem.mp ⟨u, hu, 0, C₂.zero_mem, by simp⟩
      have h0 : (1 + vElem) • embedF4Double m n u + vElem • embedF4Double m n 0 =
          (1 + vElem) • embedF4Double m n v₁ + vElem • embedF4Double m n v₂ := by
        simpa using heq
      exact (idempotent_double_unique.mp h0).1 ▸ hv₁
    · obtain ⟨v₁, hv₁, v₂, _, heq⟩ :=
        hmem.mpr ⟨u, hu, 0, D₂.zero_mem, by simp⟩
      have h0 : (1 + vElem) • embedF4Double m n u + vElem • embedF4Double m n 0 =
          (1 + vElem) • embedF4Double m n v₁ + vElem • embedF4Double m n v₂ := by
        simpa using heq
      exact (idempotent_double_unique.mp h0).1 ▸ hv₁
  · ext u
    have hmem : vElem • embedF4Double m n u ∈ idempotentCombine C₁ C₂ ↔
        vElem • embedF4Double m n u ∈ idempotentCombine D₁ D₂ := by rw [h]
    simp only [mem_idempotentCombine_iff] at hmem
    refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
    · obtain ⟨v₁, _, v₂, hv₂, heq⟩ :=
        hmem.mp ⟨0, C₁.zero_mem, u, hu, by simp⟩
      have h0 : (1 + vElem) • embedF4Double m n 0 + vElem • embedF4Double m n u =
          (1 + vElem) • embedF4Double m n v₁ + vElem • embedF4Double m n v₂ := by
        simpa using heq
      exact (idempotent_double_unique.mp h0).2 ▸ hv₂
    · obtain ⟨v₁, _, v₂, hv₂, heq⟩ :=
        hmem.mpr ⟨0, D₁.zero_mem, u, hu, by simp⟩
      have h0 : (1 + vElem) • embedF4Double m n 0 + vElem • embedF4Double m n u =
          (1 + vElem) • embedF4Double m n v₁ + vElem • embedF4Double m n v₂ := by
        simpa using heq
      exact (idempotent_double_unique.mp h0).2 ▸ hv₂

/-- Existence and uniqueness of the orthogonal idempotent decomposition
`C = (1 + v) C₁ ⊕ v C₂`. -/
theorem existsUnique_idempotentCombine {m n : ℕ} (C : RDoubleLinearCode m n) :
    ∃! p : F4DoubleLinearCode m n × F4DoubleLinearCode m n,
      idempotentCombine p.1 p.2 = C :=
  ⟨(fstIdempotentCode C, sndIdempotentCode C), idempotentCombine_decompose C, fun p hp ↦ by
    have h := idempotentCombine_injective.mp (hp.trans (idempotentCombine_decompose C).symm)
    exact Prod.ext h.1 h.2⟩

/-- Cardinality of `(1 + v) C₁ ⊕ v C₂` equals `Nat.card C₁ * Nat.card C₂`. -/
theorem natCard_idempotentCombine {m n : ℕ} (C₁ C₂ : F4DoubleLinearCode m n) :
    Nat.card (idempotentCombine C₁ C₂) = Nat.card C₁ * Nat.card C₂ := by
  let e : (C₁ × C₂) ≃ idempotentCombine C₁ C₂ :=
    { toFun := fun p ↦ ⟨(1 + vElem) • embedF4Double m n p.1.1 + vElem • embedF4Double m n p.2.1,
        mem_idempotentCombine_iff.mpr ⟨p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩⟩
      invFun := fun w ↦
        let h := mem_idempotentCombine_iff.mp w.2
        ⟨⟨h.choose, h.choose_spec.1⟩, ⟨h.choose_spec.2.choose, h.choose_spec.2.choose_spec.1⟩⟩
      left_inv := fun ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩ ↦ by
        let w : idempotentCombine C₁ C₂ :=
          ⟨(1 + vElem) • embedF4Double m n u₁ + vElem • embedF4Double m n u₂,
            mem_idempotentCombine_iff.mpr ⟨u₁, hu₁, u₂, hu₂, rfl⟩⟩
        have h := mem_idempotentCombine_iff.mp w.2
        obtain ⟨h1, h2⟩ := idempotent_double_unique.mp h.choose_spec.2.choose_spec.2.symm
        exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
      right_inv := fun w ↦ by
        have h := mem_idempotentCombine_iff.mp w.2
        exact Subtype.ext h.choose_spec.2.choose_spec.2.symm }
  rw [← Nat.card_congr e, Nat.card_prod]

/-! ### Double cyclicity and generator-pair structure over `F4v` -/

private lemma doubleCyclicShift_embedF4Double {m n : ℕ} (u : (Fin m → F4) × (Fin n → F4)) :
    doubleCyclicShift F4v m n (embedF4Double m n u) =
      embedF4Double m n (doubleCyclicShift F4 m n u) := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
  · simp [doubleCyclicShift_apply, cyclicShift_apply, embedF4Double_fst]
  · simp [doubleCyclicShift_apply, cyclicShift_apply, embedF4Double_snd]

/-- **Componentwise double-cyclicity theorem**: an `F4v`-double linear code
`C = (1 + v) C₁ ⊕ v C₂` is an `F4v`-double cyclic code if and only if both `C₁` and `C₂` are
`F4`-double cyclic codes. -/
theorem isRDoubleCyclicCode_idempotentCombine_iff {m n : ℕ}
    {C₁ C₂ : F4DoubleLinearCode m n} :
    IsRDoubleCyclicCode (idempotentCombine C₁ C₂) ↔
      IsF4DoubleCyclicCode C₁ ∧ IsF4DoubleCyclicCode C₂ := by
  refine ⟨fun hC ↦ ⟨fun u₁ hu₁ ↦ ?_, fun u₂ hu₂ ↦ ?_⟩, fun ⟨h₁, h₂⟩ w hw ↦ ?_⟩
  · have hmem : (1 + vElem) • embedF4Double m n u₁ ∈ idempotentCombine C₁ C₂ :=
      mem_idempotentCombine_iff.mpr ⟨u₁, hu₁, 0, C₂.zero_mem, by simp⟩
    obtain ⟨v₁, hv₁, v₂, _, heq⟩ := mem_idempotentCombine_iff.mp (hC _ hmem)
    rw [map_smul, doubleCyclicShift_embedF4Double] at heq
    have h0 : (1 + vElem) • embedF4Double m n (doubleCyclicShift F4 m n u₁) +
        vElem • embedF4Double m n 0 =
        (1 + vElem) • embedF4Double m n v₁ + vElem • embedF4Double m n v₂ := by
      simpa using heq
    exact (idempotent_double_unique.mp h0).1 ▸ hv₁
  · have hmem : vElem • embedF4Double m n u₂ ∈ idempotentCombine C₁ C₂ :=
      mem_idempotentCombine_iff.mpr ⟨0, C₁.zero_mem, u₂, hu₂, by simp⟩
    obtain ⟨v₁, _, v₂, hv₂, heq⟩ := mem_idempotentCombine_iff.mp (hC _ hmem)
    rw [map_smul, doubleCyclicShift_embedF4Double] at heq
    have h0 : (1 + vElem) • embedF4Double m n 0 +
        vElem • embedF4Double m n (doubleCyclicShift F4 m n u₂) =
        (1 + vElem) • embedF4Double m n v₁ + vElem • embedF4Double m n v₂ := by
      simpa using heq
    exact (idempotent_double_unique.mp h0).2 ▸ hv₂
  · obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := mem_idempotentCombine_iff.mp hw
    refine mem_idempotentCombine_iff.mpr
      ⟨doubleCyclicShift F4 m n u₁, h₁ u₁ hu₁, doubleCyclicShift F4 m n u₂, h₂ u₂ hu₂, ?_⟩
    rw [map_add, map_smul, map_smul, doubleCyclicShift_embedF4Double,
      doubleCyclicShift_embedF4Double]

/-- Canonical ring homomorphism lifting polynomials in `F4[X]` to `F4v[X]`. -/
@[expose] noncomputable def liftF4Poly : F4[X] →+* F4v[X] :=
  Polynomial.mapRingHom (algebraMap F4 F4v)

/-- Defining equation for `liftF4Poly`. -/
theorem liftF4Poly_def : liftF4Poly = Polynomial.mapRingHom (algebraMap F4 F4v) := (rfl)

private noncomputable def polyProjFst : F4v[X] →+* F4[X] :=
  Polynomial.mapRingHom projFstHom

private noncomputable def polyProjSnd : F4v[X] →+* F4[X] :=
  Polynomial.mapRingHom projSndHom

private lemma polyProjFst_liftF4Poly (p : F4[X]) : polyProjFst (liftF4Poly p) = p := by
  ext k
  simp only [polyProjFst, liftF4Poly, Polynomial.coe_mapRingHom, coeff_map]
  exact projFstHom_algebraMap _

private lemma polyProjSnd_liftF4Poly (p : F4[X]) : polyProjSnd (liftF4Poly p) = p := by
  ext k
  simp only [polyProjSnd, liftF4Poly, Polynomial.coe_mapRingHom, coeff_map]
  exact projSndHom_algebraMap _

private lemma polyProjFst_X_pow_sub_one (s : ℕ) :
    polyProjFst (X ^ s - 1 : F4v[X]) = (X ^ s - 1 : F4[X]) := by
  simp [polyProjFst]

private lemma polyProjSnd_X_pow_sub_one (s : ℕ) :
    polyProjSnd (X ^ s - 1 : F4v[X]) = (X ^ s - 1 : F4[X]) := by
  simp [polyProjSnd]

private lemma poly_decomp_proj (P : F4v[X]) :
    C (1 + vElem) * liftF4Poly (polyProjFst P) + C vElem * liftF4Poly (polyProjSnd P) = P := by
  ext k
  simp only [coeff_add, coeff_C_mul, liftF4Poly, polyProjFst, polyProjSnd,
    Polynomial.coe_mapRingHom, coeff_map]
  exact decomp_projHom (P.coeff k)

private lemma polyProjFst_C (r : F4v) : polyProjFst (C r) = C (projFstHom r) :=
  Polynomial.map_C projFstHom

private lemma polyProjSnd_C (r : F4v) : polyProjSnd (C r) = C (projSndHom r) :=
  Polynomial.map_C projSndHom

private lemma polyProjFst_combine (p₁ p₂ : F4[X]) :
    polyProjFst (C (1 + vElem) * liftF4Poly p₁ + C vElem * liftF4Poly p₂) = p₁ := by
  rw [map_add, map_mul, map_mul, polyProjFst_C, polyProjFst_C, projFstHom_one_add_vElem,
    projFstHom_vElem, map_one, map_zero, polyProjFst_liftF4Poly, polyProjFst_liftF4Poly,
    one_mul, zero_mul, add_zero]

private lemma polyProjSnd_combine (p₁ p₂ : F4[X]) :
    polyProjSnd (C (1 + vElem) * liftF4Poly p₁ + C vElem * liftF4Poly p₂) = p₂ := by
  rw [map_add, map_mul, map_mul, polyProjSnd_C, polyProjSnd_C, projSndHom_one_add_vElem,
    projSndHom_vElem, map_one, map_zero, polyProjSnd_liftF4Poly, polyProjSnd_liftF4Poly,
    zero_mul, one_mul, zero_add]

private lemma dvd_f4v_iff_polyProj {F G : F4v[X]} :
    F ∣ G ↔ polyProjFst F ∣ polyProjFst G ∧ polyProjSnd F ∣ polyProjSnd G := by
  refine ⟨fun ⟨Q, hQ⟩ ↦ ⟨⟨polyProjFst Q, by rw [hQ, map_mul]⟩,
      ⟨polyProjSnd Q, by rw [hQ, map_mul]⟩⟩,
    fun ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩ ↦ ⟨C (1 + vElem) * liftF4Poly q₁ + C vElem * liftF4Poly q₂, ?_⟩⟩
  conv_lhs => rw [← poly_decomp_proj G]
  conv_rhs => rw [← poly_decomp_proj F]
  rw [hq₁, hq₂, map_mul, map_mul]
  have he1 : (C (1 + vElem) : F4v[X]) ^ 2 = C (1 + vElem) := by
    calc (C (1 + vElem) : F4v[X]) ^ 2 = C (1 + vElem) * C (1 + vElem) := sq _
      _ = C ((1 + vElem) * (1 + vElem)) := (map_mul C _ _).symm
      _ = C ((1 + vElem) ^ 2) := congrArg C (sq (1 + vElem)).symm
      _ = C (1 + vElem) := congrArg C one_add_vElem_sq
  have he2 : (C vElem : F4v[X]) ^ 2 = C vElem := by
    calc (C vElem : F4v[X]) ^ 2 = C vElem * C vElem := sq _
      _ = C (vElem * vElem) := (map_mul C _ _).symm
      _ = C (vElem ^ 2) := congrArg C (sq vElem).symm
      _ = C vElem := congrArg C vElem_sq
  have horth : (C (1 + vElem) : F4v[X]) * C vElem = 0 := by
    rw [← map_mul, one_add_vElem_mul_vElem, map_zero]
  calc C (1 + vElem) * (liftF4Poly (polyProjFst F) * liftF4Poly q₁) +
          C vElem * (liftF4Poly (polyProjSnd F) * liftF4Poly q₂)
      = C (1 + vElem) ^ 2 * (liftF4Poly (polyProjFst F) * liftF4Poly q₁) +
          (C (1 + vElem) * C vElem) * (liftF4Poly (polyProjFst F) * liftF4Poly q₂ +
            liftF4Poly (polyProjSnd F) * liftF4Poly q₁) +
          C vElem ^ 2 * (liftF4Poly (polyProjSnd F) * liftF4Poly q₂) := by
          rw [he1, he2, horth]; ring
    _ = (C (1 + vElem) * liftF4Poly (polyProjFst F) + C vElem * liftF4Poly (polyProjSnd F)) *
          (C (1 + vElem) * liftF4Poly q₁ + C vElem * liftF4Poly q₂) := by ring

private lemma polyProjFst_codewordToPoly {s : ℕ} (v : Fin s → F4v) :
    polyProjFst (codewordToPoly v) = codewordToPoly (fun i ↦ projFstHom (v i)) := by
  ext k
  by_cases hk : k < s
  · rw [polyProjFst, Polynomial.coe_mapRingHom, coeff_map,
      show k = ((⟨k, hk⟩ : Fin s) : ℕ) from rfl, coeff_codewordToPoly, coeff_codewordToPoly]
  · rw [polyProjFst, Polynomial.coe_mapRingHom, coeff_map,
      coeff_codewordToPoly_of_ge _ (Nat.not_lt.mp hk),
      coeff_codewordToPoly_of_ge _ (Nat.not_lt.mp hk), map_zero]

private lemma polyProjSnd_codewordToPoly {s : ℕ} (v : Fin s → F4v) :
    polyProjSnd (codewordToPoly v) = codewordToPoly (fun i ↦ projSndHom (v i)) := by
  ext k
  by_cases hk : k < s
  · rw [polyProjSnd, Polynomial.coe_mapRingHom, coeff_map,
      show k = ((⟨k, hk⟩ : Fin s) : ℕ) from rfl, coeff_codewordToPoly, coeff_codewordToPoly]
  · rw [polyProjSnd, Polynomial.coe_mapRingHom, coeff_map,
      coeff_codewordToPoly_of_ge _ (Nat.not_lt.mp hk),
      coeff_codewordToPoly_of_ge _ (Nat.not_lt.mp hk), map_zero]

private lemma projFstHom_combine (a b : F4) :
    projFstHom ((1 + vElem) * algebraMap F4 F4v a + vElem * algebraMap F4 F4v b) = a := by
  rw [map_add, map_mul, map_mul, projFstHom_one_add_vElem, projFstHom_vElem,
    projFstHom_algebraMap, projFstHom_algebraMap]
  ring

private lemma projSndHom_combine (a b : F4) :
    projSndHom ((1 + vElem) * algebraMap F4 F4v a + vElem * algebraMap F4 F4v b) = b := by
  rw [map_add, map_mul, map_mul, projSndHom_one_add_vElem, projSndHom_vElem,
    projSndHom_algebraMap, projSndHom_algebraMap]
  ring

private lemma polyProjFst_linear_combine (p₁ p₂ b₁ b₂ q₁ q₂ l₁ l₂ : F4[X]) :
    polyProjFst
      ((C (1 + vElem) * liftF4Poly p₁ + C vElem * liftF4Poly p₂) *
          (C (1 + vElem) * liftF4Poly b₁ + C vElem * liftF4Poly b₂) +
        (C (1 + vElem) * liftF4Poly q₁ + C vElem * liftF4Poly q₂) *
          (C (1 + vElem) * liftF4Poly l₁ + C vElem * liftF4Poly l₂)) =
      p₁ * b₁ + q₁ * l₁ := by
  rw [map_add, map_mul, map_mul, polyProjFst_combine, polyProjFst_combine,
    polyProjFst_combine, polyProjFst_combine]

private lemma polyProjSnd_linear_combine (p₁ p₂ b₁ b₂ q₁ q₂ l₁ l₂ : F4[X]) :
    polyProjSnd
      ((C (1 + vElem) * liftF4Poly p₁ + C vElem * liftF4Poly p₂) *
          (C (1 + vElem) * liftF4Poly b₁ + C vElem * liftF4Poly b₂) +
        (C (1 + vElem) * liftF4Poly q₁ + C vElem * liftF4Poly q₂) *
          (C (1 + vElem) * liftF4Poly l₁ + C vElem * liftF4Poly l₂)) =
      p₂ * b₂ + q₂ * l₂ := by
  rw [map_add, map_mul, map_mul, polyProjSnd_combine, polyProjSnd_combine,
    polyProjSnd_combine, polyProjSnd_combine]

private lemma polyProjFst_mul_combine (q₁ q₂ a₁ a₂ : F4[X]) :
    polyProjFst
      ((C (1 + vElem) * liftF4Poly q₁ + C vElem * liftF4Poly q₂) *
        (C (1 + vElem) * liftF4Poly a₁ + C vElem * liftF4Poly a₂)) = q₁ * a₁ := by
  rw [map_mul, polyProjFst_combine, polyProjFst_combine]

private lemma polyProjSnd_mul_combine (q₁ q₂ a₁ a₂ : F4[X]) :
    polyProjSnd
      ((C (1 + vElem) * liftF4Poly q₁ + C vElem * liftF4Poly q₂) *
        (C (1 + vElem) * liftF4Poly a₁ + C vElem * liftF4Poly a₂)) = q₂ * a₂ := by
  rw [map_mul, polyProjSnd_combine, polyProjSnd_combine]

/-- **Generator-pair presentation for `(1 + v) C₁ ⊕ v C₂`**: if
`C₁ = f4DoubleCyclicCodeOfPolys m n b₁ l₁ a₁` and `C₂ = f4DoubleCyclicCodeOfPolys m n b₂ l₂ a₂`,
then `(1 + v) C₁ ⊕ v C₂` is generated by
`((1 + v) b₁ + v b₂ | 0)` and `((1 + v) l₁ + v l₂ | (1 + v) a₁ + v a₂)`. -/
theorem idempotentCombine_ofPolys {m n : ℕ} [NeZero m] [NeZero n]
    (b₁ l₁ a₁ b₂ l₂ a₂ : F4[X]) :
    idempotentCombine (f4DoubleCyclicCodeOfPolys m n b₁ l₁ a₁)
        (f4DoubleCyclicCodeOfPolys m n b₂ l₂ a₂) =
      rDoubleCyclicCodeOfPolys m n
        (C (1 + vElem) * liftF4Poly b₁ + C vElem * liftF4Poly b₂)
        (C (1 + vElem) * liftF4Poly l₁ + C vElem * liftF4Poly l₂)
        (C (1 + vElem) * liftF4Poly a₁ + C vElem * liftF4Poly a₂) := by
  ext w
  rw [rDoubleCyclicCodeOfPolys_def, mem_doubleCyclicCodeOfPolys_iff]
  refine ⟨fun hw ↦ ?_, fun ⟨P, Q, hPQ⟩ ↦ ?_⟩
  · obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := mem_idempotentCombine_iff.mp hw
    rw [f4DoubleCyclicCodeOfPolys_def] at hu₁ hu₂
    obtain ⟨p₁, q₁, hpq₁⟩ := mem_doubleCyclicCodeOfPolys_iff.mp hu₁
    obtain ⟨p₂, q₂, hpq₂⟩ := mem_doubleCyclicCodeOfPolys_iff.mp hu₂
    rw [doubleCodewordPolyEquiv_apply, mkDoublePolyQuot_eq_iff] at hpq₁ hpq₂
    refine ⟨C (1 + vElem) * liftF4Poly p₁ + C vElem * liftF4Poly p₂,
      C (1 + vElem) * liftF4Poly q₁ + C vElem * liftF4Poly q₂, ?_⟩
    rw [doubleCodewordPolyEquiv_apply, mkDoublePolyQuot_eq_iff, dvd_f4v_iff_polyProj,
      dvd_f4v_iff_polyProj]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [polyProjFst_X_pow_sub_one, map_sub, polyProjFst_codewordToPoly,
        polyProjFst_linear_combine]
      have heq : (fun i ↦ projFstHom (((1 + vElem) • embedF4Double m n u₁ +
          vElem • embedF4Double m n u₂).1 i)) = u₁.1 :=
        funext fun i ↦ projFstHom_combine (u₁.1 i) (u₂.1 i)
      rw [heq]
      exact hpq₁.1
    · rw [polyProjSnd_X_pow_sub_one, map_sub, polyProjSnd_codewordToPoly,
        polyProjSnd_linear_combine]
      have heq : (fun i ↦ projSndHom (((1 + vElem) • embedF4Double m n u₁ +
          vElem • embedF4Double m n u₂).1 i)) = u₂.1 :=
        funext fun i ↦ projSndHom_combine (u₁.1 i) (u₂.1 i)
      rw [heq]
      exact hpq₂.1
    · rw [polyProjFst_X_pow_sub_one, map_sub, polyProjFst_codewordToPoly,
        polyProjFst_mul_combine]
      have heq : (fun j ↦ projFstHom (((1 + vElem) • embedF4Double m n u₁ +
          vElem • embedF4Double m n u₂).2 j)) = u₁.2 :=
        funext fun j ↦ projFstHom_combine (u₁.2 j) (u₂.2 j)
      rw [heq]
      exact hpq₁.2
    · rw [polyProjSnd_X_pow_sub_one, map_sub, polyProjSnd_codewordToPoly,
        polyProjSnd_mul_combine]
      have heq : (fun j ↦ projSndHom (((1 + vElem) • embedF4Double m n u₁ +
          vElem • embedF4Double m n u₂).2 j)) = u₂.2 :=
        funext fun j ↦ projSndHom_combine (u₁.2 j) (u₂.2 j)
      rw [heq]
      exact hpq₂.2
  · rw [doubleCodewordPolyEquiv_apply, mkDoublePolyQuot_eq_iff, dvd_f4v_iff_polyProj,
      dvd_f4v_iff_polyProj] at hPQ
    let u₁ : (Fin m → F4) × (Fin n → F4) :=
      (fun i ↦ projFstHom (w.1 i), fun j ↦ projFstHom (w.2 j))
    let u₂ : (Fin m → F4) × (Fin n → F4) :=
      (fun i ↦ projSndHom (w.1 i), fun j ↦ projSndHom (w.2 j))
    have hu₁ : u₁ ∈ f4DoubleCyclicCodeOfPolys m n b₁ l₁ a₁ := by
      rw [f4DoubleCyclicCodeOfPolys_def, mem_doubleCyclicCodeOfPolys_iff]
      refine ⟨polyProjFst P, polyProjFst Q, ?_⟩
      rw [doubleCodewordPolyEquiv_apply, mkDoublePolyQuot_eq_iff]
      refine ⟨?_, ?_⟩
      · have h1 := hPQ.1.1
        rw [polyProjFst_X_pow_sub_one, map_sub, polyProjFst_codewordToPoly, map_add, map_mul,
          map_mul, polyProjFst_combine, polyProjFst_combine] at h1
        exact h1
      · have h2 := hPQ.2.1
        rw [polyProjFst_X_pow_sub_one, map_sub, polyProjFst_codewordToPoly, map_mul,
          polyProjFst_combine] at h2
        exact h2
    have hu₂ : u₂ ∈ f4DoubleCyclicCodeOfPolys m n b₂ l₂ a₂ := by
      rw [f4DoubleCyclicCodeOfPolys_def, mem_doubleCyclicCodeOfPolys_iff]
      refine ⟨polyProjSnd P, polyProjSnd Q, ?_⟩
      rw [doubleCodewordPolyEquiv_apply, mkDoublePolyQuot_eq_iff]
      refine ⟨?_, ?_⟩
      · have h1 := hPQ.1.2
        rw [polyProjSnd_X_pow_sub_one, map_sub, polyProjSnd_codewordToPoly, map_add, map_mul,
          map_mul, polyProjSnd_combine, polyProjSnd_combine] at h1
        exact h1
      · have h2 := hPQ.2.2
        rw [polyProjSnd_X_pow_sub_one, map_sub, polyProjSnd_codewordToPoly, map_mul,
          polyProjSnd_combine] at h2
        exact h2
    refine mem_idempotentCombine_iff.mpr ⟨u₁, hu₁, u₂, hu₂, ?_⟩
    refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
    · exact (decomp_projHom (w.1 i)).symm
    · exact (decomp_projHom (w.2 j)).symm

/-- **Structure theorem for `F4v`-double cyclic codes**: every `F4v`-double cyclic code `C` of
positive block lengths `(m, n)` is generated by
`((1 + v) b₁ + v b₂ | 0)` and `((1 + v) l₁ + v l₂ | (1 + v) a₁ + v a₂)` for monic polynomials
`b₁, b₂ ∣ X ^ m - 1` and `a₁, a₂ ∣ X ^ n - 1` and polynomials `l₁, l₂ : F4[X]` with
`lᵢ.degree < bᵢ.degree` and `bᵢ ∣ lᵢ * ((X ^ n - 1) / aᵢ)` (`i = 1, 2`). -/
theorem exists_generators_of_isRDoubleCyclicCode {m n : ℕ} [NeZero m] [NeZero n]
    {C : RDoubleLinearCode m n} (hC : IsRDoubleCyclicCode C) :
    ∃ b₁ l₁ a₁ b₂ l₂ a₂ : F4[X],
      b₁.Monic ∧ a₁.Monic ∧ b₁ ∣ X ^ m - 1 ∧ a₁ ∣ X ^ n - 1 ∧
      l₁.degree < b₁.degree ∧ b₁ ∣ l₁ * ((X ^ n - 1) / a₁) ∧
      b₂.Monic ∧ a₂.Monic ∧ b₂ ∣ X ^ m - 1 ∧ a₂ ∣ X ^ n - 1 ∧
      l₂.degree < b₂.degree ∧ b₂ ∣ l₂ * ((X ^ n - 1) / a₂) ∧
      C = rDoubleCyclicCodeOfPolys m n
        (Polynomial.C (1 + vElem) * liftF4Poly b₁ + Polynomial.C vElem * liftF4Poly b₂)
        (Polynomial.C (1 + vElem) * liftF4Poly l₁ + Polynomial.C vElem * liftF4Poly l₂)
        (Polynomial.C (1 + vElem) * liftF4Poly a₁ + Polynomial.C vElem * liftF4Poly a₂) := by
  have hdecomp : C = idempotentCombine (fstIdempotentCode C) (sndIdempotentCode C) :=
    (idempotentCombine_decompose C).symm
  have hcyc : IsF4DoubleCyclicCode (fstIdempotentCode C) ∧
      IsF4DoubleCyclicCode (sndIdempotentCode C) :=
    isRDoubleCyclicCode_idempotentCombine_iff.mp (hdecomp ▸ hC)
  obtain ⟨b₁, l₁, a₁, hb₁_mon, ha₁_mon, hb₁_dvd, ha₁_dvd, hC₁, hdeg₁, hdiv₁⟩ :=
    exists_generators_of_isF4DoubleCyclicCode hcyc.1
  obtain ⟨b₂, l₂, a₂, hb₂_mon, ha₂_mon, hb₂_dvd, ha₂_dvd, hC₂, hdeg₂, hdiv₂⟩ :=
    exists_generators_of_isF4DoubleCyclicCode hcyc.2
  refine ⟨b₁, l₁, a₁, b₂, l₂, a₂, hb₁_mon, ha₁_mon, hb₁_dvd, ha₁_dvd, hdeg₁, hdiv₁,
    hb₂_mon, ha₂_mon, hb₂_dvd, ha₂_dvd, hdeg₂, hdiv₂, ?_⟩
  rw [hdecomp, hC₁, hC₂, idempotentCombine_ofPolys]

end Papers.arxiv_2512_13295
