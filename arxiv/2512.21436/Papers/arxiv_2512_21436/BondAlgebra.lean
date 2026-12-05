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

public import Papers.arxiv_2512_21436.SubsystemSymmetry
public import TauCeti.Analysis.VonNeumannAlgebra.Adjoin
public import PaperLib.Analysis.VonNeumannAlgebra.FiniteDimensional

/-!
# Bond Algebras and Extended Bond-Algebra Automorphisms on the Torus

Formalizes the naive bond-algebra non-invertibility contradiction (`eq.auto`) and the minimally
gauged extended bond-algebra consistency identities (`eqn:def_gen_enlarged_bond_algebra_xu_moore`,
`eqn:consistency_check_1_xm_bond_algebra_automorphism`, `eqn:extended_xu_moore_duality`) of
`arXiv:2512.21436v1`.
-/

public section

open QuantumInformation

namespace Papers.arxiv_2512_21436

section NaiveBondAlgebraContradiction

section NaiveBondHelpers

variable {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]

private lemma isSymmetric_pauliXProd {n : ℕ} (s : Finset (Fin n)) :
    (pauliXProd s).IsSymmetric := fun ψ φ ↦ by
  simp only [PiLp.inner_apply, RCLike.inner_apply, pauliXProd_apply]
  exact Finset.sum_equiv (flipSet_involutive s).toPerm (fun _ ↦ by simp) fun _ _ ↦ by simp

private lemma star_pauliXProd {n : ℕ} (s : Finset (Fin n)) :
    star (pauliXProd s) = pauliXProd s := by
  rw [LinearMap.star_eq_adjoint, (isSymmetric_pauliXProd s).adjoint_eq]

private lemma star_pauliZProd {n : ℕ} (s : Finset (Fin n)) :
    star (pauliZProd s) = pauliZProd s := by
  rw [LinearMap.star_eq_adjoint, pauliZProd_def, (isSymmetric_diagBasisOp _).adjoint_eq]

private lemma star_physX (q : TorusSite Lx Ly) : star (physX q) = physX q := by
  rw [physX_def, ← pauliXProd_singleton, star_pauliXProd]

private lemma star_barePlaquette (q : TorusSite Lx Ly) :
    star (barePlaquette q) = barePlaquette q := by
  rw [barePlaquette_def, star_pauliZProd]

private lemma star_etaRow (j : ZMod Ly) : star (etaRow (Lx := Lx) j) = etaRow j := by
  rw [etaRow_def, star_pauliXProd]

private lemma star_etaCol (i : ZMod Lx) : star (etaCol (Ly := Ly) i) = etaCol i := by
  rw [etaCol_def, star_pauliXProd]

lemma physX_comm (q₁ q₂ : TorusSite Lx Ly) : Commute (physX q₁) (physX q₂) := by
  rw [physX_def, physX_def]; exact pauliXOp_commute _ _

lemma barePlaquette_comm (q₁ q₂ : TorusSite Lx Ly) :
    Commute (barePlaquette q₁) (barePlaquette q₂) := by
  rw [Commute, SemiconjBy, barePlaquette_def, barePlaquette_def, pauliZProd_comm]

lemma barePlaquette_mul_self (q : TorusSite Lx Ly) :
    barePlaquette q * barePlaquette q = 1 := by
  rw [barePlaquette_def, pauliZProd_mul_self]

end NaiveBondHelpers

/-- Canonical star-algebra equivalence `(E →ₗ[ℂ] E) ≃⋆ₐ[ℂ] (E →L[ℂ] E)` on a
finite-dimensional complex inner product space. -/
noncomputable def endToCLMStarAlgEquiv (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [FiniteDimensional ℂ E] :
    (E →ₗ[ℂ] E) ≃⋆ₐ[ℂ] (E →L[ℂ] E) where
  __ := Module.End.toContinuousLinearMap E
  map_smul' r T := map_smul (Module.End.toContinuousLinearMap E) r T
  map_star' T := by
    rw [LinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint]
    exact LinearMap.adjoint_toContinuousLinearMap T

@[simp]
lemma endToCLMStarAlgEquiv_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [FiniteDimensional ℂ E] (T : E →ₗ[ℂ] E) :
    endToCLMStarAlgEquiv E T = LinearMap.toContinuousLinearMap T := by
  rfl

private lemma starSubalgebra_map_adjoin_toVonNeumannAlgebra {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    (f : (H →ₗ[ℂ] H) →⋆ₐ[ℂ] (H →L[ℂ] H)) (s : Set (H →ₗ[ℂ] H)) :
    @StarSubalgebra.toVonNeumannAlgebraOfFiniteDimensional H _ _ _
        ((StarAlgebra.adjoin ℂ s).map f)
        (FiniteDimensional.of_injective (StarSubalgebra.subtype _).toLinearMap
          Subtype.val_injective) =
      VonNeumannAlgebra.adjoin (f '' s) := by
  let _ : FiniteDimensional ℂ ↥((StarAlgebra.adjoin ℂ s).map f) :=
    FiniteDimensional.of_injective (StarSubalgebra.subtype _).toLinearMap Subtype.val_injective
  apply le_antisymm
  · intro x hx
    rw [StarSubalgebra.mem_toVonNeumannAlgebraOfFiniteDimensional] at hx
    rcases hx with ⟨A, hA, rfl⟩
    change A ∈ (VonNeumannAlgebra.adjoin (f '' s)).toStarSubalgebra.comap f
    refine StarAlgebra.adjoin_le (fun a ha ↦ ?_) hA
    exact VonNeumannAlgebra.subset_adjoin (f '' s) ⟨a, ha, rfl⟩
  · refine VonNeumannAlgebra.adjoin_le_iff.mpr ?_
    rintro _ ⟨a, ha, rfl⟩
    change f a ∈
      (StarSubalgebra.map f (StarAlgebra.adjoin ℂ s)).toVonNeumannAlgebraOfFiniteDimensional
    rw [StarSubalgebra.mem_toVonNeumannAlgebraOfFiniteDimensional]
    exact ⟨a, StarAlgebra.subset_adjoin ℂ s ha, rfl⟩

/-- Generators `{B_q, X_q}` of the naive (physical) Xu–Moore bond algebra (Eq. (2)). -/
def naiveBondGenerators (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    Set (physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly) :=
  Set.range barePlaquette ∪ Set.range physX
lemma naiveBondGenerators_def (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    naiveBondGenerators Lx Ly = Set.range barePlaquette ∪ Set.range physX := by rfl
/-- Naive (physical) Xu–Moore bond `⋆`-subalgebra $\mathcal{A} = \langle B_q, X_q \rangle$. -/
noncomputable def naiveBondAlgebra (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    StarSubalgebra ℂ (physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly) :=
  StarAlgebra.adjoin ℂ (naiveBondGenerators Lx Ly)
lemma naiveBondAlgebra_def (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    naiveBondAlgebra Lx Ly = StarAlgebra.adjoin ℂ (naiveBondGenerators Lx Ly) := by rfl
lemma barePlaquette_mem_naiveBondAlgebra {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (q : TorusSite Lx Ly) :
    barePlaquette q ∈ naiveBondAlgebra Lx Ly :=
  StarAlgebra.subset_adjoin ℂ _ (Or.inl ⟨q, rfl⟩)
lemma physX_mem_naiveBondAlgebra {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (q : TorusSite Lx Ly) :
    physX q ∈ naiveBondAlgebra Lx Ly :=
  StarAlgebra.subset_adjoin ℂ _ (Or.inr ⟨q, rfl⟩)
/-- Naive Xu–Moore bond algebra promoted to a concrete `VonNeumannAlgebra (physSpace Lx Ly)`. -/
noncomputable def naiveBondVNA (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    VonNeumannAlgebra (physSpace Lx Ly) :=
  @StarSubalgebra.toVonNeumannAlgebraOfFiniteDimensional (physSpace Lx Ly) _ _ _
    ((naiveBondAlgebra Lx Ly).map (endToCLMStarAlgEquiv (physSpace Lx Ly)).toStarAlgHom)
    (FiniteDimensional.of_injective (StarSubalgebra.subtype _).toLinearMap Subtype.val_injective)
lemma naiveBondVNA_def (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    naiveBondVNA Lx Ly =
      @StarSubalgebra.toVonNeumannAlgebraOfFiniteDimensional (physSpace Lx Ly) _ _ _
        ((naiveBondAlgebra Lx Ly).map (endToCLMStarAlgEquiv (physSpace Lx Ly)).toStarAlgHom)
        (FiniteDimensional.of_injective (StarSubalgebra.subtype _).toLinearMap
          Subtype.val_injective) := by rfl
lemma mem_naiveBondVNA_iff {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (T : physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly) :
    LinearMap.toContinuousLinearMap T ∈ naiveBondVNA Lx Ly ↔ T ∈ naiveBondAlgebra Lx Ly := by
  let _ : FiniteDimensional ℂ ↥((naiveBondAlgebra Lx Ly).map
      (endToCLMStarAlgEquiv (physSpace Lx Ly)).toStarAlgHom) :=
    FiniteDimensional.of_injective (StarSubalgebra.subtype _).toLinearMap Subtype.val_injective
  rw [naiveBondVNA_def, StarSubalgebra.mem_toVonNeumannAlgebraOfFiniteDimensional]
  refine ⟨fun ⟨A, hA, hAT⟩ ↦ ?_, fun hT ↦ ⟨T, hT, rfl⟩⟩
  exact (endToCLMStarAlgEquiv (physSpace Lx Ly)).injective
    (hAT.trans (endToCLMStarAlgEquiv_apply T).symm) ▸ hA
theorem naiveBondVNA_eq_adjoin (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    naiveBondVNA Lx Ly =
      VonNeumannAlgebra.adjoin (LinearMap.toContinuousLinearMap '' naiveBondGenerators Lx Ly) := by
  rw [naiveBondVNA_def, naiveBondAlgebra_def]
  exact starSubalgebra_map_adjoin_toVonNeumannAlgebra _ _

variable {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]

lemma etaRow_eq_noncommProd (j : ZMod Ly) :
    etaRow (Lx := Lx) j = Finset.univ.noncommProd (fun i : ZMod Lx ↦ physX (i, j))
      (fun _ _ _ _ _ ↦ physX_comm _ _) := by
  rw [etaRow_def, pauliXProd_eq_noncommProd,
    noncommProd_image Finset.univ (fun i : ZMod Lx ↦ bareIdx (i, j))
      (fun a b h ↦ (Prod.ext_iff.mp (bareIdx_inj.mp h)).1) pauliXOp
      (fun a _ b _ _ ↦ pauliXOp_commute a b)]
  exact Finset.noncommProd_congr rfl (fun i _ ↦ (physX_def (i, j)).symm) _
lemma etaCol_eq_noncommProd (i : ZMod Lx) :
    etaCol (Ly := Ly) i = Finset.univ.noncommProd (fun j : ZMod Ly ↦ physX (i, j))
      (fun _ _ _ _ _ ↦ physX_comm _ _) := by
  rw [etaCol_def, pauliXProd_eq_noncommProd,
    noncommProd_image Finset.univ (fun j : ZMod Ly ↦ bareIdx (i, j))
      (fun a b h ↦ (Prod.ext_iff.mp (bareIdx_inj.mp h)).2) pauliXOp
      (fun a _ b _ _ ↦ pauliXOp_commute a b)]
  exact Finset.noncommProd_congr rfl (fun j _ ↦ (physX_def (i, j)).symm) _
lemma etaRow_mem_naiveBondAlgebra (j : ZMod Ly) :
    etaRow (Lx := Lx) j ∈ naiveBondAlgebra Lx Ly := by
  rw [etaRow_eq_noncommProd]
  exact Finset.noncommProd_induction _ _ _ (· ∈ naiveBondAlgebra Lx Ly)
    (fun _ _ ha hb ↦ mul_mem ha hb) (one_mem _)
    (fun i _ ↦ physX_mem_naiveBondAlgebra (Lx := Lx) (Ly := Ly) (i, j))
lemma etaCol_mem_naiveBondAlgebra (i : ZMod Lx) :
    etaCol (Ly := Ly) i ∈ naiveBondAlgebra Lx Ly := by
  rw [etaCol_eq_noncommProd]
  exact Finset.noncommProd_induction _ _ _ (· ∈ naiveBondAlgebra Lx Ly)
    (fun _ _ ha hb ↦ mul_mem ha hb) (one_mem _)
    (fun j _ ↦ physX_mem_naiveBondAlgebra (Lx := Lx) (Ly := Ly) (i, j))

lemma etaRow_comm_naiveBondAlgebra (hLx : 2 ≤ Lx) (j : ZMod Ly) :
    ∀ A ∈ naiveBondAlgebra Lx Ly, Commute (etaRow (Lx := Lx) j) A := by
  intro A hA
  refine StarAlgebra.adjoin_induction ?_ ?_ ?_ ?_ ?_ hA
  · rintro _ (⟨q, rfl⟩ | ⟨q, rfl⟩)
    · exact etaRow_comm_barePlaquette hLx j q
    · exact etaRow_comm_physX j q
  · intro r; exact Algebra.commute_algebraMap_right r (etaRow j)
  · intro _ _ _ _ hx hy; exact hx.add_right hy
  · intro _ _ _ _ hx hy; exact hx.mul_right hy
  · intro _ _ hx
    have hs := congrArg star hx.eq
    simp only [star_mul, star_etaRow] at hs; exact hs.symm

lemma etaCol_comm_naiveBondAlgebra (hLy : 2 ≤ Ly) (i : ZMod Lx) :
    ∀ A ∈ naiveBondAlgebra Lx Ly, Commute (etaCol (Ly := Ly) i) A := by
  intro A hA
  refine StarAlgebra.adjoin_induction ?_ ?_ ?_ ?_ ?_ hA
  · rintro _ (⟨q, rfl⟩ | ⟨q, rfl⟩)
    · exact etaCol_comm_barePlaquette hLy i q
    · exact etaCol_comm_physX i q
  · intro r; exact Algebra.commute_algebraMap_right r (etaCol i)
  · intro _ _ _ _ hx hy; exact hx.add_right hy
  · intro _ _ _ _ hx hy; exact hx.mul_right hy
  · intro _ _ hx
    have hs := congrArg star hx.eq
    simp only [star_mul, star_etaCol] at hs; exact hs.symm

lemma etaRow_ne_one (j : ZMod Ly) : etaRow (Lx := Lx) j ≠ 1 := by
  intro h
  have h1 : pauliXProd (Finset.univ.image (fun i : ZMod Lx ↦ bareIdx (i, j))) *
      pauliZProd (∅ : Finset (Fin (Lx * Ly))) = pauliXProd ∅ * pauliZProd ∅ := by
    simpa [etaRow_def] using h
  have hmem : bareIdx ((0 : ZMod Lx), j) ∈ (∅ : Finset (Fin (Lx * Ly))) := by
    rw [← (pauliWord_inj h1).1]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  simp at hmem

lemma etaCol_ne_one (i : ZMod Lx) : etaCol (Ly := Ly) i ≠ 1 := by
  intro h
  have h1 : pauliXProd (Finset.univ.image (fun j : ZMod Ly ↦ bareIdx (i, j))) *
      pauliZProd (∅ : Finset (Fin (Lx * Ly))) = pauliXProd ∅ * pauliZProd ∅ := by
    simpa [etaCol_def] using h
  have hmem : bareIdx (i, (0 : ZMod Ly)) ∈ (∅ : Finset (Fin (Lx * Ly))) := by
    rw [← (pauliWord_inj h1).1]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  simp at hmem

private lemma noncommProd_barePlaquette_apply {α : Type*} (S : Finset α)
    (f : α → TorusSite Lx Ly)
    (hS : (↑S : Set α).Pairwise (Function.onFun Commute fun a ↦ barePlaquette (f a)))
    (ψ : physSpace Lx Ly) (x : Fin (Lx * Ly) → Bool) :
    (S.noncommProd (fun a ↦ barePlaquette (f a)) hS ψ).ofLp x =
      (∏ a ∈ S, ∏ p ∈ plaquetteCorners (f a), (bitSpin (x (bareIdx p)) : ℂ)) * ψ.ofLp x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
      rw [Finset.noncommProd_insert_of_notMem S a _ hS ha, mul_apply_eq_comp,
        barePlaquette_def, pauliZProd_apply, ih (hS.mono (Finset.subset_insert a S)),
        Finset.prod_insert ha, Finset.prod_image (fun p _ q _ h ↦ bareIdx_inj.mp h), mul_assoc]

private lemma prod_plaquetteCorners_bitSpin (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly)
    (x : Fin (Lx * Ly) → Bool) (q : TorusSite Lx Ly) :
    (∏ p ∈ plaquetteCorners q, (bitSpin (x (bareIdx p)) : ℂ)) =
      (bitSpin (x (bareIdx q)) : ℂ) * (bitSpin (x (bareIdx (q + (1, 0)))) : ℂ) *
        (bitSpin (x (bareIdx (q + (0, 1)))) : ℂ) *
        (bitSpin (x (bareIdx (q + (1, 1)))) : ℂ) := by
  have hq := congr_arg (fun v : physSpace Lx Ly ↦ v.ofLp x)
    (DFunLike.congr_fun (barePlaquette_eq_mul hLx hLy q) (ket x))
  simp only [barePlaquette_def, pauliZProd_ket, PiLp.smul_apply, smul_eq_mul, ket_apply,
    ↓reduceIte, mul_one, mul_apply_eq_comp, physZ_def, pauliZOp_apply] at hq
  rw [Finset.prod_image (fun a _ b _ h ↦ bareIdx_inj.mp h)] at hq
  simpa [mul_assoc] using hq

omit [NeZero Lx] [NeZero Ly] in
private lemma prod_sq_one_of_bitSpin {α : Type*} (S : Finset α) (f : α → Fin (Lx * Ly))
    (x : Fin (Lx * Ly) → Bool) :
    (∏ a ∈ S, (bitSpin (x (f a)) : ℂ)) * (∏ a ∈ S, (bitSpin (x (f a)) : ℂ)) = 1 := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun a _ ↦ by norm_cast; exact bitSpin_mul_self _

/-- Row product of bare plaquettes equals identity on the torus for $L_x, L_y \ge 2$
(Eq. `eq.auto`). -/
theorem prod_barePlaquette_row_eq_one (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (j : ZMod Ly) :
    Finset.univ.noncommProd (fun i : ZMod Lx ↦ barePlaquette (i, j))
      (fun _ _ _ _ _ ↦ barePlaquette_comm _ _) = 1 := by
  classical
  ext ψ x
  have happ := noncommProd_barePlaquette_apply Finset.univ (fun i : ZMod Lx ↦ (i, j))
    (fun _ _ _ _ _ ↦ barePlaquette_comm _ _) ψ x
  have hprod : (∏ i : ZMod Lx, ∏ p ∈ plaquetteCorners (i, j), (bitSpin (x (bareIdx p)) : ℂ)) =
      1 := by
    simp_rw [prod_plaquetteCorners_bitSpin hLx hLy x, Prod.mk_add_mk, add_zero,
      Finset.prod_mul_distrib]
    have hs1 : (∏ i : ZMod Lx, (bitSpin (x (bareIdx (i + 1, j))) : ℂ)) =
        ∏ i : ZMod Lx, (bitSpin (x (bareIdx (i, j))) : ℂ) :=
      Fintype.prod_equiv (Equiv.addRight (1 : ZMod Lx)) _ _ (fun _ ↦ rfl)
    have hs2 : (∏ i : ZMod Lx, (bitSpin (x (bareIdx (i + 1, j + 1))) : ℂ)) =
        ∏ i : ZMod Lx, (bitSpin (x (bareIdx (i, j + 1))) : ℂ) :=
      Fintype.prod_equiv (Equiv.addRight (1 : ZMod Lx)) _ _ (fun _ ↦ rfl)
    rw [hs1, hs2, prod_sq_one_of_bitSpin Finset.univ (fun i ↦ bareIdx (i, j)) x, one_mul]
    exact prod_sq_one_of_bitSpin Finset.univ (fun i ↦ bareIdx (i, j + 1)) x
  exact happ.trans (by rw [hprod, one_mul]; rfl)

/-- Column product of bare plaquettes equals identity on the torus for $L_x, L_y \ge 2$
(Eq. `eq.auto`). -/
theorem prod_barePlaquette_col_eq_one (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (i : ZMod Lx) :
    Finset.univ.noncommProd (fun j : ZMod Ly ↦ barePlaquette (i, j))
      (fun _ _ _ _ _ ↦ barePlaquette_comm _ _) = 1 := by
  classical
  ext ψ x
  have happ := noncommProd_barePlaquette_apply Finset.univ (fun j : ZMod Ly ↦ (i, j))
    (fun _ _ _ _ _ ↦ barePlaquette_comm _ _) ψ x
  have hprod : (∏ j : ZMod Ly, ∏ p ∈ plaquetteCorners (i, j), (bitSpin (x (bareIdx p)) : ℂ)) =
      1 := by
    simp_rw [prod_plaquetteCorners_bitSpin hLx hLy x, Prod.mk_add_mk, add_zero,
      Finset.prod_mul_distrib]
    have hs1 : (∏ j : ZMod Ly, (bitSpin (x (bareIdx (i, j + 1))) : ℂ)) =
        ∏ j : ZMod Ly, (bitSpin (x (bareIdx (i, j))) : ℂ) :=
      Fintype.prod_equiv (Equiv.addRight (1 : ZMod Ly)) _ _ (fun _ ↦ rfl)
    have hs2 : (∏ j : ZMod Ly, (bitSpin (x (bareIdx (i + 1, j + 1))) : ℂ)) =
        ∏ j : ZMod Ly, (bitSpin (x (bareIdx (i + 1, j))) : ℂ) :=
      Fintype.prod_equiv (Equiv.addRight (1 : ZMod Ly)) _ _ (fun _ ↦ rfl)
    rw [hs1, hs2, mul_right_comm (∏ j, _), mul_assoc,
      prod_sq_one_of_bitSpin Finset.univ (fun j ↦ bareIdx (i + 1, j)) x, mul_one,
      prod_sq_one_of_bitSpin Finset.univ (fun j ↦ bareIdx (i, j)) x]
  exact happ.trans (by rw [hprod, one_mul]; rfl)

/-- **No naive Xu–Moore bond-algebra duality** (Eq. `eq.auto`, L214–216): no unital ring
homomorphism on `physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly` sends `barePlaquette q` to `physX q`. -/
theorem no_naive_bond_algebra_duality_ringHom (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) :
    ¬ ∃ Φ : (physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly) →+*
        (physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly),
      ∀ q, Φ (barePlaquette q) = physX q := by
  rintro ⟨Φ, hΦ⟩
  have h1 : Finset.univ.noncommProd (fun i : ZMod Lx ↦ Φ (barePlaquette (i, 0)))
      (fun _ _ _ _ _ ↦ (barePlaquette_comm _ _).map Φ) = 1 :=
    (Finset.map_noncommProd _ _ _ Φ).symm.trans
      ((congr_arg Φ (prod_barePlaquette_row_eq_one hLx hLy 0)).trans (map_one Φ))
  have h2 : Finset.univ.noncommProd (fun i : ZMod Lx ↦ Φ (barePlaquette (i, 0)))
      (fun _ _ _ _ _ ↦ (barePlaquette_comm _ _).map Φ) = etaRow (Lx := Lx) 0 := by
    rw [etaRow_eq_noncommProd]; exact Finset.noncommProd_congr rfl (fun i _ ↦ hΦ (i, 0)) _
  exact etaRow_ne_one (Lx := Lx) (Ly := Ly) 0 (h2.symm.trans h1)

/-- No unital ring homomorphism on `naiveBondAlgebra Lx Ly` sends `barePlaquette q` to
`physX q`. -/
theorem no_naive_bond_algebra_duality_subalgebra_ringHom (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) :
    ¬ ∃ Φ : naiveBondAlgebra Lx Ly →+* naiveBondAlgebra Lx Ly,
      ∀ q, (Φ ⟨barePlaquette q, barePlaquette_mem_naiveBondAlgebra q⟩ :
        physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly) = physX q := by
  rintro ⟨Φ, hΦ⟩
  let Ψ : naiveBondAlgebra Lx Ly →+* (physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly) :=
    (naiveBondAlgebra Lx Ly).subtype.toRingHom.comp Φ
  have hcomm : (↑(Finset.univ : Finset (ZMod Lx)) : Set (ZMod Lx)).Pairwise
      (Function.onFun Commute fun i : ZMod Lx ↦
        (⟨barePlaquette (i, 0), barePlaquette_mem_naiveBondAlgebra _⟩ : naiveBondAlgebra Lx Ly)) :=
    fun _ _ _ _ _ ↦ Subtype.ext (barePlaquette_comm _ _).eq
  have hprod : Finset.univ.noncommProd
      (fun i : ZMod Lx ↦ (⟨barePlaquette (i, 0), barePlaquette_mem_naiveBondAlgebra _⟩ :
        naiveBondAlgebra Lx Ly)) hcomm = 1 := Subtype.ext (by
    have hcoe := Finset.map_noncommProd (Finset.univ : Finset (ZMod Lx))
      (fun i ↦ (⟨barePlaquette (i, 0), barePlaquette_mem_naiveBondAlgebra _⟩ :
        naiveBondAlgebra Lx Ly)) hcomm (naiveBondAlgebra Lx Ly).subtype.toRingHom
    exact hcoe.trans (prod_barePlaquette_row_eq_one hLx hLy 0))
  have hcomm' : (↑(Finset.univ : Finset (ZMod Lx)) : Set (ZMod Lx)).Pairwise
      (Function.onFun Commute fun i : ZMod Lx ↦
        Ψ ⟨barePlaquette (i, 0), barePlaquette_mem_naiveBondAlgebra _⟩) :=
    fun _ _ _ _ _ ↦ (hcomm (by simp) (by simp) (by assumption)).map Ψ
  have h1 : Finset.univ.noncommProd
      (fun i : ZMod Lx ↦ Ψ ⟨barePlaquette (i, 0), barePlaquette_mem_naiveBondAlgebra _⟩)
      hcomm' = 1 :=
    (Finset.map_noncommProd _ _ hcomm Ψ).symm.trans ((congr_arg Ψ hprod).trans (map_one Ψ))
  have h2 : Finset.univ.noncommProd
      (fun i : ZMod Lx ↦ Ψ ⟨barePlaquette (i, 0), barePlaquette_mem_naiveBondAlgebra _⟩)
      hcomm' = etaRow (Lx := Lx) 0 := by
    rw [etaRow_eq_noncommProd]; exact Finset.noncommProd_congr rfl (fun i _ ↦ hΦ (i, 0)) _
  exact etaRow_ne_one (Lx := Lx) (Ly := Ly) 0 (h2.symm.trans h1)

private lemma shift_row_barePlaquette_eq_one (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) :
    Finset.univ.noncommProd (fun i : ZMod Lx ↦ barePlaquette (Lx := Lx) (Ly := Ly) (i - 1, -1))
      (fun _ _ _ _ _ ↦ barePlaquette_comm _ _) = 1 := by
  let e : ZMod Lx ≃ ZMod Lx := Equiv.subRight (1 : ZMod Lx)
  have he : (Finset.univ.map e.toEmbedding).noncommProd
      (fun i : ZMod Lx ↦ barePlaquette (Lx := Lx) (Ly := Ly) (i, -1))
      (fun _ _ _ _ _ ↦ barePlaquette_comm _ _) =
      Finset.univ.noncommProd (fun i : ZMod Lx ↦ barePlaquette (Lx := Lx) (Ly := Ly) (i - 1, -1))
        (fun _ _ _ _ _ ↦ barePlaquette_comm _ _) := by
    simpa [e] using noncommProd_image Finset.univ e e.injective
      (fun i : ZMod Lx ↦ barePlaquette (Lx := Lx) (Ly := Ly) (i, -1))
      (fun _ _ _ _ _ ↦ barePlaquette_comm _ _)
  have hcongr : (Finset.univ.map e.toEmbedding).noncommProd
      (fun i : ZMod Lx ↦ barePlaquette (Lx := Lx) (Ly := Ly) (i, -1))
      (fun _ _ _ _ _ ↦ barePlaquette_comm _ _) =
      Finset.univ.noncommProd (fun i : ZMod Lx ↦ barePlaquette (Lx := Lx) (Ly := Ly) (i, -1))
        (fun _ _ _ _ _ ↦ barePlaquette_comm _ _) :=
    Finset.noncommProd_congr (by ext; simp) (fun _ _ ↦ rfl) _
  exact he.symm.trans (hcongr.trans (prod_barePlaquette_row_eq_one hLx hLy (-1)))

/-- No injective unital ring homomorphism on `physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly` sends
`physX (q + (1, 1))` to `barePlaquette q`. -/
theorem no_naive_bond_algebra_duality_inj_ringHom (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) :
    ¬ ∃ Φ : (physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly) →+*
        (physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly),
      Function.Injective Φ ∧ ∀ q, Φ (physX (q + (1, 1))) = barePlaquette q := by
  rintro ⟨Φ, hinj, hΦ⟩
  have hcomm : (↑(Finset.univ : Finset (ZMod Lx)) : Set (ZMod Lx)).Pairwise
      (Function.onFun Commute fun i : ZMod Lx ↦ physX (Lx := Lx) (Ly := Ly) (i, 0)) :=
    fun _ _ _ _ _ ↦ physX_comm _ _
  have hmap := Finset.map_noncommProd Finset.univ
    (fun i : ZMod Lx ↦ physX (Lx := Lx) (Ly := Ly) (i, 0)) hcomm Φ
  have hc : Finset.univ.noncommProd (fun i : ZMod Lx ↦ Φ (physX (i, 0)))
      (fun _ _ _ _ _ ↦ (physX_comm _ _).map Φ) =
      Finset.univ.noncommProd (fun i : ZMod Lx ↦ barePlaquette (i - 1, -1))
        (fun _ _ _ _ _ ↦ barePlaquette_comm _ _) :=
    Finset.noncommProd_congr rfl (fun i _ ↦ by
      have hq : ((i - 1, (-1 : ZMod Ly)) + ((1 : ZMod Lx), (1 : ZMod Ly))) = (i, 0) := by
        ext <;> simp
      rw [← hq]; exact hΦ (i - 1, -1)) _
  have hrow : Φ (etaRow (Lx := Lx) 0) = 1 := by
    rw [etaRow_eq_noncommProd]
    exact (Finset.noncommProd_congr rfl (fun _ _ ↦ rfl) _ |> congr_arg Φ).trans
      (hmap.trans (hc.trans (shift_row_barePlaquette_eq_one hLx hLy)))
  exact etaRow_ne_one (Lx := Lx) (Ly := Ly) 0 (hinj (hrow.trans (map_one Φ).symm))

/-- Equivalent `q - (1, 1)` form of `no_naive_bond_algebra_duality_inj_ringHom`. -/
theorem no_naive_bond_algebra_duality_inj_ringHom_sub (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) :
    ¬ ∃ Φ : (physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly) →+*
        (physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly),
      Function.Injective Φ ∧ ∀ q, Φ (physX q) = barePlaquette (q - (1, 1)) := by
  rintro ⟨Φ, hinj, hΦ⟩
  exact no_naive_bond_algebra_duality_inj_ringHom hLx hLy
    ⟨Φ, hinj, fun q ↦ (hΦ (q + (1, 1))).trans (congrArg barePlaquette (add_sub_cancel_right q _))⟩

/-- No injective unital ring homomorphism on `naiveBondAlgebra Lx Ly` sends
`physX (q + (1, 1))` to `barePlaquette q`. -/
theorem no_naive_bond_algebra_duality_subalgebra_inj_ringHom (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) :
    ¬ ∃ Φ : naiveBondAlgebra Lx Ly →+* naiveBondAlgebra Lx Ly,
      Function.Injective Φ ∧ ∀ q, (Φ ⟨physX (q + (1, 1)), physX_mem_naiveBondAlgebra _⟩ :
        physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly) = barePlaquette q := by
  rintro ⟨Φ, hinj, hΦ⟩
  let Ψ : naiveBondAlgebra Lx Ly →+* (physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly) :=
    (naiveBondAlgebra Lx Ly).subtype.toRingHom.comp Φ
  have hcomm : (↑(Finset.univ : Finset (ZMod Lx)) : Set (ZMod Lx)).Pairwise
      (Function.onFun Commute fun i : ZMod Lx ↦
        (⟨physX (i, 0), physX_mem_naiveBondAlgebra _⟩ : naiveBondAlgebra Lx Ly)) :=
    fun _ _ _ _ _ ↦ Subtype.ext (physX_comm _ _).eq
  have heta : (⟨etaRow (Lx := Lx) 0, etaRow_mem_naiveBondAlgebra 0⟩ : naiveBondAlgebra Lx Ly) =
      Finset.univ.noncommProd
        (fun i : ZMod Lx ↦ (⟨physX (i, 0), physX_mem_naiveBondAlgebra _⟩ :
          naiveBondAlgebra Lx Ly)) hcomm := Subtype.ext (by
    have hcoe := Finset.map_noncommProd (Finset.univ : Finset (ZMod Lx))
      (fun i ↦ (⟨physX (i, 0), physX_mem_naiveBondAlgebra _⟩ : naiveBondAlgebra Lx Ly))
      hcomm (naiveBondAlgebra Lx Ly).subtype.toRingHom
    exact etaRow_eq_noncommProd 0 |>.trans hcoe.symm)
  have hmap := Finset.map_noncommProd Finset.univ
    (fun i : ZMod Lx ↦ (⟨physX (i, 0), physX_mem_naiveBondAlgebra _⟩ : naiveBondAlgebra Lx Ly))
    hcomm Ψ
  have hc : Finset.univ.noncommProd
      (fun i : ZMod Lx ↦ Ψ ⟨physX (i, 0), physX_mem_naiveBondAlgebra _⟩)
      (fun _ _ _ _ _ ↦ (hcomm (by simp) (by simp) (by assumption)).map Ψ) =
      Finset.univ.noncommProd (fun i : ZMod Lx ↦ barePlaquette (i - 1, -1))
        (fun _ _ _ _ _ ↦ barePlaquette_comm _ _) :=
    Finset.noncommProd_congr rfl (fun i _ ↦ by
      have hq : ((i - 1, (-1 : ZMod Ly)) + ((1 : ZMod Lx), (1 : ZMod Ly))) = (i, 0) := by
        ext <;> simp
      have hsub : (⟨physX (i - 1 + 1, (-1 : ZMod Ly) + 1), physX_mem_naiveBondAlgebra _⟩ :
          naiveBondAlgebra Lx Ly) = ⟨physX (i, 0), physX_mem_naiveBondAlgebra _⟩ :=
        Subtype.ext (by simp)
      simpa [Ψ, hsub] using hΦ (i - 1, -1)) _
  have hrow : Ψ ⟨etaRow (Lx := Lx) 0, etaRow_mem_naiveBondAlgebra 0⟩ = 1 :=
    (congr_arg Ψ heta).trans (hmap.trans (hc.trans (shift_row_barePlaquette_eq_one hLx hLy)))
  have h0 : (⟨etaRow (Lx := Lx) 0, etaRow_mem_naiveBondAlgebra 0⟩ : naiveBondAlgebra Lx Ly) = 1 :=
    hinj ((Subtype.ext hrow).trans (map_one Φ).symm)
  exact etaRow_ne_one (Lx := Lx) (Ly := Ly) 0 (congrArg Subtype.val h0)

/-- No `StarAlgEquiv` automorphism of `physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly` maps
`barePlaquette q ↦ physX q`. -/
theorem no_naive_bond_algebra_duality_starAlgEquiv (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) :
    ¬ ∃ Φ : (physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly) ≃⋆ₐ[ℂ]
        (physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly),
      ∀ q, Φ (barePlaquette q) = physX q :=
  fun ⟨Φ, hΦ⟩ ↦ no_naive_bond_algebra_duality_ringHom hLx hLy ⟨Φ.toRingEquiv.toRingHom, hΦ⟩

/-- No `StarAlgEquiv` automorphism of `naiveBondAlgebra Lx Ly` maps
`barePlaquette q ↦ physX q`. -/
theorem no_naive_bond_algebra_duality_subalgebra_starAlgEquiv (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) :
    ¬ ∃ Φ : naiveBondAlgebra Lx Ly ≃⋆ₐ[ℂ] naiveBondAlgebra Lx Ly,
      ∀ q, (Φ ⟨barePlaquette q, barePlaquette_mem_naiveBondAlgebra q⟩ :
        physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly) = physX q :=
  fun ⟨Φ, hΦ⟩ ↦ no_naive_bond_algebra_duality_subalgebra_ringHom hLx hLy
    ⟨Φ.toRingEquiv.toRingHom, hΦ⟩

/-- No unitary operator on `physSpace Lx Ly` implements `barePlaquette q ↦ physX q` by
conjugation. -/
theorem no_naive_bond_algebra_duality_unitary (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) :
    ¬ ∃ U : unitary (physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly),
      ∀ q, Unitary.conjStarAlgAut ℂ (physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly) U
        (barePlaquette q) = physX q :=
  fun ⟨U, hU⟩ ↦ no_naive_bond_algebra_duality_starAlgEquiv hLx hLy
    ⟨Unitary.conjStarAlgAut ℂ (physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly) U, hU⟩

end NaiveBondAlgebraContradiction

section ExtendedBondAlgebra

section ExtBondHelpers

variable {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]

lemma extX_comm (q₁ q₂ : TorusSite Lx Ly) : Commute (extX q₁) (extX q₂) := by
  rw [extX_def, extX_def]; exact pauliXOp_commute _ _

lemma extBarePlaquette_comm (q₁ q₂ : TorusSite Lx Ly) :
    Commute (extBarePlaquette q₁) (extBarePlaquette q₂) := by
  rw [Commute, SemiconjBy, extBarePlaquette_def, extBarePlaquette_def, pauliZProd_comm]

lemma extPlaquette_comm (q₁ q₂ : TorusSite Lx Ly) :
    Commute (extPlaquette q₁) (extPlaquette q₂) := by
  rw [Commute, SemiconjBy, extPlaquette_def, extPlaquette_def, pauliZProd_comm]

lemma ancZ_comm (s₁ s₂ : BoundarySite Lx Ly) : Commute (ancZ s₁) (ancZ s₂) := by
  rw [ancZ_def, ancZ_def]; exact pauliZOp_commute _ _

lemma ancZOpt_comm (q₁ q₂ : TorusSite Lx Ly) : Commute (ancZOpt q₁) (ancZOpt q₂) := by
  by_cases h1 : q₁.1 = 0 ∨ q₁.2 = 0 <;> by_cases h2 : q₂.1 = 0 ∨ q₂.2 = 0
  · rw [ancZOpt_of_mem h1, ancZOpt_of_mem h2]; exact ancZ_comm _ _
  · rw [ancZOpt_of_notMem h2]; exact Commute.one_right _
  · rw [ancZOpt_of_notMem h1]; exact Commute.one_left _
  · rw [ancZOpt_of_notMem h1]; exact Commute.one_left _

lemma extBarePlaquette_mul_self (q : TorusSite Lx Ly) :
    extBarePlaquette q * extBarePlaquette q = 1 := by
  rw [extBarePlaquette_def, pauliZProd_mul_self]

lemma ancZ_mul_self (s : BoundarySite Lx Ly) : ancZ s * ancZ s = 1 := by
  rw [ancZ_def, ← pauliZProd_singleton, pauliZProd_mul_self]

lemma ancZOpt_mul_self (q : TorusSite Lx Ly) : ancZOpt q * ancZOpt q = 1 := by
  by_cases h : q.1 = 0 ∨ q.2 = 0
  · rw [ancZOpt_of_mem h, ancZ_mul_self]
  · rw [ancZOpt_of_notMem h, one_mul]

private lemma star_extX (q : TorusSite Lx Ly) : star (extX q) = extX q := by
  rw [extX_def, ← pauliXProd_singleton, star_pauliXProd]

private lemma star_extPlaquette (q : TorusSite Lx Ly) :
    star (extPlaquette q) = extPlaquette q := by
  rw [extPlaquette_def, star_pauliZProd]

private lemma star_extEtaRow (j : ZMod Ly) : star (extEtaRow (Lx := Lx) j) = extEtaRow j := by
  rw [extEtaRow_def, star_pauliXProd]

private lemma star_extEtaCol (i : ZMod Lx) : star (extEtaCol (Ly := Ly) i) = extEtaCol i := by
  rw [extEtaCol_def, star_pauliXProd]

private lemma star_ancZ (s : BoundarySite Lx Ly) : star (ancZ s) = ancZ s := by
  rw [ancZ_def, ← pauliZProd_singleton, star_pauliZProd]

private lemma extBarePlaquette_comm_ancZ (q : TorusSite Lx Ly) (s : BoundarySite Lx Ly) :
    Commute (extBarePlaquette q) (ancZ s) := by
  rw [Commute, SemiconjBy, extBarePlaquette_def, ancZ_def, ← pauliZProd_singleton, pauliZProd_comm]

private lemma extBarePlaquette_comm_ancZOpt (q p : TorusSite Lx Ly) :
    Commute (extBarePlaquette q) (ancZOpt p) := by
  by_cases h : p.1 = 0 ∨ p.2 = 0
  · rw [ancZOpt_of_mem h]; exact extBarePlaquette_comm_ancZ q ⟨p, h⟩
  · rw [ancZOpt_of_notMem h]; exact Commute.one_right _

private lemma ancZ_comm_extX (s : BoundarySite Lx Ly) (q : TorusSite Lx Ly) :
    Commute (ancZ s) (extX q) := by
  rw [Commute, SemiconjBy, ancZ_def, extX_def, ← pauliZProd_singleton, ← pauliXProd_singleton]
  have h := pauliXProd_mul_pauliZProd_comm ({physIdx q} : Finset _) {ancIdx s}
  have hinter : ({physIdx q} : Finset (Fin (Lx * Ly + (Lx + Ly - 1)))) ∩ {ancIdx s} = ∅ := by
    ext k; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
      not_and]
    rintro rfl; exact physIdx_ne_ancIdx q s
  rw [hinter, Finset.card_empty, pow_zero, one_smul] at h
  exact h.symm

private lemma ancZ_comm_extPlaquette (s : BoundarySite Lx Ly) (q : TorusSite Lx Ly) :
    Commute (ancZ s) (extPlaquette q) := by
  rw [Commute, SemiconjBy, ancZ_def, extPlaquette_def, ← pauliZProd_singleton, pauliZProd_comm]

end ExtBondHelpers

/-- Generators `{\tilde B_q, X_q}` of the extended Xu–Moore bond algebra
(Eqs. `eq:true_bond_algebra_xm`, `eqn:def_gen_enlarged_bond_algebra_xu_moore`). -/
noncomputable def extBondGenerators (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    Set (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) :=
  Set.range extPlaquette ∪ Set.range extX

lemma extBondGenerators_def (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    extBondGenerators Lx Ly = Set.range extPlaquette ∪ Set.range extX := by rfl

/-- Extended Xu–Moore bond `⋆`-subalgebra $\tilde{\mathcal{A}} = \langle \tilde B_q, X_q \rangle$.
-/
noncomputable def extBondAlgebra (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    StarSubalgebra ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) :=
  StarAlgebra.adjoin ℂ (extBondGenerators Lx Ly)

lemma extBondAlgebra_def (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    extBondAlgebra Lx Ly = StarAlgebra.adjoin ℂ (extBondGenerators Lx Ly) := by rfl

lemma extPlaquette_mem_extBondAlgebra {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (q : TorusSite Lx Ly) :
    extPlaquette q ∈ extBondAlgebra Lx Ly :=
  StarAlgebra.subset_adjoin ℂ _ (Or.inl ⟨q, rfl⟩)

lemma extX_mem_extBondAlgebra {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (q : TorusSite Lx Ly) :
    extX q ∈ extBondAlgebra Lx Ly :=
  StarAlgebra.subset_adjoin ℂ _ (Or.inr ⟨q, rfl⟩)

/-- Extended Xu–Moore bond algebra promoted to a `VonNeumannAlgebra (extSpace Lx Ly)`. -/
noncomputable def extBondVNA (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    VonNeumannAlgebra (extSpace Lx Ly) :=
  @StarSubalgebra.toVonNeumannAlgebraOfFiniteDimensional (extSpace Lx Ly) _ _ _
    ((extBondAlgebra Lx Ly).map (endToCLMStarAlgEquiv (extSpace Lx Ly)).toStarAlgHom)
    (FiniteDimensional.of_injective (StarSubalgebra.subtype _).toLinearMap Subtype.val_injective)

lemma extBondVNA_def (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    extBondVNA Lx Ly =
      @StarSubalgebra.toVonNeumannAlgebraOfFiniteDimensional (extSpace Lx Ly) _ _ _
        ((extBondAlgebra Lx Ly).map (endToCLMStarAlgEquiv (extSpace Lx Ly)).toStarAlgHom)
        (FiniteDimensional.of_injective (StarSubalgebra.subtype _).toLinearMap
          Subtype.val_injective) := by rfl

lemma mem_extBondVNA_iff {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (T : extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) :
    LinearMap.toContinuousLinearMap T ∈ extBondVNA Lx Ly ↔ T ∈ extBondAlgebra Lx Ly := by
  let _ : FiniteDimensional ℂ ↥((extBondAlgebra Lx Ly).map
      (endToCLMStarAlgEquiv (extSpace Lx Ly)).toStarAlgHom) :=
    FiniteDimensional.of_injective (StarSubalgebra.subtype _).toLinearMap Subtype.val_injective
  rw [extBondVNA_def, StarSubalgebra.mem_toVonNeumannAlgebraOfFiniteDimensional]
  refine ⟨fun ⟨A, hA, hAT⟩ ↦ ?_, fun hT ↦ ⟨T, hT, rfl⟩⟩
  exact (endToCLMStarAlgEquiv (extSpace Lx Ly)).injective
    (hAT.trans (endToCLMStarAlgEquiv_apply T).symm) ▸ hA

theorem extBondVNA_eq_adjoin (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    extBondVNA Lx Ly =
      VonNeumannAlgebra.adjoin (LinearMap.toContinuousLinearMap '' extBondGenerators Lx Ly) := by
  rw [extBondVNA_def, extBondAlgebra_def]
  exact starSubalgebra_map_adjoin_toVonNeumannAlgebra _ _

section ExtBondResults

variable {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]

private lemma extBondAlgebra_toSubalgebra_eq :
    (extBondAlgebra Lx Ly).toSubalgebra = Algebra.adjoin ℂ (extBondGenerators Lx Ly) := by
  rw [extBondAlgebra_def, StarAlgebra.adjoin_toSubalgebra]
  congr 1; ext A; simp only [Set.mem_union, Set.mem_star]
  refine ⟨fun h ↦ h.elim id fun h' ↦ ?_, Or.inl⟩
  rcases h' with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hq' := congrArg star hq
    simp only [star_extPlaquette, star_star] at hq'
    exact Or.inl ⟨q, hq'⟩
  · have hq' := congrArg star hq
    simp only [star_extX, star_star] at hq'
    exact Or.inr ⟨q, hq'⟩

private lemma prod_extBarePlaquette_row_eq_one (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (j : ZMod Ly) :
    Finset.univ.noncommProd (fun i : ZMod Lx ↦ extBarePlaquette (i, j))
      (fun _ _ _ _ _ ↦ extBarePlaquette_comm _ _) = 1 := by
  have hcomm : (↑(Finset.univ : Finset (ZMod Lx)) : Set (ZMod Lx)).Pairwise
      (Function.onFun Commute fun i : ZMod Lx ↦ barePlaquette (Lx := Lx) (Ly := Ly) (i, j)) :=
    fun _ _ _ _ _ ↦ barePlaquette_comm _ _
  have hmap := Finset.map_noncommProd Finset.univ
    (fun i : ZMod Lx ↦ barePlaquette (Lx := Lx) (Ly := Ly) (i, j)) hcomm (physLift Lx Ly)
  have h := congr_arg (physLift Lx Ly) (prod_barePlaquette_row_eq_one hLx hLy j)
  rw [map_one] at h
  exact (Finset.noncommProd_congr rfl (fun i _ ↦ (physLift_barePlaquette (i, j)).symm) _).trans
    (hmap.symm.trans (h))

private lemma prod_extBarePlaquette_col_eq_one (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (i : ZMod Lx) :
    Finset.univ.noncommProd (fun j : ZMod Ly ↦ extBarePlaquette (i, j))
      (fun _ _ _ _ _ ↦ extBarePlaquette_comm _ _) = 1 := by
  have hcomm : (↑(Finset.univ : Finset (ZMod Ly)) : Set (ZMod Ly)).Pairwise
      (Function.onFun Commute fun j : ZMod Ly ↦ barePlaquette (Lx := Lx) (Ly := Ly) (i, j)) :=
    fun _ _ _ _ _ ↦ barePlaquette_comm _ _
  have hmap := Finset.map_noncommProd Finset.univ
    (fun j : ZMod Ly ↦ barePlaquette (Lx := Lx) (Ly := Ly) (i, j)) hcomm (physLift Lx Ly)
  have h := congr_arg (physLift Lx Ly) (prod_barePlaquette_col_eq_one hLx hLy i)
  rw [map_one] at h
  exact (Finset.noncommProd_congr rfl (fun j _ ↦ (physLift_barePlaquette (i, j)).symm) _).trans
    (hmap.symm.trans h)

private lemma noncommProd_mul_distrib {α M : Type*} [Monoid M] (S : Finset α)
    (f g : α → M) (hf : (↑S : Set α).Pairwise (Function.onFun Commute f))
    (hg : (↑S : Set α).Pairwise (Function.onFun Commute g))
    (hfg : ∀ a ∈ S, ∀ b ∈ S, Commute (f a) (g b))
    (hprod : (↑S : Set α).Pairwise (Function.onFun Commute (fun a ↦ f a * g a))) :
    S.noncommProd (fun a ↦ f a * g a) hprod = S.noncommProd f hf * S.noncommProd g hg := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
      rw [Finset.noncommProd_insert_of_notMem S a _ hprod ha,
        Finset.noncommProd_insert_of_notMem S a _ hf ha,
        Finset.noncommProd_insert_of_notMem S a _ hg ha,
        ih (hf.mono (Finset.subset_insert a S)) (hg.mono (Finset.subset_insert a S))
          (fun x hx y hy ↦ hfg x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy))]
      have hcomm : Commute (g a) (S.noncommProd f (hf.mono (Finset.subset_insert a S))) :=
        Finset.noncommProd_induction S f _ (fun m ↦ Commute (g a) m)
          (fun _ _ h1 h2 ↦ h1.mul_right h2) (Commute.one_right _) fun b hb ↦
          (hfg b (Finset.mem_insert_of_mem hb) a (Finset.mem_insert_self a S)).symm
      rw [mul_assoc, ← mul_assoc (g a), hcomm.eq, mul_assoc, mul_assoc]

/-- Row product of extended plaquettes at `j ≠ 0` recovers `ancZ ⟨(0, j), Or.inl rfl⟩`. -/
theorem row_prod_extPlaquette_eq_ancZ (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) {j : ZMod Ly} (hj : j ≠ 0) :
    Finset.univ.noncommProd (fun i : ZMod Lx ↦ extPlaquette (i, j))
      (fun _ _ _ _ _ ↦ extPlaquette_comm _ _) = ancZ ⟨(0, j), Or.inl rfl⟩ := by
  have hprod : (↑(Finset.univ : Finset (ZMod Lx)) : Set (ZMod Lx)).Pairwise
      (Function.onFun Commute fun i : ZMod Lx ↦ extBarePlaquette (i, j) * ancZOpt (i, j)) :=
    fun _ _ _ _ _ ↦ ((extBarePlaquette_comm _ _).mul_left
      (extBarePlaquette_comm_ancZOpt _ _).symm).mul_right
      ((extBarePlaquette_comm_ancZOpt _ _).mul_left (ancZOpt_comm _ _))
  have heq : Finset.univ.noncommProd (fun i : ZMod Lx ↦ extPlaquette (i, j))
      (fun _ _ _ _ _ ↦ extPlaquette_comm _ _) =
      Finset.univ.noncommProd (fun i : ZMod Lx ↦ extBarePlaquette (i, j) * ancZOpt (i, j))
        hprod :=
    Finset.noncommProd_congr rfl (fun i _ ↦ extPlaquette_eq_mul_ancZOpt (i, j)) _
  have hsplit := noncommProd_mul_distrib Finset.univ (fun i : ZMod Lx ↦ extBarePlaquette (i, j))
    (fun i : ZMod Lx ↦ ancZOpt (i, j)) (fun _ _ _ _ _ ↦ extBarePlaquette_comm _ _)
    (fun _ _ _ _ _ ↦ ancZOpt_comm _ _) (fun _ _ _ _ ↦ extBarePlaquette_comm_ancZOpt _ _) hprod
  rw [heq, hsplit, prod_extBarePlaquette_row_eq_one hLx hLy j, one_mul]
  have hcongr := Finset.noncommProd_congr (s₁ := (Finset.univ : Finset (ZMod Lx)))
    (s₂ := insert (0 : ZMod Lx) (Finset.univ.erase 0))
    (f := fun i : ZMod Lx ↦ ancZOpt (Lx := Lx) (Ly := Ly) (i, j))
    (g := fun i : ZMod Lx ↦ ancZOpt (Lx := Lx) (Ly := Ly) (i, j))
    (Finset.insert_erase (Finset.mem_univ (0 : ZMod Lx))).symm
    (fun _ _ ↦ rfl) (fun _ _ _ _ _ ↦ ancZOpt_comm _ _)
  have hrest : (Finset.univ.erase (0 : ZMod Lx)).noncommProd
      (fun i : ZMod Lx ↦ ancZOpt (i, j)) (fun _ _ _ _ _ ↦ ancZOpt_comm _ _) = 1 :=
    Finset.noncommProd_induction _ _ _ (· = 1) (fun _ _ ha hb ↦ by rw [ha, hb, mul_one]) rfl
      fun i hi ↦ ancZOpt_of_notMem (not_or.mpr ⟨(Finset.mem_erase.mp hi).1, hj⟩)
  have hins := hcongr.trans (Finset.noncommProd_insert_of_notMem (Finset.univ.erase (0 : ZMod Lx))
    (0 : ZMod Lx) (fun i : ZMod Lx ↦ ancZOpt (i, j)) (fun _ _ _ _ _ ↦ ancZOpt_comm _ _)
    (Finset.notMem_erase 0 Finset.univ))
  rw [hins, hrest, mul_one, ancZOpt_of_mem (Or.inl rfl)]

/-- Column product of extended plaquettes at `i ≠ 0` recovers `ancZ ⟨(i, 0), Or.inr rfl⟩`. -/
theorem col_prod_extPlaquette_eq_ancZ (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) {i : ZMod Lx} (hi : i ≠ 0) :
    Finset.univ.noncommProd (fun j : ZMod Ly ↦ extPlaquette (i, j))
      (fun _ _ _ _ _ ↦ extPlaquette_comm _ _) = ancZ ⟨(i, 0), Or.inr rfl⟩ := by
  have hprod : (↑(Finset.univ : Finset (ZMod Ly)) : Set (ZMod Ly)).Pairwise
      (Function.onFun Commute fun j : ZMod Ly ↦ extBarePlaquette (i, j) * ancZOpt (i, j)) :=
    fun _ _ _ _ _ ↦ ((extBarePlaquette_comm _ _).mul_left
      (extBarePlaquette_comm_ancZOpt _ _).symm).mul_right
      ((extBarePlaquette_comm_ancZOpt _ _).mul_left (ancZOpt_comm _ _))
  have heq : Finset.univ.noncommProd (fun j : ZMod Ly ↦ extPlaquette (i, j))
      (fun _ _ _ _ _ ↦ extPlaquette_comm _ _) =
      Finset.univ.noncommProd (fun j : ZMod Ly ↦ extBarePlaquette (i, j) * ancZOpt (i, j))
        hprod :=
    Finset.noncommProd_congr rfl (fun j _ ↦ extPlaquette_eq_mul_ancZOpt (i, j)) _
  have hsplit := noncommProd_mul_distrib Finset.univ (fun j : ZMod Ly ↦ extBarePlaquette (i, j))
    (fun j : ZMod Ly ↦ ancZOpt (i, j)) (fun _ _ _ _ _ ↦ extBarePlaquette_comm _ _)
    (fun _ _ _ _ _ ↦ ancZOpt_comm _ _) (fun _ _ _ _ ↦ extBarePlaquette_comm_ancZOpt _ _) hprod
  rw [heq, hsplit, prod_extBarePlaquette_col_eq_one hLx hLy i, one_mul]
  have hcongr := Finset.noncommProd_congr (s₁ := (Finset.univ : Finset (ZMod Ly)))
    (s₂ := insert (0 : ZMod Ly) (Finset.univ.erase 0))
    (f := fun j : ZMod Ly ↦ ancZOpt (Lx := Lx) (Ly := Ly) (i, j))
    (g := fun j : ZMod Ly ↦ ancZOpt (Lx := Lx) (Ly := Ly) (i, j))
    (Finset.insert_erase (Finset.mem_univ (0 : ZMod Ly))).symm
    (fun _ _ ↦ rfl) (fun _ _ _ _ _ ↦ ancZOpt_comm _ _)
  have hrest : (Finset.univ.erase (0 : ZMod Ly)).noncommProd
      (fun j : ZMod Ly ↦ ancZOpt (i, j)) (fun _ _ _ _ _ ↦ ancZOpt_comm _ _) = 1 :=
    Finset.noncommProd_induction _ _ _ (· = 1) (fun _ _ ha hb ↦ by rw [ha, hb, mul_one]) rfl
      fun j hj ↦ ancZOpt_of_notMem (not_or.mpr ⟨hi, (Finset.mem_erase.mp hj).1⟩)
  have hins := hcongr.trans (Finset.noncommProd_insert_of_notMem (Finset.univ.erase (0 : ZMod Ly))
    (0 : ZMod Ly) (fun j : ZMod Ly ↦ ancZOpt (i, j)) (fun _ _ _ _ _ ↦ ancZOpt_comm _ _)
    (Finset.notMem_erase 0 Finset.univ))
  rw [hins, hrest, mul_one, ancZOpt_of_mem (Or.inr rfl)]

private lemma noncommProd_erase_zero_barePlaquette_row (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly)
    (j : ZMod Ly) :
    (Finset.univ.erase (0 : ZMod Lx)).noncommProd (fun i : ZMod Lx ↦ barePlaquette (i, j))
      (fun _ _ _ _ _ ↦ barePlaquette_comm _ _) = barePlaquette (0, j) := by
  have hc := Finset.noncommProd_congr (s₁ := (Finset.univ : Finset (ZMod Lx)))
    (s₂ := insert (0 : ZMod Lx) (Finset.univ.erase 0))
    (f := fun i : ZMod Lx ↦ barePlaquette (Lx := Lx) (Ly := Ly) (i, j))
    (g := fun i : ZMod Lx ↦ barePlaquette (Lx := Lx) (Ly := Ly) (i, j))
    (Finset.insert_erase (Finset.mem_univ (0 : ZMod Lx))).symm
    (fun _ _ ↦ rfl) (fun _ _ _ _ _ ↦ barePlaquette_comm _ _)
  have h1 := hc.trans (Finset.noncommProd_insert_of_notMem _ 0 _ _ (Finset.notMem_erase 0 _))
  rw [prod_barePlaquette_row_eq_one hLx hLy j] at h1
  have h2 := congr_arg (barePlaquette (0, j) * ·) h1.symm
  rwa [mul_one, ← mul_assoc, barePlaquette_mul_self, one_mul] at h2

private lemma noncommProd_erase_zero_barePlaquette_col (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly)
    (i : ZMod Lx) :
    (Finset.univ.erase (0 : ZMod Ly)).noncommProd (fun j : ZMod Ly ↦ barePlaquette (i, j))
      (fun _ _ _ _ _ ↦ barePlaquette_comm _ _) = barePlaquette (i, 0) := by
  have hc := Finset.noncommProd_congr (s₁ := (Finset.univ : Finset (ZMod Ly)))
    (s₂ := insert (0 : ZMod Ly) (Finset.univ.erase 0))
    (f := fun j : ZMod Ly ↦ barePlaquette (Lx := Lx) (Ly := Ly) (i, j))
    (g := fun j : ZMod Ly ↦ barePlaquette (Lx := Lx) (Ly := Ly) (i, j))
    (Finset.insert_erase (Finset.mem_univ (0 : ZMod Ly))).symm
    (fun _ _ ↦ rfl) (fun _ _ _ _ _ ↦ barePlaquette_comm _ _)
  have h1 := hc.trans (Finset.noncommProd_insert_of_notMem _ 0 _ _ (Finset.notMem_erase 0 _))
  rw [prod_barePlaquette_col_eq_one hLx hLy i] at h1
  have h2 := congr_arg (barePlaquette (i, 0) * ·) h1.symm
  rwa [mul_one, ← mul_assoc, barePlaquette_mul_self, one_mul] at h2

private lemma bulk_prod_extPlaquette_eq_extBarePlaquette_zero (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) :
    (Finset.univ.filter (fun q : TorusSite Lx Ly ↦ q.1 ≠ 0 ∧ q.2 ≠ 0)).noncommProd
      extPlaquette (fun _ _ _ _ _ ↦ extPlaquette_comm _ _) = extBarePlaquette (0, 0) := by
  classical
  let Sx : Finset (ZMod Lx) := Finset.univ.erase 0
  let Sy : Finset (ZMod Ly) := Finset.univ.erase 0
  have hS : Finset.univ.filter (fun q : TorusSite Lx Ly ↦ q.1 ≠ 0 ∧ q.2 ≠ 0) = Sx ×ˢ Sy := by
    ext ⟨a, b⟩; simp [Sx, Sy, and_comm]
  have hbare : (Sx ×ˢ Sy).noncommProd barePlaquette
      (fun _ _ _ _ _ ↦ barePlaquette_comm _ _) = barePlaquette (0, 0) := by
    ext ψ x
    have happ := noncommProd_barePlaquette_apply (Sx ×ˢ Sy) id
      (fun _ _ _ _ _ ↦ barePlaquette_comm _ _) ψ x
    let P : TorusSite Lx Ly → ℂ :=
      fun q ↦ ∏ p ∈ plaquetteCorners q, (bitSpin (x (bareIdx p)) : ℂ)
    have hPsq : ∀ q, P q * P q = 1 := fun q ↦ by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun p _ ↦ by norm_cast; exact bitSpin_mul_self _
    have hcol : ∀ i : ZMod Lx, ∏ j ∈ Sy, P (i, j) = P (i, 0) := fun i ↦ by
      have happC := noncommProd_barePlaquette_apply Finset.univ (fun j : ZMod Ly ↦ (i, j))
        (fun _ _ _ _ _ ↦ barePlaquette_comm _ _) (ket x) x
      have h1 := congr_arg (fun v : physSpace Lx Ly ↦ v.ofLp x)
        (DFunLike.congr_fun (prod_barePlaquette_col_eq_one hLx hLy i) (ket x))
      rw [happC] at h1
      change (∏ a : ZMod Ly, P (i, a)) * (ket x).ofLp x = (ket x).ofLp x at h1
      rw [ket_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        mul_one, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : ZMod Ly))] at h1
      have h2 := congr_arg (P (i, 0) * ·) h1
      rwa [← mul_assoc, hPsq (i, 0), one_mul, mul_one] at h2
    have hrow : ∏ i ∈ Sx, P (i, 0) = P (0, 0) := by
      have happR := noncommProd_barePlaquette_apply Finset.univ (fun i : ZMod Lx ↦ (i, 0))
        (fun _ _ _ _ _ ↦ barePlaquette_comm _ _) (ket x) x
      have h1 := congr_arg (fun v : physSpace Lx Ly ↦ v.ofLp x)
        (DFunLike.congr_fun (prod_barePlaquette_row_eq_one hLx hLy 0) (ket x))
      rw [happR] at h1
      change (∏ a : ZMod Lx, P (a, 0)) * (ket x).ofLp x = (ket x).ofLp x at h1
      rw [ket_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        mul_one, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : ZMod Lx))] at h1
      have h2 := congr_arg (P (0, 0) * ·) h1
      rwa [← mul_assoc, hPsq (0, 0), one_mul, mul_one] at h2
    have hcalc : ∏ q ∈ Sx ×ˢ Sy, P q = P (0, 0) := by
      rw [Finset.prod_product]
      exact (Finset.prod_congr rfl fun i _ ↦ hcol i).trans hrow
    have hrhs : (∏ q ∈ Sx ×ˢ Sy, P q) * ψ.ofLp x = (barePlaquette (0, 0) ψ).ofLp x := by
      rw [hcalc, barePlaquette_def, pauliZProd_apply,
        Finset.prod_image (fun a _ b _ h ↦ bareIdx_inj.mp h)]
    exact happ.trans hrhs
  have hcommB : (↑(Sx ×ˢ Sy) : Set (TorusSite Lx Ly)).Pairwise
      (Function.onFun Commute (barePlaquette (Lx := Lx) (Ly := Ly))) :=
    fun _ _ _ _ _ ↦ barePlaquette_comm _ _
  have hmap := Finset.map_noncommProd (Sx ×ˢ Sy) (barePlaquette (Lx := Lx) (Ly := Ly))
    hcommB (physLift Lx Ly)
  have hlift := (congr_arg (physLift Lx Ly) hbare).trans (physLift_barePlaquette (0, 0))
  refine (Finset.noncommProd_congr hS (fun q _ ↦ rfl) _).trans ?_
  refine Eq.trans ?_ (hmap.symm.trans hlift)
  exact Finset.noncommProd_congr rfl (fun q hq ↦ by
    have hq' := Finset.mem_product.mp hq
    have hn : ¬ (q.1 = 0 ∨ q.2 = 0) :=
      not_or.mpr ⟨(Finset.mem_erase.mp hq'.1).1, (Finset.mem_erase.mp hq'.2).1⟩
    rw [extPlaquette_eq_mul_ancZOpt, ancZOpt_of_notMem hn, mul_one, physLift_barePlaquette]) _

/-- Corner product of extended plaquettes recovers `ancZ ⟨(0, 0), Or.inl rfl⟩`
(SM I.A, L1817). -/
theorem corner_prod_extPlaquette_eq_ancZ (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) :
    extPlaquette (0, 0) *
      (Finset.univ.filter (fun q : TorusSite Lx Ly ↦ q.1 ≠ 0 ∧ q.2 ≠ 0)).noncommProd
        extPlaquette (fun _ _ _ _ _ ↦ extPlaquette_comm _ _) =
      ancZ ⟨(0, 0), Or.inl rfl⟩ := by
  rw [bulk_prod_extPlaquette_eq_extBarePlaquette_zero hLx hLy, extPlaquette_eq_mul_ancZOpt,
    ancZOpt_of_mem (Or.inl rfl), (extBarePlaquette_comm_ancZ (0, 0) _).eq,
    mul_assoc, extBarePlaquette_mul_self, mul_one]

lemma extPlaquette_ite_comm (m₁ m₂ : ZMod Lx) (n₁ n₂ : ZMod Ly) :
    Commute (if m₁ ≠ 0 ∧ n₁ ≠ 0 then extPlaquette (Lx := Lx) (Ly := Ly) (m₁, n₁) else 1)
      (if m₂ ≠ 0 ∧ n₂ ≠ 0 then extPlaquette (Lx := Lx) (Ly := Ly) (m₂, n₂) else 1) := by
  split_ifs
  · exact extPlaquette_comm _ _
  · exact Commute.one_right _
  · exact Commute.one_left _
  · exact Commute.one_left _

private noncomputable def extPlaqIteRowProd (m : ZMod Lx) :
    extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly :=
  Finset.univ.noncommProd (fun n : ZMod Ly ↦
    if m ≠ 0 ∧ n ≠ 0 then extPlaquette (Lx := Lx) (Ly := Ly) (m, n) else 1)
    (fun n₁ _ n₂ _ _ ↦ extPlaquette_ite_comm m m n₁ n₂)

private lemma extPlaqIteRowProd_comm (m₁ m₂ : ZMod Lx) :
    Commute (extPlaqIteRowProd (Lx := Lx) (Ly := Ly) m₁) (extPlaqIteRowProd m₂) :=
  (Finset.noncommProd_commute Finset.univ
    (fun n : ZMod Ly ↦ if m₁ ≠ 0 ∧ n ≠ 0 then extPlaquette (Lx := Lx) (Ly := Ly) (m₁, n) else 1)
    (fun n₁ _ n₂ _ _ ↦ extPlaquette_ite_comm m₁ m₁ n₁ n₂)
    (extPlaqIteRowProd m₂) fun n₁ _ ↦
      (Finset.noncommProd_commute Finset.univ
        (fun n : ZMod Ly ↦
          if m₂ ≠ 0 ∧ n ≠ 0 then extPlaquette (Lx := Lx) (Ly := Ly) (m₂, n) else 1)
        (fun n₁' _ n₂' _ _ ↦ extPlaquette_ite_comm m₂ m₂ n₁' n₂') _ fun n₂ _ ↦
        extPlaquette_ite_comm m₁ m₂ n₁ n₂).symm).symm

/-- Nested-product formulation of `corner_prod_extPlaquette_eq_ancZ`. -/
theorem corner_nestedProd_extPlaquette_eq_ancZ (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) :
    extPlaquette (0, 0) *
      Finset.univ.noncommProd (fun m : ZMod Lx ↦
        Finset.univ.noncommProd (fun n : ZMod Ly ↦
          if m ≠ 0 ∧ n ≠ 0 then extPlaquette (m, n) else 1)
          (fun n₁ _ n₂ _ _ ↦ extPlaquette_ite_comm m m n₁ n₂))
        (fun m₁ _ m₂ _ _ ↦
          (Finset.noncommProd_commute Finset.univ (fun n : ZMod Ly ↦
              if m₁ ≠ 0 ∧ n ≠ 0 then extPlaquette (Lx := Lx) (Ly := Ly) (m₁, n) else 1)
            (fun n₁ _ n₂ _ _ ↦ extPlaquette_ite_comm m₁ m₁ n₁ n₂) _ fun n₁ _ ↦
              (Finset.noncommProd_commute Finset.univ (fun n : ZMod Ly ↦
                  if m₂ ≠ 0 ∧ n ≠ 0 then extPlaquette (Lx := Lx) (Ly := Ly) (m₂, n) else 1)
                (fun n₁' _ n₂' _ _ ↦ extPlaquette_ite_comm m₂ m₂ n₁' n₂') _ fun n₂ _ ↦
                extPlaquette_ite_comm m₁ m₂ n₁ n₂).symm).symm) =
      ancZ ⟨(0, 0), Or.inl rfl⟩ := by
  classical
  have hrow : ∀ m : ZMod Lx, extPlaqIteRowProd (Lx := Lx) (Ly := Ly) m =
      if m = 0 then 1 else (Finset.univ.erase (0 : ZMod Ly)).noncommProd
        (fun n ↦ extPlaquette (m, n)) (fun _ _ _ _ _ ↦ extPlaquette_comm _ _) := fun m ↦ by
    unfold extPlaqIteRowProd
    by_cases hm : m = 0
    · simp only [hm, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
      exact Finset.noncommProd_induction Finset.univ
        (fun _ : ZMod Ly ↦ (1 : extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)) _
        (fun (T : extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) ↦ T = 1)
        (fun _ _ ha hb ↦ by rw [ha, hb, mul_one]) rfl fun _ _ ↦ rfl
    · simp only [hm, ↓reduceIte]
      have hc : Finset.univ.noncommProd (fun n : ZMod Ly ↦
            if m ≠ 0 ∧ n ≠ 0 then extPlaquette (Lx := Lx) (Ly := Ly) (m, n) else 1)
          (fun n₁ _ n₂ _ _ ↦ extPlaquette_ite_comm m m n₁ n₂) =
          (insert (0 : ZMod Ly) (Finset.univ.erase 0)).noncommProd (fun n : ZMod Ly ↦
            if m ≠ 0 ∧ n ≠ 0 then extPlaquette (Lx := Lx) (Ly := Ly) (m, n) else 1)
          (fun n₁ _ n₂ _ _ ↦ extPlaquette_ite_comm m m n₁ n₂) :=
        Finset.noncommProd_congr (Finset.insert_erase (Finset.mem_univ (0 : ZMod Ly))).symm
          (fun _ _ ↦ rfl) _
      have hins := hc.trans (Finset.noncommProd_insert_of_notMem (Finset.univ.erase (0 : ZMod Ly))
        (0 : ZMod Ly) (fun n : ZMod Ly ↦
          if m ≠ 0 ∧ n ≠ 0 then extPlaquette (Lx := Lx) (Ly := Ly) (m, n) else 1)
        (fun n₁ _ n₂ _ _ ↦ extPlaquette_ite_comm m m n₁ n₂) (Finset.notMem_erase 0 _))
      rw [hins]; simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, one_mul]
      exact Finset.noncommProd_congr rfl (fun n hn ↦ by simp [hm, (Finset.mem_erase.mp hn).1]) _
  have hPcomm : ∀ m₁ m₂ : ZMod Lx, Commute
      ((Finset.univ.erase (0 : ZMod Ly)).noncommProd
        (fun n ↦ extPlaquette (Lx := Lx) (Ly := Ly) (m₁, n))
        (fun _ _ _ _ _ ↦ extPlaquette_comm _ _))
      ((Finset.univ.erase (0 : ZMod Ly)).noncommProd
        (fun n ↦ extPlaquette (Lx := Lx) (Ly := Ly) (m₂, n))
        (fun _ _ _ _ _ ↦ extPlaquette_comm _ _)) := fun m₁ m₂ ↦
    (Finset.noncommProd_commute (Finset.univ.erase (0 : ZMod Ly))
      (fun n ↦ extPlaquette (Lx := Lx) (Ly := Ly) (m₁, n)) _ _ fun n₁ _ ↦
        (Finset.noncommProd_commute (Finset.univ.erase (0 : ZMod Ly))
          (fun n ↦ extPlaquette (Lx := Lx) (Ly := Ly) (m₂, n)) _ _ fun n₂ _ ↦
            extPlaquette_comm _ _).symm).symm
  have hcommR : (↑(Finset.univ : Finset (ZMod Lx)) : Set (ZMod Lx)).Pairwise
      (Function.onFun Commute fun m : ZMod Lx ↦ if m = 0 then 1 else
        (Finset.univ.erase (0 : ZMod Ly)).noncommProd (fun n ↦ extPlaquette (m, n))
          (fun _ _ _ _ _ ↦ extPlaquette_comm _ _)) := fun m₁ _ m₂ _ _ ↦ by
    dsimp only [Function.onFun]; split_ifs
    · exact Commute.one_left _
    · exact Commute.one_left _
    · exact Commute.one_right _
    · exact hPcomm m₁ m₂
  change extPlaquette (0, 0) * Finset.univ.noncommProd (extPlaqIteRowProd (Lx := Lx) (Ly := Ly))
      (fun m₁ _ m₂ _ _ ↦ extPlaqIteRowProd_comm m₁ m₂) = ancZ ⟨(0, 0), Or.inl rfl⟩
  have hcg : Finset.univ.noncommProd (extPlaqIteRowProd (Lx := Lx) (Ly := Ly))
      (fun m₁ _ m₂ _ _ ↦ extPlaqIteRowProd_comm m₁ m₂) =
      Finset.univ.noncommProd (fun m : ZMod Lx ↦ if m = 0 then 1 else
        (Finset.univ.erase (0 : ZMod Ly)).noncommProd (fun n ↦ extPlaquette (m, n))
          (fun _ _ _ _ _ ↦ extPlaquette_comm _ _)) hcommR :=
    Finset.noncommProd_congr rfl (fun m _ ↦ hrow m) _
  have hc := Finset.noncommProd_congr
    (Finset.insert_erase (Finset.mem_univ (0 : ZMod Lx))).symm (fun _ _ ↦ rfl) hcommR
  have hins := hc.trans (Finset.noncommProd_insert_of_notMem (Finset.univ.erase (0 : ZMod Lx))
    (0 : ZMod Lx) (fun m : ZMod Lx ↦ if m = 0 then 1 else
      (Finset.univ.erase (0 : ZMod Ly)).noncommProd (fun n ↦ extPlaquette (m, n))
        (fun _ _ _ _ _ ↦ extPlaquette_comm _ _))
    (fun _ _ _ _ hne ↦ hcommR (Finset.mem_univ _) (Finset.mem_univ _) hne)
    (Finset.notMem_erase 0 _))
  rw [hcg, hins]; simp only [↓reduceIte, one_mul]
  have hcommIn : ∀ m : ZMod Lx, (↑(Finset.univ.erase (0 : ZMod Ly)) : Set (ZMod Ly)).Pairwise
      (Function.onFun Commute fun n ↦ barePlaquette (Lx := Lx) (Ly := Ly) (m, n)) :=
    fun _ _ _ _ _ _ ↦ barePlaquette_comm _ _
  have hcommOut : (↑(Finset.univ.erase (0 : ZMod Lx)) : Set (ZMod Lx)).Pairwise
      (Function.onFun Commute fun m ↦ (Finset.univ.erase (0 : ZMod Ly)).noncommProd
        (fun n ↦ barePlaquette (Lx := Lx) (Ly := Ly) (m, n)) (hcommIn m)) := fun _ _ _ _ _ ↦
    (Finset.noncommProd_commute _ _ _ _ fun _ _ ↦
      (Finset.noncommProd_commute _ _ _ _ fun _ _ ↦ barePlaquette_comm _ _).symm).symm
  have h1 : (Finset.univ.erase (0 : ZMod Lx)).noncommProd (fun m ↦ if m = 0 then 1 else
      (Finset.univ.erase (0 : ZMod Ly)).noncommProd (fun n ↦ extPlaquette (m, n))
        (fun _ _ _ _ _ ↦ extPlaquette_comm _ _))
        (fun _ _ _ _ hne ↦ hcommR (Finset.mem_univ _) (Finset.mem_univ _) hne) =
      physLift Lx Ly ((Finset.univ.erase (0 : ZMod Lx)).noncommProd
        (fun m ↦ (Finset.univ.erase (0 : ZMod Ly)).noncommProd
          (fun n ↦ barePlaquette (m, n)) (hcommIn m)) hcommOut) := by
    have hmapO := Finset.map_noncommProd (Finset.univ.erase (0 : ZMod Lx))
      (fun m ↦ (Finset.univ.erase (0 : ZMod Ly)).noncommProd
        (fun n ↦ barePlaquette (m, n)) (hcommIn m)) hcommOut (physLift Lx Ly)
    refine Eq.trans ?_ hmapO.symm
    refine Finset.noncommProd_congr rfl (fun m hm ↦ ?_) _
    have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
    have hmapI := Finset.map_noncommProd (Finset.univ.erase (0 : ZMod Ly))
      (fun n ↦ barePlaquette (m, n)) (hcommIn m) (physLift Lx Ly)
    simp only [hm0, ↓reduceIte]; refine Eq.trans ?_ hmapI.symm
    exact Finset.noncommProd_congr rfl (fun n hn ↦ by
      rw [extPlaquette_eq_mul_ancZOpt,
        ancZOpt_of_notMem (not_or.mpr ⟨hm0, (Finset.mem_erase.mp hn).1⟩),
        mul_one, physLift_barePlaquette]) _
  have hcol : (Finset.univ.erase (0 : ZMod Lx)).noncommProd
      (fun m ↦ (Finset.univ.erase (0 : ZMod Ly)).noncommProd
        (fun n ↦ barePlaquette (m, n)) (hcommIn m)) hcommOut = barePlaquette (0, 0) :=
    (Finset.noncommProd_congr rfl (fun m _ ↦
      noncommProd_erase_zero_barePlaquette_col hLx hLy m) _).trans
      (noncommProd_erase_zero_barePlaquette_row hLx hLy 0)
  rw [h1, hcol, physLift_barePlaquette, extPlaquette_eq_mul_ancZOpt, ancZOpt_of_mem (Or.inl rfl),
    (extBarePlaquette_comm_ancZ (0, 0) _).eq, mul_assoc, extBarePlaquette_mul_self, mul_one]

lemma ancZ_mem_extBondAlgebra (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (s : BoundarySite Lx Ly) :
    ancZ s ∈ extBondAlgebra Lx Ly := by
  rcases s with ⟨⟨i, j⟩, hij⟩
  by_cases hi : i = 0
  · subst hi; by_cases hj : j = 0
    · subst hj; rw [← corner_prod_extPlaquette_eq_ancZ hLx hLy]
      exact mul_mem (extPlaquette_mem_extBondAlgebra (0, 0))
        (Finset.noncommProd_induction _ _ _ (· ∈ extBondAlgebra Lx Ly)
          (fun _ _ ha hb ↦ mul_mem ha hb) (one_mem _)
          (fun q _ ↦ extPlaquette_mem_extBondAlgebra (Lx := Lx) (Ly := Ly) q))
    · rw [← row_prod_extPlaquette_eq_ancZ hLx hLy hj]
      exact Finset.noncommProd_induction _ _ _ (· ∈ extBondAlgebra Lx Ly)
        (fun _ _ ha hb ↦ mul_mem ha hb) (one_mem _)
        (fun k _ ↦ extPlaquette_mem_extBondAlgebra (Lx := Lx) (Ly := Ly) (k, j))
  · have hj : j = 0 := hij.resolve_left hi; subst hj
    rw [← col_prod_extPlaquette_eq_ancZ hLx hLy hi]
    exact Finset.noncommProd_induction _ _ _ (· ∈ extBondAlgebra Lx Ly)
      (fun _ _ ha hb ↦ mul_mem ha hb) (one_mem _)
      (fun k _ ↦ extPlaquette_mem_extBondAlgebra (Lx := Lx) (Ly := Ly) (i, k))

lemma ancZOpt_mem_extBondAlgebra (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (q : TorusSite Lx Ly) :
    ancZOpt q ∈ extBondAlgebra Lx Ly := by
  by_cases h : q.1 = 0 ∨ q.2 = 0
  · rw [ancZOpt_of_mem h]; exact ancZ_mem_extBondAlgebra hLx hLy ⟨q, h⟩
  · rw [ancZOpt_of_notMem h]; exact one_mem _

lemma extBarePlaquette_mem_extBondAlgebra (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (q : TorusSite Lx Ly) :
    extBarePlaquette q ∈ extBondAlgebra Lx Ly := by
  have heq : extBarePlaquette q = extPlaquette q * ancZOpt q := by
    rw [extPlaquette_eq_mul_ancZOpt, mul_assoc, ancZOpt_mul_self, mul_one]
  rw [heq]; exact mul_mem (extPlaquette_mem_extBondAlgebra q) (ancZOpt_mem_extBondAlgebra hLx hLy q)

lemma extEtaRow_eq_noncommProd (j : ZMod Ly) :
    extEtaRow (Lx := Lx) j = Finset.univ.noncommProd (fun i : ZMod Lx ↦ extX (i, j))
      (fun _ _ _ _ _ ↦ extX_comm _ _) := by
  rw [extEtaRow_def, pauliXProd_eq_noncommProd,
    noncommProd_image Finset.univ (fun i : ZMod Lx ↦ physIdx (i, j))
      (fun a b h ↦ (Prod.ext_iff.mp (physIdx_inj.mp h)).1) pauliXOp
      (fun a _ b _ _ ↦ pauliXOp_commute a b)]
  exact Finset.noncommProd_congr rfl (fun i _ ↦ (extX_def (i, j)).symm) _

lemma extEtaCol_eq_noncommProd (i : ZMod Lx) :
    extEtaCol (Ly := Ly) i = Finset.univ.noncommProd (fun j : ZMod Ly ↦ extX (i, j))
      (fun _ _ _ _ _ ↦ extX_comm _ _) := by
  rw [extEtaCol_def, pauliXProd_eq_noncommProd,
    noncommProd_image Finset.univ (fun j : ZMod Ly ↦ physIdx (i, j))
      (fun a b h ↦ (Prod.ext_iff.mp (physIdx_inj.mp h)).2) pauliXOp
      (fun a _ b _ _ ↦ pauliXOp_commute a b)]
  exact Finset.noncommProd_congr rfl (fun j _ ↦ (extX_def (i, j)).symm) _

lemma extEtaRow_mem_extBondAlgebra (j : ZMod Ly) :
    extEtaRow (Lx := Lx) j ∈ extBondAlgebra Lx Ly := by
  rw [extEtaRow_eq_noncommProd]
  exact Finset.noncommProd_induction _ _ _ (· ∈ extBondAlgebra Lx Ly)
    (fun _ _ ha hb ↦ mul_mem ha hb) (one_mem _)
    (fun i _ ↦ extX_mem_extBondAlgebra (Lx := Lx) (Ly := Ly) (i, j))

lemma extEtaCol_mem_extBondAlgebra (i : ZMod Lx) :
    extEtaCol (Ly := Ly) i ∈ extBondAlgebra Lx Ly := by
  rw [extEtaCol_eq_noncommProd]
  exact Finset.noncommProd_induction _ _ _ (· ∈ extBondAlgebra Lx Ly)
    (fun _ _ ha hb ↦ mul_mem ha hb) (one_mem _)
    (fun j _ ↦ extX_mem_extBondAlgebra (Lx := Lx) (Ly := Ly) (i, j))

lemma extXuMooreHam_mem_extBondAlgebra (g : ℝ) :
    extXuMooreHam (Lx := Lx) (Ly := Ly) g ∈ extBondAlgebra Lx Ly := by
  rw [extXuMooreHam_def]
  exact sum_mem fun q _ ↦ add_mem (SMulMemClass.smul_mem _ (extPlaquette_mem_extBondAlgebra q))
    (SMulMemClass.smul_mem _ (extX_mem_extBondAlgebra q))

lemma ancZ_comm_extBondAlgebra (s : BoundarySite Lx Ly) :
    ∀ A ∈ extBondAlgebra Lx Ly, Commute (ancZ s) A := by
  intro A hA
  refine StarAlgebra.adjoin_induction ?_ ?_ ?_ ?_ ?_ hA
  · rintro _ (⟨q, rfl⟩ | ⟨q, rfl⟩)
    · exact ancZ_comm_extPlaquette s q
    · exact ancZ_comm_extX s q
  · intro r; exact Algebra.commute_algebraMap_right r (ancZ s)
  · intro _ _ _ _ hx hy; exact hx.add_right hy
  · intro _ _ _ _ hx hy; exact hx.mul_right hy
  · intro _ _ hx
    have hs := congrArg star hx.eq
    simp only [star_mul, star_ancZ] at hs; exact hs.symm

lemma extEtaRow_comm_extBondAlgebra (hLx : 2 ≤ Lx) (j : ZMod Ly) :
    ∀ A ∈ extBondAlgebra Lx Ly, Commute (extEtaRow (Lx := Lx) j) A := by
  intro A hA
  refine StarAlgebra.adjoin_induction ?_ ?_ ?_ ?_ ?_ hA
  · rintro _ (⟨q, rfl⟩ | ⟨q, rfl⟩)
    · exact extEtaRow_comm_extPlaquette hLx j q
    · exact extEtaRow_comm_extX j q
  · intro r; exact Algebra.commute_algebraMap_right r (extEtaRow j)
  · intro _ _ _ _ hx hy; exact hx.add_right hy
  · intro _ _ _ _ hx hy; exact hx.mul_right hy
  · intro _ _ hx
    have hs := congrArg star hx.eq
    simp only [star_mul, star_extEtaRow] at hs; exact hs.symm

lemma extEtaCol_comm_extBondAlgebra (hLy : 2 ≤ Ly) (i : ZMod Lx) :
    ∀ A ∈ extBondAlgebra Lx Ly, Commute (extEtaCol (Ly := Ly) i) A := by
  intro A hA
  refine StarAlgebra.adjoin_induction ?_ ?_ ?_ ?_ ?_ hA
  · rintro _ (⟨q, rfl⟩ | ⟨q, rfl⟩)
    · exact extEtaCol_comm_extPlaquette hLy i q
    · exact extEtaCol_comm_extX i q
  · intro r; exact Algebra.commute_algebraMap_right r (extEtaCol i)
  · intro _ _ _ _ hx hy; exact hx.add_right hy
  · intro _ _ _ _ hx hy; exact hx.mul_right hy
  · intro _ _ hx
    have hs := congrArg star hx.eq
    simp only [star_mul, star_extEtaCol] at hs; exact hs.symm

end ExtBondResults

/-- Image of the corner ancilla `ancZ ⟨(0, 0), Or.inl rfl⟩` under $\Phi_{\sf XM}$ (L1817):
$X_{(0,0)} \prod_{m=1}^{L_x - 1} \prod_{n=1}^{L_y - 1} X_{(m,n)}$. -/
noncomputable def cornerSymmOp (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly :=
  extX (0, 0) *
    (Finset.univ.filter (fun q : TorusSite Lx Ly ↦ q.1 ≠ 0 ∧ q.2 ≠ 0)).noncommProd
      extX (fun _ _ _ _ _ ↦ extX_comm _ _)

lemma cornerSymmOp_def (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    cornerSymmOp Lx Ly = extX (0, 0) *
      (Finset.univ.filter (fun q : TorusSite Lx Ly ↦ q.1 ≠ 0 ∧ q.2 ≠ 0)).noncommProd
        extX (fun _ _ _ _ _ ↦ extX_comm _ _) := by rfl

variable {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]

/-- Corner symmetry operator as a product of subsystem symmetries
`extEtaRow 0 * ∏_{i ≠ 0} extEtaCol i` (validating L1906). -/
lemma cornerSymmOp_eq_etaProd :
    cornerSymmOp Lx Ly = extEtaRow (Lx := Lx) 0 *
      (Finset.univ.erase (0 : ZMod Lx)).noncommProd
        (fun i ↦ extEtaCol (Ly := Ly) i) (fun _ _ _ _ _ ↦ extEtaCol_comm _ _) := by
  classical
  have h1 : cornerSymmOp Lx Ly =
      pauliXProd (Finset.univ.filter (fun q : TorusSite Lx Ly ↦ q = (0, 0) ∨ (q.1 ≠ 0 ∧ q.2 ≠ 0))
        |>.image physIdx) := by
    have hS : (Finset.univ.filter (fun q : TorusSite Lx Ly ↦ q.1 ≠ 0 ∧ q.2 ≠ 0)).noncommProd
        extX (fun _ _ _ _ _ ↦ extX_comm _ _) =
        pauliXProd ((Finset.univ.filter (fun q : TorusSite Lx Ly ↦ q.1 ≠ 0 ∧ q.2 ≠ 0)).image
          physIdx) := by
      have himg := noncommProd_image
        (Finset.univ.filter (fun q : TorusSite Lx Ly ↦ q.1 ≠ 0 ∧ q.2 ≠ 0))
        (physIdx (Lx := Lx) (Ly := Ly)) (physIdx_injective Lx Ly) pauliXOp
        (fun a _ b _ _ ↦ pauliXOp_commute a b)
      rw [pauliXProd_eq_noncommProd]
      exact (Finset.noncommProd_congr rfl (fun q _ ↦ extX_def q) _).trans himg.symm
    rw [cornerSymmOp_def, extX_def, ← pauliXProd_singleton, hS, pauliXProd_mul]
    congr 1; ext k
    simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (⟨rfl, _⟩ | ⟨⟨q, hq, rfl⟩, _⟩)
      · exact ⟨(0, 0), Or.inl rfl, rfl⟩
      · exact ⟨q, Or.inr hq, rfl⟩
    · rintro ⟨q, rfl | hq, rfl⟩
      · left; exact ⟨rfl, fun ⟨p, hp, hp0⟩ ↦ by
          have := physIdx_inj.mp hp0; subst this; exact hp.1 rfl⟩
      · right; exact ⟨⟨q, hq, rfl⟩, fun h0 ↦ by
          have := physIdx_inj.mp h0; rw [this] at hq; exact hq.1 rfl⟩
  have hcol : ∀ (S : Finset (ZMod Lx))
      (hS : (↑S : Set (ZMod Lx)).Pairwise (Function.onFun Commute (extEtaCol (Ly := Ly)))),
      S.noncommProd (extEtaCol (Ly := Ly)) hS =
        pauliXProd (S.biUnion (fun i ↦ Finset.univ.image (fun j : ZMod Ly ↦ physIdx (i, j)))) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => rw [Finset.noncommProd_empty, Finset.biUnion_empty, pauliXProd_empty]
    | insert i S hi ih =>
        rw [Finset.noncommProd_insert_of_notMem S i _ hS hi,
          ih (hS.mono (Finset.subset_insert i S)), extEtaCol_def, pauliXProd_mul,
          Finset.biUnion_insert]
        congr 1
        refine Disjoint.symmDiff_eq_sup (Finset.disjoint_left.mpr fun k hk1 hk2 ↦ ?_)
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hk1
        simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and] at hk2
        rcases hk1 with ⟨j₁, rfl⟩; rcases hk2 with ⟨i', hi', j₂, h'⟩
        rw [physIdx_inj, Prod.ext_iff] at h'
        have hi'eq : i' = i := h'.1
        exact hi (hi'eq ▸ hi')
  have hc := hcol (Finset.univ.erase (0 : ZMod Lx)) (fun _ _ _ _ _ ↦ extEtaCol_comm _ _)
  rw [h1, extEtaRow_def, hc, pauliXProd_mul]
  congr 1; ext k
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_symmDiff,
    Finset.mem_biUnion, Finset.mem_erase]
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    simp only [physIdx_inj, Prod.ext_iff]
    rcases hab with ⟨rfl, rfl⟩ | ⟨ha, hb⟩
    · left; exact ⟨⟨0, rfl, rfl⟩, fun ⟨_, hi, _, hij⟩ ↦ hi.1 hij.1⟩
    · right; exact ⟨⟨a, ⟨ha, trivial⟩, b, rfl, rfl⟩, fun ⟨_, _, hjb⟩ ↦ hb hjb.symm⟩
  · rintro (⟨⟨i, hij⟩, hnot⟩ | ⟨⟨i, hi, j, hj⟩, hnot⟩)
    · have hp : k = physIdx (i, 0) := by simpa using hij.symm
      subst hp
      by_cases hi0 : i = 0
      · subst hi0; exact ⟨(0, 0), Or.inl rfl, rfl⟩
      · exact False.elim (hnot ⟨i, ⟨hi0, trivial⟩, 0, rfl⟩)
    · have hp : k = physIdx (i, j) := by simpa using hj.symm
      subst hp
      exact ⟨(i, j), Or.inr ⟨hi.1, fun hj0 ↦ hnot ⟨i, hj0 ▸ rfl⟩⟩, rfl⟩

lemma cornerSymmOp_comm_extBondAlgebra (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) :
    ∀ A ∈ extBondAlgebra Lx Ly, Commute (cornerSymmOp Lx Ly) A := by
  intro A hA
  rw [cornerSymmOp_eq_etaProd]
  exact (extEtaRow_comm_extBondAlgebra hLx 0 A hA).mul_left
    (Finset.noncommProd_induction _ _ _ (fun m ↦ Commute m A)
      (fun _ _ ha hb ↦ ha.mul_left hb) (Commute.one_left _)
      (fun i _ ↦ extEtaCol_comm_extBondAlgebra hLy i A hA))

lemma cornerSymmOp_comm_extXuMooreHam (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (g : ℝ) :
    Commute (cornerSymmOp Lx Ly) (extXuMooreHam g) :=
  cornerSymmOp_comm_extBondAlgebra hLx hLy _ (extXuMooreHam_mem_extBondAlgebra g)

lemma cornerSymmOp_mem_extBondAlgebra : cornerSymmOp Lx Ly ∈ extBondAlgebra Lx Ly := by
  rw [cornerSymmOp_def]
  exact mul_mem (extX_mem_extBondAlgebra (0, 0))
    (Finset.noncommProd_induction _ _ _ (· ∈ extBondAlgebra Lx Ly)
      (fun _ _ ha hb ↦ mul_mem ha hb) (one_mem _)
      (fun q _ ↦ extX_mem_extBondAlgebra (Lx := Lx) (Ly := Ly) q))

/-- **SM I.A Consistency Check (L1815–1817)**: any algebra endomorphism mapping
`extPlaquette q ↦ extX q` maps boundary ancillas `ancZ (0, j)`, `ancZ (i, 0)`, and `ancZ (0, 0)`
to `extEtaRow j`, `extEtaCol i`, and `cornerSymmOp`. -/
theorem map_ancZ_of_extAut (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly)
    (Φ : (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) →ₐ[ℂ] (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly))
    (hP : ∀ q, Φ (extPlaquette q) = extX q) :
    (∀ j : ZMod Ly, j ≠ 0 → Φ (ancZ ⟨(0, j), Or.inl rfl⟩) = extEtaRow j) ∧
    (∀ i : ZMod Lx, i ≠ 0 → Φ (ancZ ⟨(i, 0), Or.inr rfl⟩) = extEtaCol i) ∧
    Φ (ancZ ⟨(0, 0), Or.inl rfl⟩) = cornerSymmOp Lx Ly := by
  refine ⟨fun j hj ↦ ?_, fun i hi ↦ ?_, ?_⟩
  · have hcomm : (↑(Finset.univ : Finset (ZMod Lx)) : Set (ZMod Lx)).Pairwise
        (Function.onFun Commute fun k ↦ extPlaquette (Lx := Lx) (Ly := Ly) (k, j)) :=
      fun _ _ _ _ _ ↦ extPlaquette_comm _ _
    have hmap := Finset.map_noncommProd (Finset.univ : Finset (ZMod Lx))
      (fun k ↦ extPlaquette (Lx := Lx) (Ly := Ly) (k, j)) hcomm Φ
    rw [← row_prod_extPlaquette_eq_ancZ hLx hLy hj, extEtaRow_eq_noncommProd]
    exact hmap.trans (Finset.noncommProd_congr rfl (fun k _ ↦ hP (k, j)) _)
  · have hcomm : (↑(Finset.univ : Finset (ZMod Ly)) : Set (ZMod Ly)).Pairwise
        (Function.onFun Commute fun k ↦ extPlaquette (Lx := Lx) (Ly := Ly) (i, k)) :=
      fun _ _ _ _ _ ↦ extPlaquette_comm _ _
    have hmap := Finset.map_noncommProd (Finset.univ : Finset (ZMod Ly))
      (fun k ↦ extPlaquette (Lx := Lx) (Ly := Ly) (i, k)) hcomm Φ
    rw [← col_prod_extPlaquette_eq_ancZ hLx hLy hi, extEtaCol_eq_noncommProd]
    exact hmap.trans (Finset.noncommProd_congr rfl (fun k _ ↦ hP (i, k)) _)
  · have hcomm : (↑(Finset.univ.filter (fun q : TorusSite Lx Ly ↦ q.1 ≠ 0 ∧ q.2 ≠ 0)) :
        Set (TorusSite Lx Ly)).Pairwise
        (Function.onFun Commute (extPlaquette (Lx := Lx) (Ly := Ly))) :=
      fun _ _ _ _ _ ↦ extPlaquette_comm _ _
    have hmap := Finset.map_noncommProd
      (Finset.univ.filter (fun q : TorusSite Lx Ly ↦ q.1 ≠ 0 ∧ q.2 ≠ 0))
      (extPlaquette (Lx := Lx) (Ly := Ly)) hcomm Φ
    rw [← corner_prod_extPlaquette_eq_ancZ hLx hLy, map_mul, hP (0, 0), cornerSymmOp_def]
    exact congrArg (extX (0, 0) * ·) (hmap.trans (Finset.noncommProd_congr rfl (fun q _ ↦ hP q) _))

/-- **SM I.A Boundary Plaquette Consistency Checks (L1894–1896 and repaired L1904)**:
action of `Φ` on boundary bare plaquettes and dressed boundary plaquettes. -/
theorem map_extBarePlaquette_boundary_of_extAut (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly)
    (Φ : (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) →ₐ[ℂ] (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly))
    (hP : ∀ q, Φ (extPlaquette q) = extX q) :
    (∀ j : ZMod Ly, j ≠ 0 → Φ (extBarePlaquette (0, j)) =
      (Finset.univ.erase (0 : ZMod Lx)).noncommProd (fun i ↦ extX (i, j))
        (fun _ _ _ _ _ ↦ extX_comm _ _)) ∧
    (∀ i : ZMod Lx, i ≠ 0 → Φ (extBarePlaquette (i, 0)) =
      (Finset.univ.erase (0 : ZMod Ly)).noncommProd (fun j ↦ extX (i, j))
        (fun _ _ _ _ _ ↦ extX_comm _ _)) ∧
    (Φ (extBarePlaquette (0, 0)) =
      (Finset.univ.filter (fun q : TorusSite Lx Ly ↦ q.1 ≠ 0 ∧ q.2 ≠ 0)).noncommProd
        extX (fun _ _ _ _ _ ↦ extX_comm _ _)) ∧
    (∀ q : TorusSite Lx Ly, ∀ hq : q.1 = 0 ∨ q.2 = 0,
      Φ (extBarePlaquette q * ancZ ⟨q, hq⟩) = extX q) := by
  refine ⟨fun j hj ↦ ?_, fun i hi ↦ ?_, ?_, fun q hq ↦ ?_⟩
  · have hcommB : (↑(Finset.univ.erase (0 : ZMod Lx)) : Set (ZMod Lx)).Pairwise
        (Function.onFun Commute fun i ↦ barePlaquette (Lx := Lx) (Ly := Ly) (i, j)) :=
      fun _ _ _ _ _ ↦ barePlaquette_comm _ _
    have hmapL := Finset.map_noncommProd (Finset.univ.erase (0 : ZMod Lx))
      (fun i ↦ barePlaquette (Lx := Lx) (Ly := Ly) (i, j)) hcommB (physLift Lx Ly)
    have hcommE : (↑(Finset.univ.erase (0 : ZMod Lx)) : Set (ZMod Lx)).Pairwise
        (Function.onFun Commute fun i ↦ extPlaquette (Lx := Lx) (Ly := Ly) (i, j)) :=
      fun _ _ _ _ _ ↦ extPlaquette_comm _ _
    have hb : extBarePlaquette (0, j) =
        (Finset.univ.erase (0 : ZMod Lx)).noncommProd (fun i ↦ extPlaquette (i, j)) hcommE := by
      refine (physLift_barePlaquette (0, j)).symm.trans ?_
      rw [← noncommProd_erase_zero_barePlaquette_row hLx hLy j]
      refine hmapL.trans (Finset.noncommProd_congr rfl (fun i hi ↦ ?_) _)
      rw [extPlaquette_eq_mul_ancZOpt,
        ancZOpt_of_notMem (not_or.mpr ⟨(Finset.mem_erase.mp hi).1, hj⟩),
        mul_one, physLift_barePlaquette]
    have hmapP := Finset.map_noncommProd (Finset.univ.erase (0 : ZMod Lx))
      (fun i ↦ extPlaquette (Lx := Lx) (Ly := Ly) (i, j)) hcommE Φ
    rw [hb]
    exact hmapP.trans (Finset.noncommProd_congr rfl (fun i _ ↦ hP (i, j)) _)
  · have hcommB : (↑(Finset.univ.erase (0 : ZMod Ly)) : Set (ZMod Ly)).Pairwise
        (Function.onFun Commute fun j ↦ barePlaquette (Lx := Lx) (Ly := Ly) (i, j)) :=
      fun _ _ _ _ _ ↦ barePlaquette_comm _ _
    have hmapL := Finset.map_noncommProd (Finset.univ.erase (0 : ZMod Ly))
      (fun j ↦ barePlaquette (Lx := Lx) (Ly := Ly) (i, j)) hcommB (physLift Lx Ly)
    have hcommE : (↑(Finset.univ.erase (0 : ZMod Ly)) : Set (ZMod Ly)).Pairwise
        (Function.onFun Commute fun j ↦ extPlaquette (Lx := Lx) (Ly := Ly) (i, j)) :=
      fun _ _ _ _ _ ↦ extPlaquette_comm _ _
    have hb : extBarePlaquette (i, 0) =
        (Finset.univ.erase (0 : ZMod Ly)).noncommProd (fun j ↦ extPlaquette (i, j)) hcommE := by
      refine (physLift_barePlaquette (i, 0)).symm.trans ?_
      rw [← noncommProd_erase_zero_barePlaquette_col hLx hLy i]
      refine hmapL.trans (Finset.noncommProd_congr rfl (fun j hj ↦ ?_) _)
      rw [extPlaquette_eq_mul_ancZOpt,
        ancZOpt_of_notMem (not_or.mpr ⟨hi, (Finset.mem_erase.mp hj).1⟩),
        mul_one, physLift_barePlaquette]
    have hmapP := Finset.map_noncommProd (Finset.univ.erase (0 : ZMod Ly))
      (fun j ↦ extPlaquette (Lx := Lx) (Ly := Ly) (i, j)) hcommE Φ
    rw [hb]
    exact hmapP.trans (Finset.noncommProd_congr rfl (fun j _ ↦ hP (i, j)) _)
  · have hcommE : (↑(Finset.univ.filter (fun q : TorusSite Lx Ly ↦ q.1 ≠ 0 ∧ q.2 ≠ 0)) :
        Set (TorusSite Lx Ly)).Pairwise
        (Function.onFun Commute (extPlaquette (Lx := Lx) (Ly := Ly))) :=
      fun _ _ _ _ _ ↦ extPlaquette_comm _ _
    have hmap := Finset.map_noncommProd
      (Finset.univ.filter (fun q : TorusSite Lx Ly ↦ q.1 ≠ 0 ∧ q.2 ≠ 0))
      (extPlaquette (Lx := Lx) (Ly := Ly)) hcommE Φ
    rw [← bulk_prod_extPlaquette_eq_extBarePlaquette_zero hLx hLy]
    exact hmap.trans (Finset.noncommProd_congr rfl (fun q _ ↦ hP q) _)
  · rw [← ancZOpt_of_mem hq, ← extPlaquette_eq_mul_ancZOpt q, hP q]

/-- **Extended Xu–Moore Hamiltonian Duality (Eq. `eqn:extended_xu_moore_duality`, L1912)**:
`Φ (extXuMooreHam g) = extXuMooreHam g⁻¹`. -/
theorem map_extXuMooreHam_of_extAut
    (Φ : (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) →ₐ[ℂ] (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly))
    (hP : ∀ q, Φ (extPlaquette q) = extX q)
    (hX : ∀ q, Φ (extX (q + (1, 1))) = extPlaquette q) (g : ℝ) :
    Φ (extXuMooreHam g) = extXuMooreHam g⁻¹ := by
  rw [extXuMooreHam_def, extXuMooreHam_def, map_sum]
  have h1 : (∑ q : TorusSite Lx Ly, Φ ((g⁻¹ : ℂ) • extPlaquette q + (g : ℂ) • extX q)) =
      (∑ q : TorusSite Lx Ly, (g⁻¹ : ℂ) • extX q) +
        ∑ q : TorusSite Lx Ly, (g : ℂ) • Φ (extX q) := by
    simp only [map_add, map_smul, hP, Finset.sum_add_distrib]
  have h2 : (∑ q : TorusSite Lx Ly, (g : ℂ) • Φ (extX q)) =
      ∑ q : TorusSite Lx Ly, (g : ℂ) • extPlaquette q := by
    have hX' : ∀ q : TorusSite Lx Ly, Φ (extX q) = extPlaquette (q - (1, 1)) := fun q ↦ by
      have hq : q - ((1 : ZMod Lx), (1 : ZMod Ly)) + (1, 1) = q := sub_add_cancel _ _
      exact (congrArg (fun p ↦ Φ (extX p)) hq.symm).trans (hX (q - (1, 1)))
    simp_rw [hX']
    exact Fintype.sum_equiv (Equiv.subRight ((1 : ZMod Lx), (1 : ZMod Ly))) _ _ (fun _ ↦ rfl)
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Complex.ofReal_inv, inv_inv, add_comm ((g⁻¹ : ℂ) • extX q)]

/-- Closure of `extBondAlgebra Lx Ly` under any algebra endomorphism satisfying
`eq:XM-auto` and `eq:XM-auto-second`. -/
theorem extBondAlgebra_closed_under_extAut
    (Φ : (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) →ₐ[ℂ] (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly))
    (hP : ∀ q, Φ (extPlaquette q) = extX q)
    (hX : ∀ q, Φ (extX (q + (1, 1))) = extPlaquette q) :
    ∀ A ∈ extBondAlgebra Lx Ly, Φ A ∈ extBondAlgebra Lx Ly := by
  intro A hA
  change A ∈ (extBondAlgebra Lx Ly).toSubalgebra at hA
  rw [extBondAlgebra_toSubalgebra_eq] at hA
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hA
  · rintro _ (⟨q, rfl⟩ | ⟨q, rfl⟩)
    · rw [hP q]; exact extX_mem_extBondAlgebra q
    · have hX' : Φ (extX q) = extPlaquette (q - (1, 1)) := by
        have hq : q - ((1 : ZMod Lx), (1 : ZMod Ly)) + (1, 1) = q := sub_add_cancel _ _
        exact (congrArg (fun p ↦ Φ (extX p)) hq.symm).trans (hX (q - (1, 1)))
      rw [hX']; exact extPlaquette_mem_extBondAlgebra _
  · intro r; rw [AlgHom.commutes]; exact algebraMap_mem (extBondAlgebra Lx Ly) r
  · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
  · intro x y _ _ hx hy; rw [map_mul]; exact mul_mem hx hy

/-- Subalgebra `StarAlgEquiv` version of SM I.A ancilla consistency checks. -/
theorem extBondAlgebra_map_ancZ_of_starAlgEquiv (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly)
    (Φ : extBondAlgebra Lx Ly ≃⋆ₐ[ℂ] extBondAlgebra Lx Ly)
    (hP : ∀ q, Φ ⟨extPlaquette q, extPlaquette_mem_extBondAlgebra q⟩ =
      ⟨extX q, extX_mem_extBondAlgebra q⟩) :
    (∀ j : ZMod Ly, j ≠ 0 →
      (Φ ⟨ancZ ⟨(0, j), Or.inl rfl⟩, ancZ_mem_extBondAlgebra hLx hLy _⟩ :
        extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) = extEtaRow j) ∧
    (∀ i : ZMod Lx, i ≠ 0 →
      (Φ ⟨ancZ ⟨(i, 0), Or.inr rfl⟩, ancZ_mem_extBondAlgebra hLx hLy _⟩ :
        extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) = extEtaCol i) ∧
    ((Φ ⟨ancZ ⟨(0, 0), Or.inl rfl⟩, ancZ_mem_extBondAlgebra hLx hLy _⟩ :
      extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) = cornerSymmOp Lx Ly) := by
  let Ψ : extBondAlgebra Lx Ly →ₐ[ℂ] (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) :=
    (extBondAlgebra Lx Ly).toSubalgebra.val.comp Φ.toAlgEquiv.toAlgHom
  have hΨP : ∀ q, Ψ ⟨extPlaquette q, extPlaquette_mem_extBondAlgebra q⟩ = extX q :=
    fun q ↦ congrArg Subtype.val (hP q)
  refine ⟨fun j hj ↦ ?_, fun i hi ↦ ?_, ?_⟩
  · have hc : (↑(Finset.univ : Finset (ZMod Lx)) : Set (ZMod Lx)).Pairwise (Function.onFun Commute
        fun k : ZMod Lx ↦ (⟨extPlaquette (k, j), extPlaquette_mem_extBondAlgebra _⟩ :
          extBondAlgebra Lx Ly)) := fun _ _ _ _ _ ↦ Subtype.ext (extPlaquette_comm _ _).eq
    have hcoe := Finset.map_noncommProd (Finset.univ : Finset (ZMod Lx)) _ hc
      (extBondAlgebra Lx Ly).toSubalgebra.val
    have hanc : (⟨ancZ ⟨(0, j), Or.inl rfl⟩, ancZ_mem_extBondAlgebra hLx hLy _⟩ :
        extBondAlgebra Lx Ly) = Finset.univ.noncommProd _ hc :=
      Subtype.ext ((row_prod_extPlaquette_eq_ancZ hLx hLy hj).symm.trans hcoe.symm)
    change Ψ ⟨ancZ ⟨(0, j), Or.inl rfl⟩, _⟩ = extEtaRow j
    rw [hanc, extEtaRow_eq_noncommProd]
    exact (Finset.map_noncommProd _ _ hc Ψ).trans
      (Finset.noncommProd_congr rfl (fun k _ ↦ hΨP (k, j)) _)
  · have hc : (↑(Finset.univ : Finset (ZMod Ly)) : Set (ZMod Ly)).Pairwise (Function.onFun Commute
        fun k : ZMod Ly ↦ (⟨extPlaquette (i, k), extPlaquette_mem_extBondAlgebra _⟩ :
          extBondAlgebra Lx Ly)) := fun _ _ _ _ _ ↦ Subtype.ext (extPlaquette_comm _ _).eq
    have hcoe := Finset.map_noncommProd (Finset.univ : Finset (ZMod Ly)) _ hc
      (extBondAlgebra Lx Ly).toSubalgebra.val
    have hanc : (⟨ancZ ⟨(i, 0), Or.inr rfl⟩, ancZ_mem_extBondAlgebra hLx hLy _⟩ :
        extBondAlgebra Lx Ly) = Finset.univ.noncommProd _ hc :=
      Subtype.ext ((col_prod_extPlaquette_eq_ancZ hLx hLy hi).symm.trans hcoe.symm)
    change Ψ ⟨ancZ ⟨(i, 0), Or.inr rfl⟩, _⟩ = extEtaCol i
    rw [hanc, extEtaCol_eq_noncommProd]
    exact (Finset.map_noncommProd _ _ hc Ψ).trans
      (Finset.noncommProd_congr rfl (fun k _ ↦ hΨP (i, k)) _)
  · let S := Finset.univ.filter (fun q : TorusSite Lx Ly ↦ q.1 ≠ 0 ∧ q.2 ≠ 0)
    have hc : (↑S : Set (TorusSite Lx Ly)).Pairwise (Function.onFun Commute fun q : TorusSite Lx Ly
        ↦ (⟨extPlaquette q, extPlaquette_mem_extBondAlgebra q⟩ : extBondAlgebra Lx Ly)) :=
      fun _ _ _ _ _ ↦ Subtype.ext (extPlaquette_comm _ _).eq
    have hcoe := Finset.map_noncommProd S _ hc (extBondAlgebra Lx Ly).toSubalgebra.val
    have hanc : (⟨ancZ ⟨(0, 0), Or.inl rfl⟩, ancZ_mem_extBondAlgebra hLx hLy _⟩ :
        extBondAlgebra Lx Ly) = ⟨extPlaquette (0, 0), extPlaquette_mem_extBondAlgebra _⟩ *
          S.noncommProd (fun q ↦ ⟨extPlaquette q, extPlaquette_mem_extBondAlgebra q⟩) hc :=
      Subtype.ext ((corner_prod_extPlaquette_eq_ancZ hLx hLy).symm.trans
        (congrArg (extPlaquette (0, 0) * ·) hcoe.symm))
    change Ψ ⟨ancZ ⟨(0, 0), Or.inl rfl⟩, _⟩ = cornerSymmOp Lx Ly
    rw [hanc, map_mul, hΨP (0, 0), cornerSymmOp_def]
    exact congrArg (extX (0, 0) * ·) ((Finset.map_noncommProd S _ hc Ψ).trans
      (Finset.noncommProd_congr rfl (fun q _ ↦ hΨP q) _))

/-- Subalgebra `StarAlgEquiv` version of extended Xu–Moore Hamiltonian duality (L1912). -/
theorem extBondAlgebra_map_extXuMooreHam_of_starAlgEquiv
    (Φ : extBondAlgebra Lx Ly ≃⋆ₐ[ℂ] extBondAlgebra Lx Ly)
    (hP : ∀ q, Φ ⟨extPlaquette q, extPlaquette_mem_extBondAlgebra q⟩ =
      ⟨extX q, extX_mem_extBondAlgebra q⟩)
    (hX : ∀ q, Φ ⟨extX (q + (1, 1)), extX_mem_extBondAlgebra _⟩ =
      ⟨extPlaquette q, extPlaquette_mem_extBondAlgebra q⟩) (g : ℝ) :
    (Φ ⟨extXuMooreHam g, extXuMooreHam_mem_extBondAlgebra g⟩ :
      extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) = extXuMooreHam g⁻¹ := by
  let Ψ : extBondAlgebra Lx Ly →ₐ[ℂ] (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) :=
    (extBondAlgebra Lx Ly).toSubalgebra.val.comp Φ.toAlgEquiv.toAlgHom
  have hham : (⟨extXuMooreHam (Lx := Lx) (Ly := Ly) g, extXuMooreHam_mem_extBondAlgebra g⟩ :
      extBondAlgebra Lx Ly) = ∑ q : TorusSite Lx Ly, ((g⁻¹ : ℂ) •
        (⟨extPlaquette q, extPlaquette_mem_extBondAlgebra q⟩ : extBondAlgebra Lx Ly) +
          (g : ℂ) • ⟨extX q, extX_mem_extBondAlgebra q⟩) := by
    apply Subtype.ext; change extXuMooreHam g = _; rw [extXuMooreHam_def]; simp
  change Ψ ⟨extXuMooreHam g, extXuMooreHam_mem_extBondAlgebra g⟩ = extXuMooreHam g⁻¹
  rw [hham, map_sum, extXuMooreHam_def]
  have h1 : (∑ q : TorusSite Lx Ly, Ψ ((g⁻¹ : ℂ) •
      ⟨extPlaquette q, extPlaquette_mem_extBondAlgebra q⟩ +
      (g : ℂ) • ⟨extX q, extX_mem_extBondAlgebra q⟩)) = (∑ q : TorusSite Lx Ly, (g⁻¹ : ℂ) •
        extX q) + ∑ q : TorusSite Lx Ly, (g : ℂ) • Ψ ⟨extX q, extX_mem_extBondAlgebra q⟩ := by
    simp only [map_add, map_smul, Finset.sum_add_distrib]
    exact congrArg (· + _) (Finset.sum_congr rfl fun q _ ↦
      congrArg ((g⁻¹ : ℂ) • ·) (congrArg Subtype.val (hP q)))
  have hX' : ∀ q : TorusSite Lx Ly,
      Ψ ⟨extX q, extX_mem_extBondAlgebra q⟩ = extPlaquette (q - (1, 1)) := fun q ↦ by
    have hq : q - ((1 : ZMod Lx), (1 : ZMod Ly)) + (1, 1) = q := sub_add_cancel _ _
    exact (congrArg (fun p ↦ (Φ ⟨extX p, extX_mem_extBondAlgebra p⟩ :
      extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)) hq.symm).trans (congrArg Subtype.val (hX (q - (1, 1))))
  have h2 : (∑ q : TorusSite Lx Ly, (g : ℂ) • Ψ ⟨extX q, extX_mem_extBondAlgebra q⟩) =
      ∑ q : TorusSite Lx Ly, (g : ℂ) • extPlaquette q := by
    simp_rw [hX']
    exact Fintype.sum_equiv (Equiv.subRight ((1 : ZMod Lx), (1 : ZMod Ly))) _ _ (fun _ ↦ rfl)
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Complex.ofReal_inv, inv_inv, add_comm ((g⁻¹ : ℂ) • extX q)]

end ExtendedBondAlgebra

end Papers.arxiv_2512_21436
