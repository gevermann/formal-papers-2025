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

public import Papers.arxiv_2512_21436.TorusAncillaDuality

/-!
# Non-Invertible Symmetry Operator, Generalized Wigner Theorem, and End Matter Identities

Formalizes $\widehat D = \mathcal{U}\,\widehat P_+$ (`hatD`) of `arXiv:2512.21436v1` under standard
Lean axioms: Wigner transition-probability invariance, commutation and Hamiltonian intertwining,
Footnote 1 failure of `projD = projPlus * hatD`, and End Matter conjugation/anomaly identities.
-/

public section

namespace Papers.arxiv_2512_21436

open QuantumInformation
open scoped InnerProductSpace
private abbrev ExtOp (Lx Ly : ℕ) := extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly

section NSOAndWigner
/-- Non-invertible symmetry operator $\widehat D = \mathcal{U}\,\widehat P_+$ on `extSpace Lx Ly`
(`eq.D-operator`, L519). -/
noncomputable def hatD (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly :=
  (uTorusEM (Lx := Lx) (Ly := Ly) : extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) * projPlus Lx Ly
lemma hatD_def (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    hatD Lx Ly = (uTorusEM (Lx := Lx) (Ly := Ly) :
      extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) * projPlus Lx Ly := by rfl
variable {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]

private lemma star_coe_uTorusEM :
    star ((uTorusEM (Lx := Lx) (Ly := Ly) : unitary _) : ExtOp Lx Ly) =
      ((uTorus (Lx := Lx) (Ly := Ly) : unitary _) : ExtOp Lx Ly) := by
  rw [uTorusEM_def, Unitary.coe_star, star_star]
private lemma uTorus_mul_uTorusEM :
    ((uTorus (Lx := Lx) (Ly := Ly) : unitary _) : ExtOp Lx Ly) *
      ((uTorusEM (Lx := Lx) (Ly := Ly) : unitary _) : ExtOp Lx Ly) = 1 := by
  rw [uTorusEM_def, ← MulMemClass.coe_mul, Unitary.mul_star_self, OneMemClass.coe_one]
private lemma conjStarAlgAut_uTorus_eq (A : ExtOp Lx Ly) :
    Unitary.conjStarAlgAut ℂ (ExtOp Lx Ly) uTorus A =
      (uTorus (Lx := Lx) (Ly := Ly) : ExtOp Lx Ly) * A *
        (uTorusEM (Lx := Lx) (Ly := Ly) : ExtOp Lx Ly) := by
  rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, uTorusEM_def]
private lemma conjStarAlgAut_uTorusEM_eq (A : ExtOp Lx Ly) :
    Unitary.conjStarAlgAut ℂ (ExtOp Lx Ly) uTorusEM A =
      (uTorusEM (Lx := Lx) (Ly := Ly) : ExtOp Lx Ly) * A *
        (uTorus (Lx := Lx) (Ly := Ly) : ExtOp Lx Ly) := by
  rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, uTorusEM_def, star_star]

/-- Adjoint of `hatD`: $\widehat D^\dagger = \widehat P_+ \mathcal{U}^\dagger$. -/
theorem star_hatD :
    star (hatD Lx Ly) = projPlus Lx Ly *
      (uTorus (Lx := Lx) (Ly := Ly) : extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) := by
  rw [hatD_def, star_mul, (isStarProjection_iff'.mp isStarProjection_projPlus).2,
    star_coe_uTorusEM]

/-- Left polar identity $\widehat D^\dagger \widehat D = \widehat P_+$ (L538). -/
theorem star_hatD_mul_hatD : star (hatD Lx Ly) * hatD Lx Ly = projPlus Lx Ly := by
  rw [star_hatD, hatD_def, mul_assoc, ← mul_assoc _ (uTorusEM (Lx := Lx) (Ly := Ly) : ExtOp Lx Ly),
    uTorus_mul_uTorusEM, one_mul, (isStarProjection_iff'.mp isStarProjection_projPlus).1]

/-- Right polar identity $\widehat D \widehat D^\dagger = \widehat P_\eta$. -/
theorem hatD_mul_star_hatD (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) :
    hatD Lx Ly * star (hatD Lx Ly) = projEta Lx Ly := by
  rw [star_hatD, hatD_def, mul_assoc, ← mul_assoc (projPlus Lx Ly),
    (isStarProjection_iff'.mp isStarProjection_projPlus).1, ← mul_assoc,
    ← conjStarAlgAut_uTorusEM_eq]
  exact conjStarAlgAut_uTorusEM_projPlus hLy hLxLy

/-- Dual-projector factorization $\widehat D = \widehat P_\eta\,\mathcal{U}$. -/
theorem hatD_eq_projEta_mul_uTorusEM (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) :
    hatD Lx Ly = projEta Lx Ly *
      (uTorusEM (Lx := Lx) (Ly := Ly) : extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) := by
  rw [← hatD_mul_star_hatD hLy hLxLy, mul_assoc, star_hatD, mul_assoc, uTorus_mul_uTorusEM,
    mul_one, hatD_def, mul_assoc, (isStarProjection_iff'.mp isStarProjection_projPlus).1]

/-- Preservation of physical inner products under `hatD` (L540). -/
theorem inner_hatD_ancKet0 :
    ∀ α β : physSpace Lx Ly,
      ⟪hatD Lx Ly (ancKet0 Lx Ly α), hatD Lx Ly (ancKet0 Lx Ly β)⟫_ℂ = ⟪α, β⟫_ℂ := fun α β ↦ by
  have hb : projPlus Lx Ly (ancKet0 Lx Ly β) = ancKet0 Lx Ly β := by
    simpa using DFunLike.congr_fun (projPlus_comp_ancKet0 (Lx := Lx) (Ly := Ly)) β
  rw [← LinearMap.adjoint_inner_right, ← LinearMap.star_eq_adjoint, ← mul_apply_eq_comp,
    star_hatD_mul_hatD, hb]
  exact (ancKet0 Lx Ly).inner_map_map α β

/-- Generalized Wigner theorem: preservation of physical transition probabilities under `hatD`
(L540). -/
theorem norm_sq_inner_hatD_ancKet0 :
    ∀ α β : physSpace Lx Ly,
      ‖⟪hatD Lx Ly (ancKet0 Lx Ly α), hatD Lx Ly (ancKet0 Lx Ly β)⟫_ℂ‖ ^ 2 = ‖⟪α, β⟫_ℂ‖ ^ 2 :=
  fun α β ↦ by rw [inner_hatD_ancKet0]

/-- Preservation of physical state norms under `hatD`. -/
theorem norm_hatD_ancKet0 :
    ∀ α : physSpace Lx Ly, ‖hatD Lx Ly (ancKet0 Lx Ly α)‖ = ‖α‖ := fun α ↦ by
  have hre := congrArg RCLike.re (inner_hatD_ancKet0 (Lx := Lx) (Ly := Ly) α α)
  rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at hre
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hre

end NSOAndWigner

section CommutationAndIntertwining
variable {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]

omit [NeZero Lx] [NeZero Ly] in
private lemma star_pauliXProd_set (s : Finset (Fin (Lx * Ly + (Lx + Ly - 1)))) :
    star (pauliXProd s) = pauliXProd s := by
  rw [LinearMap.star_eq_adjoint]
  refine LinearMap.IsSymmetric.adjoint_eq fun ψ φ ↦ ?_
  simp only [PiLp.inner_apply, RCLike.inner_apply, pauliXProd_apply]
  exact Finset.sum_equiv (flipSet_involutive s).toPerm (fun _ ↦ by simp) fun _ _ ↦ by simp
private lemma isStarProjection_half_one_add {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] {T : A} (hstar : star T = T) (hsq : T * T = 1) :
    IsStarProjection ((1 / 2 : ℂ) • (1 + T)) := by
  rw [isStarProjection_iff']
  refine ⟨?_, by rw [star_smul, star_add, star_one, hstar]; norm_num⟩
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, add_mul, mul_add, mul_add,
    one_mul, mul_one, hsq, show (1 + 1 * T + (T + 1) : A) = (2 : ℂ) • (1 + T) by
      rw [one_mul, two_smul]; abel, smul_smul]
  norm_num
private lemma isStarProjection_mul_of_comm {A : Type*} [Monoid A] [StarMul A] {p q : A}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hc : Commute p q) :
    IsStarProjection (p * q) := by
  rw [isStarProjection_iff'] at hp hq ⊢
  exact ⟨by rw [mul_assoc, ← mul_assoc q p q, hc.symm.eq, mul_assoc, ← mul_assoc p p, hp.1,
      ← mul_assoc, mul_assoc p q q, hq.1], by rw [star_mul, hp.2, hq.2, hc.eq]⟩
private lemma noncommProd_isStarProjection {α A : Type*} [Monoid A] [StarMul A]
    (S : Finset α) (f : α → A) (hf : (↑S : Set α).Pairwise (Function.onFun Commute f))
    (hproj : ∀ a ∈ S, IsStarProjection (f a)) : IsStarProjection (S.noncommProd f hf) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.noncommProd_empty]; exact isStarProjection_iff'.mpr ⟨one_mul 1, star_one A⟩
  | insert a S ha ih =>
      rw [Finset.noncommProd_insert_of_notMem S a f hf ha]
      exact isStarProjection_mul_of_comm (hproj a (Finset.mem_insert_self a S))
        (ih (hf.mono (Finset.subset_insert a S)) fun b hb ↦ hproj b (Finset.mem_insert_of_mem hb))
        (Finset.noncommProd_commute S f (hf.mono (Finset.subset_insert a S)) (f a) fun b hb ↦
          hf (Finset.mem_insert_self a S) (Finset.mem_insert_of_mem hb) fun h ↦ ha (h ▸ hb))
private lemma projEta_mem_extBondAlgebra : projEta Lx Ly ∈ extBondAlgebra Lx Ly := by
  rw [projEta_def]
  have hmem : ∀ {ι : Type} (S : Finset ι) (f : ι → ExtOp Lx Ly) (hf)
      (_ : ∀ x ∈ S, f x ∈ extBondAlgebra Lx Ly),
      S.noncommProd (fun x ↦ (1 / 2 : ℂ) • (1 + f x)) hf ∈ extBondAlgebra Lx Ly :=
    fun S f hf h ↦ Finset.noncommProd_induction _ _ _ (· ∈ extBondAlgebra Lx Ly)
      (fun _ _ ha hb ↦ mul_mem ha hb) (one_mem _) fun x hx ↦
      SMulMemClass.smul_mem _ (add_mem (one_mem _) (h x hx))
  exact mul_mem (hmem _ _ _ fun j _ ↦ extEtaRow_mem_extBondAlgebra j)
    (hmem _ _ _ fun i _ ↦ extEtaCol_mem_extBondAlgebra i)

/-- `projPlus Lx Ly` lies in the commutant of `extBondAlgebra Lx Ly`. -/
theorem projPlus_comm_extBondAlgebra :
    ∀ A ∈ extBondAlgebra Lx Ly, Commute (projPlus Lx Ly) A := fun A hA ↦ by
  rw [projPlus_eq_prod]
  refine (Finset.noncommProd_commute _ _ _ A fun s _ ↦ ?_).symm
  rw [pauliZPlusProjector_eq_half_one_add, ← ancZ_def]
  exact ((Commute.one_left A).add_left (ancZ_comm_extBondAlgebra s A hA)).symm.smul_right _

/-- `projEta Lx Ly` is a self-adjoint `*`-projection on `extSpace Lx Ly`. -/
theorem isStarProjection_projEta : IsStarProjection (projEta Lx Ly) := by
  rw [projEta_def]
  refine isStarProjection_mul_of_comm
    (noncommProd_isStarProjection Finset.univ _ _ fun j _ ↦
      isStarProjection_half_one_add (by rw [extEtaRow_def]; exact star_pauliXProd_set _)
        (extEtaRow_mul_self j))
    (noncommProd_isStarProjection Finset.univ _ _ fun i _ ↦
      isStarProjection_half_one_add (by rw [extEtaCol_def]; exact star_pauliXProd_set _)
        (extEtaCol_mul_self i)) ?_
  exact (Finset.noncommProd_commute _ _ _ _ fun j _ ↦ (Finset.noncommProd_commute _ _ _ _
    fun i _ ↦ commute_half_one_add (extEtaRow_comm_extEtaCol j i)).symm).symm

/-- `projEta Lx Ly` lies in the commutant of `extBondAlgebra Lx Ly` for `2 ≤ Lx, Ly`. -/
theorem projEta_comm_extBondAlgebra (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) :
    ∀ A ∈ extBondAlgebra Lx Ly, Commute (projEta Lx Ly) A := fun A hA ↦ by
  rw [projEta_def]
  have hc : ∀ {ι : Type} (S : Finset ι) (f : ι → ExtOp Lx Ly) (hf)
      (_ : ∀ x ∈ S, Commute (f x) A),
      Commute (S.noncommProd (fun x ↦ (1 / 2 : ℂ) • (1 + f x)) hf) A := fun S f hf h ↦
    (Finset.noncommProd_commute _ _ _ A fun x hx ↦
      ((Commute.one_left A).add_left (h x hx)).symm.smul_right _).symm
  exact Commute.mul_left (hc _ _ _ fun j _ ↦ extEtaRow_comm_extBondAlgebra hLx j A hA)
    (hc _ _ _ fun i _ ↦ extEtaCol_comm_extBondAlgebra hLy i A hA)

/-- The ancilla projector `projPlus` and subsystem-symmetry projector `projEta` commute. -/
theorem projPlus_comm_projEta : Commute (projPlus Lx Ly) (projEta Lx Ly) :=
  projPlus_comm_extBondAlgebra (projEta Lx Ly) projEta_mem_extBondAlgebra

private lemma uTorusEM_mul_extXuMooreHam (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) (g : ℝ) :
    (uTorusEM (Lx := Lx) (Ly := Ly) : ExtOp Lx Ly) * extXuMooreHam g =
      extXuMooreHam g⁻¹ * (uTorusEM (Lx := Lx) (Ly := Ly) : ExtOp Lx Ly) := by
  rw [← conjStarAlgAut_uTorusEM_extXuMooreHam hLy hLxLy g, conjStarAlgAut_uTorusEM_eq, mul_assoc,
    uTorus_mul_uTorusEM, mul_one]

/-- `hatD` intertwines the extended Xu–Moore Hamiltonian `extXuMooreHam g` to `extXuMooreHam g⁻¹`
(L195, L250). -/
theorem hatD_intertwines_extXuMooreHam (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) (g : ℝ) :
    hatD Lx Ly * extXuMooreHam g = extXuMooreHam g⁻¹ * hatD Lx Ly := by
  rw [hatD_def, mul_assoc, (projPlus_comm_extBondAlgebra _ (extXuMooreHam_mem_extBondAlgebra g)).eq,
    ← mul_assoc, uTorusEM_mul_extXuMooreHam hLy hLxLy g, mul_assoc]

/-- `hatD` intertwines `physLift Lx Ly (xuMooreHam g)` to `-(extXuMooreHam g⁻¹)`. -/
theorem hatD_intertwines_physLift_xuMooreHam (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) (g : ℝ) :
    hatD Lx Ly * physLift Lx Ly (xuMooreHam g) = -(extXuMooreHam g⁻¹) * hatD Lx Ly := by
  have hlift : physLift Lx Ly (xuMooreHam g) * projPlus Lx Ly =
      -(extXuMooreHam g) * projPlus Lx Ly := by
    simpa [neg_mul] using
      (congrArg Neg.neg (extXuMooreHam_mul_projPlus (Lx := Lx) (Ly := Ly) g)).symm
  rw [hatD_def, mul_assoc, projPlus_comm_physLift (xuMooreHam g), hlift, neg_mul, mul_neg,
    ← mul_assoc, uTorusEM_mul_extXuMooreHam hLy hLxLy g, mul_assoc, ← hatD_def, neg_mul]

/-- Action of `hatD` on the physical-sector embedding intertwines `xuMooreHam g` with
`-(extXuMooreHam g⁻¹)`. -/
theorem hatD_comp_ancKet0_xuMooreHam (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) (g : ℝ) :
    hatD Lx Ly ∘ₗ (ancKet0 Lx Ly).toLinearMap ∘ₗ xuMooreHam g =
      -(extXuMooreHam g⁻¹) ∘ₗ hatD Lx Ly ∘ₗ (ancKet0 Lx Ly).toLinearMap := by
  rw [← physLift_comp_ancKet0, ← LinearMap.comp_assoc, ← Module.End.mul_eq_comp,
    hatD_intertwines_physLift_xuMooreHam hLy hLxLy g, Module.End.mul_eq_comp]
  simp only [LinearMap.neg_comp, LinearMap.comp_assoc]

private lemma extEtaRow_mul_projEta (j : ZMod Ly) :
    extEtaRow (Lx := Lx) j * projEta Lx Ly = projEta Lx Ly := by
  rw [projEta_def, ← mul_assoc]; congr 1
  rw [← Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ j) _
    (fun j₁ _ j₂ _ _ ↦ commute_half_one_add (extEtaRow_comm j₁ j₂)), ← mul_assoc]; congr 1
  rw [Algebra.mul_smul_comm, mul_add, mul_one, extEtaRow_mul_self,
    add_comm (extEtaRow (Lx := Lx) j) 1]
private lemma extEtaCol_mul_projEta (i : ZMod Lx) :
    extEtaCol (Ly := Ly) i * projEta Lx Ly = projEta Lx Ly := by
  rw [projEta_def]
  have hc : Commute (extEtaCol (Ly := Ly) i)
      (Finset.univ.noncommProd (fun j : ZMod Ly ↦ (1 / 2 : ℂ) • (1 + extEtaRow (Lx := Lx) j))
        (fun j₁ _ j₂ _ _ ↦ commute_half_one_add (extEtaRow_comm j₁ j₂))) :=
    Finset.noncommProd_commute _ _ _ _ fun j _ ↦
      ((Commute.one_right _).add_right (extEtaRow_comm_extEtaCol j i).symm).smul_right _
  rw [← mul_assoc, hc.eq, mul_assoc]; congr 1
  rw [← Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ i) _
    (fun i₁ _ i₂ _ _ ↦ commute_half_one_add (extEtaCol_comm i₁ i₂)), ← mul_assoc]; congr 1
  rw [Algebra.mul_smul_comm, mul_add, mul_one, extEtaCol_mul_self,
    add_comm (extEtaCol (Ly := Ly) i) 1]

/-- Left symmetry absorption $\hat\eta^{\mathrm{row}}_j \widehat D = \widehat D$
(from `eq.D-operator` at L519 and L1255). -/
theorem extEtaRow_mul_hatD (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) (j : ZMod Ly) :
    extEtaRow j * hatD Lx Ly = hatD Lx Ly := by
  rw [hatD_eq_projEta_mul_uTorusEM hLy hLxLy, ← mul_assoc, extEtaRow_mul_projEta]

/-- Left symmetry absorption $\hat\eta^{\mathrm{col}}_i \widehat D = \widehat D$
(from `eq.D-operator` at L519 and L1255). -/
theorem extEtaCol_mul_hatD (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) (i : ZMod Lx) :
    extEtaCol i * hatD Lx Ly = hatD Lx Ly := by
  rw [hatD_eq_projEta_mul_uTorusEM hLy hLxLy, ← mul_assoc, extEtaCol_mul_projEta]

end CommutationAndIntertwining

section FootnoteOneProjD
/-- Completely projected duality operator $D := \widehat P_+ \widehat D$ (L540, Footnote 1). -/
noncomputable def projD (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly :=
  projPlus Lx Ly * hatD Lx Ly
lemma projD_def (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    projD Lx Ly = projPlus Lx Ly * hatD Lx Ly := by rfl
variable {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]

private lemma projPlus_mul_uTorusEM (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) :
    projPlus Lx Ly * (uTorusEM (Lx := Lx) (Ly := Ly) : ExtOp Lx Ly) =
      (uTorusEM (Lx := Lx) (Ly := Ly) : ExtOp Lx Ly) * projEta Lx Ly := by
  have hu : ((uTorusEM (Lx := Lx) (Ly := Ly) : unitary _) : ExtOp Lx Ly) *
      ((uTorus (Lx := Lx) (Ly := Ly) : unitary _) : ExtOp Lx Ly) = 1 := by
    rw [uTorusEM_def, ← MulMemClass.coe_mul, Unitary.star_mul_self, OneMemClass.coe_one]
  have hm := congrArg ((uTorusEM (Lx := Lx) (Ly := Ly) : ExtOp Lx Ly) * ·)
    ((conjStarAlgAut_uTorus_eq (projPlus Lx Ly)).symm.trans
      (conjStarAlgAut_uTorus_projPlus hLy hLxLy))
  simpa only [← mul_assoc, hu, one_mul] using hm

/-- Footnote 1 decomposition $D = \mathcal{U} \widehat P_\eta \widehat P_+$. -/
theorem projD_eq_uTorusEM_projEta_projPlus (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) :
    projD Lx Ly = (uTorusEM (Lx := Lx) (Ly := Ly) :
      extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) * projEta Lx Ly * projPlus Lx Ly := by
  rw [projD_def, hatD_def, ← mul_assoc, projPlus_mul_uTorusEM hLy hLxLy]

/-- Footnote 1 decomposition $D = \widehat P_+ \widehat P_\eta \mathcal{U}$. -/
theorem projD_eq_projPlus_projEta_uTorusEM (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) :
    projD Lx Ly = projPlus Lx Ly * projEta Lx Ly *
      (uTorusEM (Lx := Lx) (Ly := Ly) : extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) := by
  rw [projD_def, hatD_eq_projEta_mul_uTorusEM hLy hLxLy, mul_assoc]

/-- Footnote 1 relation $D^\dagger D = \widehat P_\eta \widehat P_+$. -/
theorem star_projD_mul_projD (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) :
    star (projD Lx Ly) * projD Lx Ly = projEta Lx Ly * projPlus Lx Ly := by
  rw [projD_eq_uTorusEM_projEta_projPlus hLy hLxLy, star_mul, star_mul, star_coe_uTorusEM,
    (isStarProjection_iff'.mp isStarProjection_projPlus).2,
    (isStarProjection_iff'.mp isStarProjection_projEta).2]
  simp only [mul_assoc]
  rw [← mul_assoc (uTorus (Lx := Lx) (Ly := Ly) : ExtOp Lx Ly), uTorus_mul_uTorusEM, one_mul,
    ← mul_assoc (projEta Lx Ly), (isStarProjection_iff'.mp isStarProjection_projEta).1,
    ← mul_assoc (projPlus Lx Ly), projPlus_comm_projEta.eq, mul_assoc,
    (isStarProjection_iff'.mp isStarProjection_projPlus).1]

/-- Two-sided subsystem-symmetry absorption for `projD`. -/
theorem projD_etaRow_col_absorb (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) :
    (∀ j : ZMod Ly, projD Lx Ly * extEtaRow j = projD Lx Ly) ∧
    (∀ j : ZMod Ly, extEtaRow j * projD Lx Ly = projD Lx Ly) ∧
    (∀ i : ZMod Lx, projD Lx Ly * extEtaCol i = projD Lx Ly) ∧
    (∀ i : ZMod Lx, extEtaCol i * projD Lx Ly = projD Lx Ly) := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [projD_eq_uTorusEM_projEta_projPlus hLy hLxLy, mul_assoc,
      (projPlus_comm_extBondAlgebra _ (extEtaRow_mem_extBondAlgebra (Lx := Lx) j)).eq, ← mul_assoc,
      mul_assoc _ (projEta Lx Ly),
      (projEta_comm_extBondAlgebra (by omega) (by omega) _ (extEtaRow_mem_extBondAlgebra j)).eq,
      extEtaRow_mul_projEta]
  · rw [projD_def, ← mul_assoc, (projPlus_comm_extBondAlgebra _
      (extEtaRow_mem_extBondAlgebra (Lx := Lx) j)).symm.eq, mul_assoc, extEtaRow_mul_hatD hLy hLxLy]
  · rw [projD_eq_uTorusEM_projEta_projPlus hLy hLxLy, mul_assoc,
      (projPlus_comm_extBondAlgebra _ (extEtaCol_mem_extBondAlgebra (Ly := Ly) i)).eq, ← mul_assoc,
      mul_assoc _ (projEta Lx Ly),
      (projEta_comm_extBondAlgebra (by omega) (by omega) _ (extEtaCol_mem_extBondAlgebra i)).eq,
      extEtaCol_mul_projEta]
  · rw [projD_def, ← mul_assoc, (projPlus_comm_extBondAlgebra _
      (extEtaCol_mem_extBondAlgebra (Ly := Ly) i)).symm.eq, mul_assoc, extEtaCol_mul_hatD hLy hLxLy]

/-- At the self-dual coupling $g = 1$, `projD` commutes with `extXuMooreHam 1` (L250). -/
theorem projD_comm_extXuMooreHam_one (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) :
    projD Lx Ly * extXuMooreHam 1 = extXuMooreHam 1 * projD Lx Ly := by
  rw [projD_def, mul_assoc, hatD_intertwines_extXuMooreHam hLy hLxLy 1, inv_one, ← mul_assoc,
    (projPlus_comm_extBondAlgebra _ (extXuMooreHam_mem_extBondAlgebra 1)).eq, mul_assoc]

/-- Failure of `projD` to conserve transition probabilities in the physical sector (L540,
Footnote 1): $|\alpha\rangle = |0\rangle - \hat\eta^{\mathrm{row}}_0|0\rangle$ has nonzero norm
preserved by `hatD`, yet `projD (ancKet0 α) = 0`. -/
theorem exists_physState_projD_zero_hatD_norm_pres (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) :
    ∃ α : physSpace Lx Ly, α ≠ 0 ∧
      ‖hatD Lx Ly (ancKet0 Lx Ly α)‖ = ‖α‖ ∧ ‖hatD Lx Ly (ancKet0 Lx Ly α)‖ ≠ 0 ∧
      projD Lx Ly (ancKet0 Lx Ly α) = 0 ∧ ‖projD Lx Ly (ancKet0 Lx Ly α)‖ ≠ ‖α‖ := by
  let x₀ : Fin (Lx * Ly) → Bool := fun _ ↦ false
  let α : physSpace Lx Ly := ket x₀ - etaRow (Lx := Lx) (Ly := Ly) 0 (ket x₀)
  have hflip : flipSet (Finset.univ.image (fun i : ZMod Lx ↦ bareIdx (i, (0 : ZMod Ly)))) x₀ ≠
      x₀ := fun heq ↦ by
    have h0 := congrFun heq (bareIdx ((0 : ZMod Lx), (0 : ZMod Ly)))
    simp [flipSet_apply, x₀] at h0
  have hα : α ≠ 0 := fun h0 ↦ by
    have hv := congrArg (fun v : physSpace Lx Ly ↦ v.ofLp x₀) h0
    simp only [α, PiLp.sub_apply, PiLp.zero_apply, etaRow_def, pauliXProd_ket, ket_apply,
      ↓reduceIte, hflip.symm] at hv
    norm_num at hv
  have hnorm := norm_hatD_ancKet0 α
  have heta : etaRow (Lx := Lx) (Ly := Ly) 0 α = -α := by
    change etaRow (Lx := Lx) (Ly := Ly) 0 (ket x₀ - etaRow 0 (ket x₀)) = -α
    rw [map_sub, ← mul_apply_eq_comp, etaRow_mul_self, one_apply_eq_self, neg_sub]
  have hext : extEtaRow (Lx := Lx) (Ly := Ly) 0 (ancKet0 Lx Ly α) = -(ancKet0 Lx Ly α) := by
    rw [← physLift_etaRow]
    simpa only [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap, heta,
      LinearIsometry.map_neg] using
      DFunLike.congr_fun (physLift_comp_ancKet0 (etaRow (Lx := Lx) (Ly := Ly) 0)) α
  have hneg : projD Lx Ly (ancKet0 Lx Ly α) = -(projD Lx Ly (ancKet0 Lx Ly α)) := by
    have ha := DFunLike.congr_fun ((projD_etaRow_col_absorb hLy hLxLy).1 0) (ancKet0 Lx Ly α)
    change projD Lx Ly (extEtaRow 0 (ancKet0 Lx Ly α)) = _ at ha
    rw [hext, map_neg] at ha; exact ha.symm
  have hproj0 : projD Lx Ly (ancKet0 Lx Ly α) = 0 :=
    (smul_eq_zero.mp (by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hneg :
      (2 : ℂ) • projD Lx Ly (ancKet0 Lx Ly α) = 0)).resolve_left (by norm_num)
  exact ⟨α, hα, hnorm, by rw [hnorm]; exact norm_ne_zero_iff.mpr hα, hproj0,
    by rw [hproj0, norm_zero]; exact Ne.symm (norm_ne_zero_iff.mpr hα)⟩

end FootnoteOneProjD

section EndMatterIdentities
variable {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]

private lemma star_hatD_mul_extBond_mul_hatD (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx)
    {A : ExtOp Lx Ly} (hA : A ∈ extBondAlgebra Lx Ly) :
    star (hatD Lx Ly) * A * hatD Lx Ly =
      Unitary.conjStarAlgAut ℂ (ExtOp Lx Ly) uTorus A * projPlus Lx Ly := by
  have hc := projPlus_comm_extBondAlgebra _ (uTorus_mem_extBondAlgebra hLy hLxLy A hA)
  rw [star_hatD, hatD_def, mul_assoc (projPlus Lx Ly) _ A,
    mul_assoc (projPlus Lx Ly) _ (_ * projPlus Lx Ly), ← mul_assoc _ _ (projPlus Lx Ly),
    ← conjStarAlgAut_uTorus_eq, ← mul_assoc, hc.eq, mul_assoc,
    (isStarProjection_iff'.mp isStarProjection_projPlus).1]

/-- End Matter local $X$ transformation under $\widehat D$ (`eqn:bare_X_map`, L1241). -/
theorem eqn_bare_X_map (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) (q : TorusSite Lx Ly) :
    star (hatD Lx Ly) * extX (q + (1, 1)) * hatD Lx Ly =
      extBarePlaquette q * projPlus Lx Ly := by
  rw [star_hatD_mul_extBond_mul_hatD hLy hLxLy (extX_mem_extBondAlgebra _),
    conjStarAlgAut_uTorus_extX_add hLy hLxLy q, extPlaquette_mul_projPlus]

/-- End Matter local plaquette transformation under $\widehat D$ (`eqn:bare_B_map`, repaired
L1242–1250). -/
theorem eqn_bare_B_map (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) :
    (∀ q : TorusSite Lx Ly, ¬ (q.1 = 0 ∨ q.2 = 0) →
      star (hatD Lx Ly) * extBarePlaquette q * hatD Lx Ly = extX q * projPlus Lx Ly) ∧
    (∀ j : ZMod Ly, j ≠ 0 →
      star (hatD Lx Ly) * extBarePlaquette (0, j) * hatD Lx Ly =
        ((Finset.univ.erase (0 : ZMod Lx)).noncommProd (fun i ↦ extX (i, j))
          (fun _ _ _ _ _ ↦ extX_comm _ _)) * projPlus Lx Ly) ∧
    (∀ i : ZMod Lx, i ≠ 0 →
      star (hatD Lx Ly) * extBarePlaquette (i, 0) * hatD Lx Ly =
        ((Finset.univ.erase (0 : ZMod Ly)).noncommProd (fun j ↦ extX (i, j))
          (fun _ _ _ _ _ ↦ extX_comm _ _)) * projPlus Lx Ly) ∧
    (star (hatD Lx Ly) * extBarePlaquette (0, 0) * hatD Lx Ly =
      ((Finset.univ.filter (fun p : TorusSite Lx Ly ↦ p.1 ≠ 0 ∧ p.2 ≠ 0)).noncommProd
        extX (fun _ _ _ _ _ ↦ extX_comm _ _)) * projPlus Lx Ly) := by
  have hb := map_extBarePlaquette_boundary_of_extAut (Lx := Lx) (Ly := Ly) (by omega) (by omega)
    (Unitary.conjStarAlgAut ℂ (ExtOp Lx Ly) uTorus).toAlgEquiv.toAlgHom
    (conjStarAlgAut_uTorus_extPlaquette hLy hLxLy)
  have hB : ∀ p : TorusSite Lx Ly, star (hatD Lx Ly) * extBarePlaquette p * hatD Lx Ly =
      Unitary.conjStarAlgAut ℂ _ uTorus (extBarePlaquette p) * projPlus Lx Ly := fun p ↦
    star_hatD_mul_extBond_mul_hatD hLy hLxLy
      (extBarePlaquette_mem_extBondAlgebra (by omega) (by omega) p)
  exact ⟨fun q hq ↦ by
      rw [hB q, ← extPlaquette_of_notMem hq, conjStarAlgAut_uTorus_extPlaquette hLy hLxLy q],
    fun j hj ↦ (hB _).trans (congrArg (· * projPlus Lx Ly) (hb.1 j hj)),
    fun i hi ↦ (hB _).trans (congrArg (· * projPlus Lx Ly) (hb.2.1 i hi)),
    (hB _).trans (congrArg (· * projPlus Lx Ly) hb.2.2.1)⟩

private lemma star_extTransOneOne_apply (ψ : extSpace Lx Ly) (x : ExtQubit Lx Ly → Bool) :
    (star (extTransOneOne Lx Ly) ψ).ofLp x =
      ψ.ofLp (x ∘ (extTransOneOneEquiv Lx Ly).symm) := by
  let S : ExtOp Lx Ly :=
    { toFun := fun ψ ↦ WithLp.toLp 2 (fun x ↦ ψ.ofLp (x ∘ (extTransOneOneEquiv Lx Ly).symm))
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hS : S = (extTransOneOne Lx Ly).adjoint := by
    rw [LinearMap.eq_adjoint_iff]; intro φ ψ
    simp only [PiLp.inner_apply, RCLike.inner_apply, extTransOneOne_apply]
    let e : (ExtQubit Lx Ly → Bool) ≃ (ExtQubit Lx Ly → Bool) :=
      { toFun := (· ∘ extTransOneOneEquiv Lx Ly), invFun := (· ∘ (extTransOneOneEquiv Lx Ly).symm)
        left_inv := fun _ ↦ by ext; simp, right_inv := fun _ ↦ by ext; simp }
    have hs : ∀ y, (S φ).ofLp y = φ.ofLp (y ∘ (extTransOneOneEquiv Lx Ly).symm) := fun _ ↦ rfl
    simp_rw [hs]
    refine (e.sum_comp (fun x ↦
      ψ.ofLp x * starRingEnd ℂ (φ.ofLp (x ∘ (extTransOneOneEquiv Lx Ly).symm)))).symm.trans ?_
    exact Finset.sum_congr rfl fun y _ ↦ by simp [e, Function.comp_assoc]
  rw [LinearMap.star_eq_adjoint, ← hS]; rfl

/-- Left unitarity of diagonal lattice translation `extTransOneOne Lx Ly`. -/
theorem star_extTransOneOne_mul_self :
    star (extTransOneOne Lx Ly) * extTransOneOne Lx Ly = 1 := by
  ext ψ x; simp only [mul_apply_eq_comp, star_extTransOneOne_apply, extTransOneOne_apply,
    one_apply_eq_self]; exact congrArg ψ.ofLp (funext fun k ↦ by simp)

/-- Right unitarity of diagonal lattice translation `extTransOneOne Lx Ly`. -/
theorem extTransOneOne_mul_star_self :
    extTransOneOne Lx Ly * star (extTransOneOne Lx Ly) = 1 := by
  ext ψ x; simp only [mul_apply_eq_comp, extTransOneOne_apply, star_extTransOneOne_apply,
    one_apply_eq_self]; exact congrArg ψ.ofLp (funext fun k ↦ by simp)

end EndMatterIdentities

/-- Diagonal lattice translation `extTransOneOne Lx Ly` packaged as a `unitary`. -/
noncomputable def extTransOneOneUnitary (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    unitary (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) :=
  ⟨extTransOneOne Lx Ly,
    Unitary.mem_iff.mpr ⟨star_extTransOneOne_mul_self, extTransOneOne_mul_star_self⟩⟩

section EndMatterAnomaly
variable {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
@[simp] lemma coe_extTransOneOneUnitary :
    (extTransOneOneUnitary Lx Ly : extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) =
      extTransOneOne Lx Ly := by rfl

/-- Adjoint translation shift $T_{(1,1)}^\dagger X_q T_{(1,1)} = X_{q - (1,1)}$. -/
theorem star_extTransOneOne_mul_extX_mul_extTransOneOne (q : TorusSite Lx Ly) :
    star (extTransOneOne Lx Ly) * extX q * extTransOneOne Lx Ly = extX (q - (1, 1)) := by
  ext ψ x; simp only [mul_apply_eq_comp, star_extTransOneOne_apply, extX_def, pauliXOp_apply,
    extTransOneOne_apply]; refine congrArg ψ.ofLp (funext fun k ↦ ?_)
  by_cases hk : extTransOneOneEquiv Lx Ly k = physIdx q
  · have hk' : k = physIdx (q - (1, 1)) := by
      rw [← extTransOneOneEquiv_symm_physIdx, ← hk, Equiv.symm_apply_apply]
    simp [bitFlip_apply, hk']
  · have hk' : k ≠ physIdx (q - (1, 1)) := fun h ↦
      hk (by rw [h, extTransOneOneEquiv_physIdx, sub_add_cancel])
    simp [bitFlip_apply, hk, hk']

/-- Adjoint translation shift $T_{(1,1)}^\dagger B_q T_{(1,1)} = B_{q - (1,1)}$. -/
theorem star_extTransOneOne_mul_extBarePlaquette_mul_extTransOneOne (q : TorusSite Lx Ly) :
    star (extTransOneOne Lx Ly) * extBarePlaquette q * extTransOneOne Lx Ly =
      extBarePlaquette (q - (1, 1)) := by
  ext ψ x; simp only [mul_apply_eq_comp, star_extTransOneOne_apply, extBarePlaquette_def,
    extBarePlaqSupport_def, pauliZProd_apply, extTransOneOne_apply]
  rw [show (x ∘ (extTransOneOneEquiv Lx Ly).symm) ∘ extTransOneOneEquiv Lx Ly = x by ext k; simp]
  congr 1; rw [Finset.prod_image (fun _ _ _ _ h ↦ physIdx_inj.mp h),
    Finset.prod_image (fun _ _ _ _ h ↦ physIdx_inj.mp h)]
  have himg : plaquetteCorners (q - (1, 1)) = (plaquetteCorners q).image (· - (1, 1)) := by
    ext p; simp only [mem_plaquetteCorners, Finset.mem_image]; refine ⟨?_, ?_⟩
    · rintro (rfl | rfl | rfl | rfl)
      exacts [⟨q, Or.inl rfl, rfl⟩, ⟨q + (1, 0), Or.inr (Or.inl rfl), add_sub_right_comm _ _ _⟩,
        ⟨q + (0, 1), Or.inr (Or.inr (Or.inl rfl)), add_sub_right_comm _ _ _⟩,
        ⟨q + (1, 1), Or.inr (Or.inr (Or.inr rfl)), by ext <;> simp⟩]
    · rintro ⟨a, ha, rfl⟩; rcases ha with rfl | rfl | rfl | rfl
      exacts [Or.inl rfl, Or.inr (Or.inl (add_sub_right_comm _ _ _)),
        Or.inr (Or.inr (Or.inl (add_sub_right_comm _ _ _))),
        Or.inr (Or.inr (Or.inr (by ext <;> simp)))]
  rw [himg, Finset.prod_image (fun _ _ _ _ h ↦ sub_left_inj.mp h)]
  exact Finset.prod_congr rfl fun p _ ↦ by simp

private lemma hatD_sq_eq (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) :
    hatD Lx Ly * hatD Lx Ly = ((uTorusEM * uTorusEM : unitary (ExtOp Lx Ly)) : ExtOp Lx Ly) *
      (projPlus Lx Ly * projEta Lx Ly) := by
  rw [hatD_def, mul_assoc, ← mul_assoc (projPlus Lx Ly), projPlus_mul_uTorusEM hLy hLxLy]
  simp only [mul_assoc, MulMemClass.coe_mul, projPlus_comm_projEta.eq]
private lemma star_hatD_sq_eq (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) :
    star (hatD Lx Ly * hatD Lx Ly) = (projPlus Lx Ly * projEta Lx Ly) *
      ((uTorus * uTorus : unitary (ExtOp Lx Ly)) : ExtOp Lx Ly) := by
  rw [hatD_sq_eq hLy hLxLy, star_mul, star_mul,
    (isStarProjection_iff'.mp isStarProjection_projPlus).2,
    (isStarProjection_iff'.mp isStarProjection_projEta).2,
    ← Unitary.coe_star, star_mul, uTorusEM_def, star_star, projPlus_comm_projEta.symm.eq]
private lemma projPlus_projEta_absorb {A : ExtOp Lx Ly} (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly)
    (hA : A ∈ extBondAlgebra Lx Ly) :
    (projPlus Lx Ly * projEta Lx Ly) * (A * (projPlus Lx Ly * projEta Lx Ly)) =
      A * projEta Lx Ly * projPlus Lx Ly := by
  have hc := (projPlus_comm_extBondAlgebra A hA).mul_left (projEta_comm_extBondAlgebra hLx hLy A hA)
  rw [← mul_assoc, hc.eq, mul_assoc, ← mul_assoc (projPlus Lx Ly * projEta Lx Ly),
    mul_assoc (projPlus Lx Ly), projPlus_comm_projEta.symm.eq, ← mul_assoc (projPlus Lx Ly),
    (isStarProjection_iff'.mp isStarProjection_projPlus).1, mul_assoc,
    (isStarProjection_iff'.mp isStarProjection_projEta).1, projPlus_comm_projEta.eq, ← mul_assoc]
private lemma hatD_sq_mul_extBond_mul_star (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx)
    {A : ExtOp Lx Ly} (hA : A ∈ extBondAlgebra Lx Ly) :
    (hatD Lx Ly * hatD Lx Ly) * A * star (hatD Lx Ly * hatD Lx Ly) =
      Unitary.conjStarAlgAut ℂ (ExtOp Lx Ly) (uTorusEM * uTorusEM) A *
        projEta Lx Ly * projPlus Lx Ly := by
  have heta : Unitary.conjStarAlgAut ℂ (ExtOp Lx Ly) (uTorusEM * uTorusEM)
      (projPlus Lx Ly * projEta Lx Ly) = projPlus Lx Ly * projEta Lx Ly := by
    rw [map_mul, conjStarAlgAut_uTorusEM_sq_projPlus hLy hLxLy, conjStarAlgAut_mul_apply,
      conjStarAlgAut_uTorusEM_projEta hLy hLxLy, conjStarAlgAut_uTorusEM_projPlus hLy hLxLy]
  calc (hatD Lx Ly * hatD Lx Ly) * A * star (hatD Lx Ly * hatD Lx Ly)
      = ((uTorusEM * uTorusEM : unitary (ExtOp Lx Ly)) : ExtOp Lx Ly) *
          ((projPlus Lx Ly * projEta Lx Ly) * (A * (projPlus Lx Ly * projEta Lx Ly))) *
          ((uTorus * uTorus : unitary (ExtOp Lx Ly)) : ExtOp Lx Ly) := by
          rw [star_hatD_sq_eq hLy hLxLy, hatD_sq_eq hLy hLxLy]; simp only [mul_assoc]
    _ = Unitary.conjStarAlgAut ℂ (ExtOp Lx Ly) (uTorusEM * uTorusEM)
          (A * (projPlus Lx Ly * projEta Lx Ly)) := by
          rw [projPlus_projEta_absorb (by omega) (by omega) hA, mul_assoc A,
            projPlus_comm_projEta.symm.eq, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
            star_mul, uTorusEM_def, star_star]
    _ = Unitary.conjStarAlgAut ℂ (ExtOp Lx Ly) (uTorusEM * uTorusEM) A *
          projEta Lx Ly * projPlus Lx Ly := by
          rw [map_mul, heta, projPlus_comm_projEta.eq, ← mul_assoc]

/-- Forward squared-duality conjugation on `extX q` (L551). -/
theorem hatD_sq_extX (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) (q : TorusSite Lx Ly) :
    (hatD Lx Ly * hatD Lx Ly) * extX q * star (hatD Lx Ly * hatD Lx Ly) =
      extX (q + (1, 1)) * projEta Lx Ly * projPlus Lx Ly := by
  rw [hatD_sq_mul_extBond_mul_star hLy hLxLy (extX_mem_extBondAlgebra q),
    conjStarAlgAut_mul_apply, conjStarAlgAut_uTorusEM_extX hLy hLxLy q,
    conjStarAlgAut_uTorusEM_extPlaquette hLy hLxLy q]

/-- Forward squared-duality conjugation on `extPlaquette q` (L551). -/
theorem hatD_sq_extPlaquette (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) (q : TorusSite Lx Ly) :
    (hatD Lx Ly * hatD Lx Ly) * extPlaquette q * star (hatD Lx Ly * hatD Lx Ly) =
      extPlaquette (q + (1, 1)) * projEta Lx Ly * projPlus Lx Ly := by
  rw [hatD_sq_mul_extBond_mul_star hLy hLxLy (extPlaquette_mem_extBondAlgebra q),
    conjStarAlgAut_mul_apply, conjStarAlgAut_uTorusEM_extPlaquette hLy hLxLy q,
    conjStarAlgAut_uTorusEM_extX hLy hLxLy (q + (1, 1))]

/-- Forward squared-duality conjugation on `extBarePlaquette q` (L551). -/
theorem hatD_sq_extBarePlaquette (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) (q : TorusSite Lx Ly) :
    (hatD Lx Ly * hatD Lx Ly) * extBarePlaquette q * star (hatD Lx Ly * hatD Lx Ly) =
      extBarePlaquette (q + (1, 1)) * projEta Lx Ly * projPlus Lx Ly := by
  have h1 : hatD Lx Ly * extBarePlaquette q = hatD Lx Ly * extPlaquette q := by
    rw [hatD_def, mul_assoc, (projPlus_comm_extBondAlgebra _ (extBarePlaquette_mem_extBondAlgebra
      (by omega) (by omega) q)).eq, ← extPlaquette_mul_projPlus,
      ← (projPlus_comm_extBondAlgebra _ (extPlaquette_mem_extBondAlgebra q)).eq, ← mul_assoc]
  rw [mul_assoc (hatD Lx Ly), mul_assoc (hatD Lx Ly), h1, ← mul_assoc, ← mul_assoc,
    hatD_sq_extPlaquette hLy hLxLy q, mul_assoc, projPlus_comm_projEta.symm.eq, ← mul_assoc,
    extPlaquette_mul_projPlus, mul_assoc, projPlus_comm_projEta.eq, ← mul_assoc]

private lemma star_hatD_sq_mul_mul_hatD_sq (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx)
    {B B' : ExtOp Lx Ly} (hB' : B' ∈ extBondAlgebra Lx Ly)
    (hconj : Unitary.conjStarAlgAut ℂ (ExtOp Lx Ly) (uTorus * uTorus) B *
        (projEta Lx Ly * projPlus Lx Ly) = B' * (projEta Lx Ly * projPlus Lx Ly)) :
    star (hatD Lx Ly * hatD Lx Ly) * B * (hatD Lx Ly * hatD Lx Ly) =
      B' * projEta Lx Ly * projPlus Lx Ly := by
  rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, star_mul, ← uTorusEM_def,
    projPlus_comm_projEta.symm.eq] at hconj
  calc star (hatD Lx Ly * hatD Lx Ly) * B * (hatD Lx Ly * hatD Lx Ly)
      = (projPlus Lx Ly * projEta Lx Ly) *
          (((uTorus * uTorus : unitary (ExtOp Lx Ly)) : ExtOp Lx Ly) * B *
            ((uTorusEM * uTorusEM : unitary (ExtOp Lx Ly)) : ExtOp Lx Ly) *
            (projPlus Lx Ly * projEta Lx Ly)) := by
          rw [star_hatD_sq_eq hLy hLxLy, hatD_sq_eq hLy hLxLy]; simp only [mul_assoc]
    _ = (projPlus Lx Ly * projEta Lx Ly) * (B' * (projPlus Lx Ly * projEta Lx Ly)) := by rw [hconj]
    _ = B' * projEta Lx Ly * projPlus Lx Ly := projPlus_projEta_absorb (by omega) (by omega) hB'
private lemma anomaly_rhs_eq (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) {B B' : ExtOp Lx Ly}
    (hB' : B' ∈ extBondAlgebra Lx Ly)
    (ht : star (extTransOneOne Lx Ly) * B * extTransOneOne Lx Ly = B') :
    B' * projEta Lx Ly * projPlus Lx Ly =
      (projEta Lx Ly * star (extTransOneOne Lx Ly)) * B *
        star (projEta Lx Ly * star (extTransOneOne Lx Ly)) * projPlus Lx Ly := by
  have hl : B' * projEta Lx Ly * projPlus Lx Ly =
      projEta Lx Ly * B' * projEta Lx Ly * projPlus Lx Ly := by
    conv_lhs => rw [← (isStarProjection_iff'.mp isStarProjection_projEta).1]
    rw [← mul_assoc B', (projEta_comm_extBondAlgebra hLx hLy B' hB').symm.eq]
  rw [hl, ← ht, star_mul, star_star, (isStarProjection_iff'.mp isStarProjection_projEta).2]
  simp only [mul_assoc]

/-- End Matter $\widehat D^2$ anomaly on bare plaquettes (`eqn:D_squared_anomaly`, L1261). -/
theorem eqn_D_squared_anomaly_barePlaquette (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx)
    (q : TorusSite Lx Ly) :
    star (hatD Lx Ly * hatD Lx Ly) * extBarePlaquette q * (hatD Lx Ly * hatD Lx Ly) =
        extBarePlaquette (q - (1, 1)) * projEta Lx Ly * projPlus Lx Ly ∧
      extBarePlaquette (q - (1, 1)) * projEta Lx Ly * projPlus Lx Ly =
        (projEta Lx Ly * star (extTransOneOne Lx Ly)) * extBarePlaquette q *
          star (projEta Lx Ly * star (extTransOneOne Lx Ly)) * projPlus Lx Ly := by
  have hanc : Unitary.conjStarAlgAut ℂ (ExtOp Lx Ly) (uTorus * uTorus) (ancZOpt q) *
      projPlus Lx Ly = projPlus Lx Ly := by
    have h := congrArg (Unitary.conjStarAlgAut ℂ (ExtOp Lx Ly) (uTorus * uTorus))
      (ancZOpt_mul_projPlus (Lx := Lx) (Ly := Ly) q)
    rwa [map_mul, conjStarAlgAut_uTorus_sq_projPlus hLy hLxLy] at h
  have hconjB : Unitary.conjStarAlgAut ℂ (ExtOp Lx Ly) (uTorus * uTorus) (extBarePlaquette q) *
      (projEta Lx Ly * projPlus Lx Ly) =
      extBarePlaquette (q - (1, 1)) * (projEta Lx Ly * projPlus Lx Ly) := by
    rw [show extBarePlaquette q = extPlaquette q * ancZOpt q by
      rw [extPlaquette_eq_mul_ancZOpt, mul_assoc, ancZOpt_mul_self, mul_one], map_mul, mul_assoc,
      conjStarAlgAut_mul_apply, conjStarAlgAut_uTorus_extPlaquette hLy hLxLy q,
      conjStarAlgAut_uTorus_extX hLy hLxLy q, projPlus_comm_projEta.symm.eq,
      ← mul_assoc _ (projPlus Lx Ly) (projEta Lx Ly), hanc, ← mul_assoc, extPlaquette_mul_projPlus,
      mul_assoc, projPlus_comm_projEta.eq]
  have hmem := extBarePlaquette_mem_extBondAlgebra (by omega) (by omega) (q - (1, 1))
  exact ⟨star_hatD_sq_mul_mul_hatD_sq hLy hLxLy hmem hconjB, anomaly_rhs_eq (by omega) (by omega)
    hmem (star_extTransOneOne_mul_extBarePlaquette_mul_extTransOneOne q)⟩

/-- End Matter $\widehat D^2$ anomaly on $X_q$ (`eqn:D_squared_anomaly`, L1262–1263). -/
theorem eqn_D_squared_anomaly_extX (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) (q : TorusSite Lx Ly) :
    star (hatD Lx Ly * hatD Lx Ly) * extX q * (hatD Lx Ly * hatD Lx Ly) =
        extX (q - (1, 1)) * projEta Lx Ly * projPlus Lx Ly ∧
      extX (q - (1, 1)) * projEta Lx Ly * projPlus Lx Ly =
        (projEta Lx Ly * star (extTransOneOne Lx Ly)) * extX q *
          star (projEta Lx Ly * star (extTransOneOne Lx Ly)) * projPlus Lx Ly := by
  have hconjX : Unitary.conjStarAlgAut ℂ (ExtOp Lx Ly) (uTorus * uTorus) (extX q) *
      (projEta Lx Ly * projPlus Lx Ly) =
      extX (q - (1, 1)) * (projEta Lx Ly * projPlus Lx Ly) := by
    rw [conjStarAlgAut_mul_apply, conjStarAlgAut_uTorus_extX hLy hLxLy q,
      conjStarAlgAut_uTorus_extPlaquette hLy hLxLy (q - (1, 1))]
  exact ⟨star_hatD_sq_mul_mul_hatD_sq hLy hLxLy (extX_mem_extBondAlgebra _) hconjX,
    anomaly_rhs_eq (by omega) (by omega) (extX_mem_extBondAlgebra _)
      (star_extTransOneOne_mul_extX_mul_extTransOneOne q)⟩
end EndMatterAnomaly
end Papers.arxiv_2512_21436
