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
public import Papers.arxiv_2512_21436.PauliWord
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Subsystem Symmetries and Linear Independence on the Torus

Formalizes the row and column subsystem symmetries `etaRow`, `etaCol`, `extEtaRow`, `extEtaCol`,
their commutation with the Xu–Moore Hamiltonians (`xuMooreHam`, `extXuMooreHam`), the global
relation `∏_j etaRow j = ∏_i etaCol i`, and the `ZMod 2` rank `L_x + L_y - 1` of the `2^{L_x +
L_y - 1}` independent symmetry operators on `physSpace Lx Ly` (`arXiv:2512.21436v1`, Eq. `eq.eta`).
-/

public section

open QuantumInformation

namespace Papers.arxiv_2512_21436

section SubsystemSymmetries

variable {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]

private lemma zmod_one_ne_zero {n : ℕ} (hn : 2 ≤ n) : (1 : ZMod n) ≠ 0 := by
  intro h
  have hv := congr_arg ZMod.val h
  rw [ZMod.val_one'' (by omega), ZMod.val_zero] at hv
  omega

omit [NeZero Lx] [NeZero Ly] in
private lemma mem_plaquetteCorners_iff {q p : TorusSite Lx Ly} :
    p ∈ plaquetteCorners q ↔
      (p.1 = q.1 ∨ p.1 = q.1 + 1) ∧ (p.2 = q.2 ∨ p.2 = q.2 + 1) := by
  rw [mem_plaquetteCorners]
  constructor
  · rintro (rfl | rfl | rfl | rfl) <;> simp
  · rintro ⟨hx | hx, hy | hy⟩
    · left; exact Prod.ext hx hy
    · right; right; left; ext <;> simp [hx, hy]
    · right; left; ext <;> simp [hx, hy]
    · right; right; right; ext <;> simp [hx, hy]

lemma etaRow_mul_self (j : ZMod Ly) : etaRow (Lx := Lx) j * etaRow (Lx := Lx) j = 1 := by
  rw [etaRow_def, pauliXProd_mul_self]

lemma etaCol_mul_self (i : ZMod Lx) : etaCol (Ly := Ly) i * etaCol (Ly := Ly) i = 1 := by
  rw [etaCol_def, pauliXProd_mul_self]

lemma extEtaRow_mul_self (j : ZMod Ly) :
    extEtaRow (Lx := Lx) j * extEtaRow (Lx := Lx) j = 1 := by
  rw [extEtaRow_def, pauliXProd_mul_self]

lemma extEtaCol_mul_self (i : ZMod Lx) :
    extEtaCol (Ly := Ly) i * extEtaCol (Ly := Ly) i = 1 := by
  rw [extEtaCol_def, pauliXProd_mul_self]

lemma etaRow_comm (j₁ j₂ : ZMod Ly) :
    Commute (etaRow (Lx := Lx) j₁) (etaRow (Lx := Lx) j₂) := by
  rw [Commute, SemiconjBy, etaRow_def, etaRow_def]
  exact pauliXProd_comm _ _

lemma etaCol_comm (i₁ i₂ : ZMod Lx) :
    Commute (etaCol (Ly := Ly) i₁) (etaCol (Ly := Ly) i₂) := by
  rw [Commute, SemiconjBy, etaCol_def, etaCol_def]
  exact pauliXProd_comm _ _

lemma etaRow_comm_etaCol (j : ZMod Ly) (i : ZMod Lx) :
    Commute (etaRow (Lx := Lx) j) (etaCol (Ly := Ly) i) := by
  rw [Commute, SemiconjBy, etaRow_def, etaCol_def]
  exact pauliXProd_comm _ _

lemma extEtaRow_comm_extEtaCol (j : ZMod Ly) (i : ZMod Lx) :
    Commute (extEtaRow (Lx := Lx) j) (extEtaCol (Ly := Ly) i) := by
  rw [Commute, SemiconjBy, extEtaRow_def, extEtaCol_def]
  exact pauliXProd_comm _ _

lemma etaRow_comm_physX (j : ZMod Ly) (q : TorusSite Lx Ly) :
    Commute (etaRow (Lx := Lx) j) (physX q) := by
  rw [etaRow_def, physX_def, ← pauliXProd_singleton]
  exact pauliXProd_comm _ _

lemma etaCol_comm_physX (i : ZMod Lx) (q : TorusSite Lx Ly) :
    Commute (etaCol (Ly := Ly) i) (physX q) := by
  rw [etaCol_def, physX_def, ← pauliXProd_singleton]
  exact pauliXProd_comm _ _

lemma extEtaRow_comm_extX (j : ZMod Ly) (q : TorusSite Lx Ly) :
    Commute (extEtaRow (Lx := Lx) j) (extX q) := by
  rw [extEtaRow_def, extX_def, ← pauliXProd_singleton]
  exact pauliXProd_comm _ _

lemma extEtaCol_comm_extX (i : ZMod Lx) (q : TorusSite Lx Ly) :
    Commute (extEtaCol (Ly := Ly) i) (extX q) := by
  rw [extEtaCol_def, extX_def, ← pauliXProd_singleton]
  exact pauliXProd_comm _ _

lemma etaRow_comm_barePlaquette (hLx : 2 ≤ Lx) (j : ZMod Ly) (q : TorusSite Lx Ly) :
    Commute (etaRow (Lx := Lx) j) (barePlaquette q) := by
  classical
  have hx1 : (1 : ZMod Lx) ≠ 0 := zmod_one_ne_zero hLx
  rw [Commute, SemiconjBy, etaRow_def, barePlaquette_def, pauliXProd_mul_pauliZProd_comm]
  have heven : Even ((Finset.univ.image (fun i : ZMod Lx ↦ bareIdx (i, j))) ∩
      ((plaquetteCorners q).image bareIdx)).card := by
    have hinter : (Finset.univ.image (fun i : ZMod Lx ↦ bareIdx (i, j))) ∩
        ((plaquetteCorners q).image bareIdx) =
        if j = q.2 ∨ j = q.2 + 1 then ({q.1, q.1 + 1} : Finset (ZMod Lx)).image
          (fun i ↦ bareIdx (i, j)) else ∅ := by
      split_ifs with hj
      · ext k
        simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨i, rfl⟩, p, hp, hpi⟩
          have hp' : p = (i, j) := bareIdx_inj.mp hpi
          rw [hp', mem_plaquetteCorners_iff] at hp
          exact ⟨i, hp.1, rfl⟩
        · rintro ⟨i, hi, rfl⟩
          refine ⟨⟨i, rfl⟩, (i, j), ?_, rfl⟩
          exact mem_plaquetteCorners_iff.mpr ⟨hi, hj⟩
      · ext k
        simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false, not_and]
        rintro ⟨i, rfl⟩ ⟨p, hp, hpi⟩
        have hp' : p = (i, j) := bareIdx_inj.mp hpi
        rw [hp', mem_plaquetteCorners_iff] at hp
        exact hj hp.2
    rw [hinter]
    split_ifs
    · rw [Finset.card_image_of_injective _ (fun a b h ↦
        (Prod.ext_iff.mp (bareIdx_inj.mp h)).1)]
      have hne : q.1 ≠ q.1 + 1 := fun h ↦ hx1 (by simpa using h.symm)
      rw [Finset.card_pair hne]
      exact even_two
    · simp
  rcases heven with ⟨k, hk⟩
  rw [hk, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]

lemma etaCol_comm_barePlaquette (hLy : 2 ≤ Ly) (i : ZMod Lx) (q : TorusSite Lx Ly) :
    Commute (etaCol (Ly := Ly) i) (barePlaquette q) := by
  classical
  have hy1 : (1 : ZMod Ly) ≠ 0 := zmod_one_ne_zero hLy
  rw [Commute, SemiconjBy, etaCol_def, barePlaquette_def, pauliXProd_mul_pauliZProd_comm]
  have heven : Even ((Finset.univ.image (fun j : ZMod Ly ↦ bareIdx (i, j))) ∩
      ((plaquetteCorners q).image bareIdx)).card := by
    have hinter : (Finset.univ.image (fun j : ZMod Ly ↦ bareIdx (i, j))) ∩
        ((plaquetteCorners q).image bareIdx) =
        if i = q.1 ∨ i = q.1 + 1 then ({q.2, q.2 + 1} : Finset (ZMod Ly)).image
          (fun j ↦ bareIdx (i, j)) else ∅ := by
      split_ifs with hi
      · ext k
        simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨j, rfl⟩, p, hp, hpi⟩
          have hp' : p = (i, j) := bareIdx_inj.mp hpi
          rw [hp', mem_plaquetteCorners_iff] at hp
          exact ⟨j, hp.2, rfl⟩
        · rintro ⟨j, hj, rfl⟩
          refine ⟨⟨j, rfl⟩, (i, j), ?_, rfl⟩
          exact mem_plaquetteCorners_iff.mpr ⟨hi, hj⟩
      · ext k
        simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false, not_and]
        rintro ⟨j, rfl⟩ ⟨p, hp, hpi⟩
        have hp' : p = (i, j) := bareIdx_inj.mp hpi
        rw [hp', mem_plaquetteCorners_iff] at hp
        exact hi hp.1
    rw [hinter]
    split_ifs
    · rw [Finset.card_image_of_injective _ (fun a b h ↦
        (Prod.ext_iff.mp (bareIdx_inj.mp h)).2)]
      have hne : q.2 ≠ q.2 + 1 := fun h ↦ hy1 (by simpa using h.symm)
      rw [Finset.card_pair hne]
      exact even_two
    · simp
  rcases heven with ⟨k, hk⟩
  rw [hk, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]

lemma etaRow_comm_xuMooreHam (hLx : 2 ≤ Lx) (j : ZMod Ly) (g : ℝ) :
    Commute (etaRow (Lx := Lx) j) (xuMooreHam g) := by
  rw [xuMooreHam_def]
  refine Commute.neg_right (Commute.sum_right Finset.univ _ _ fun q _ ↦ ?_)
  exact Commute.add_right ((etaRow_comm_barePlaquette hLx j q).smul_right _)
    ((etaRow_comm_physX j q).smul_right _)

lemma etaCol_comm_xuMooreHam (hLy : 2 ≤ Ly) (i : ZMod Lx) (g : ℝ) :
    Commute (etaCol (Ly := Ly) i) (xuMooreHam g) := by
  rw [xuMooreHam_def]
  refine Commute.neg_right (Commute.sum_right Finset.univ _ _ fun q _ ↦ ?_)
  exact Commute.add_right ((etaCol_comm_barePlaquette hLy i q).smul_right _)
    ((etaCol_comm_physX i q).smul_right _)

lemma extEtaRow_comm_extBarePlaquette (hLx : 2 ≤ Lx) (j : ZMod Ly) (q : TorusSite Lx Ly) :
    Commute (extEtaRow (Lx := Lx) j) (extBarePlaquette q) := by
  rw [← physLift_etaRow, ← physLift_barePlaquette]
  exact (etaRow_comm_barePlaquette hLx j q).map (physLift Lx Ly)

lemma extEtaCol_comm_extBarePlaquette (hLy : 2 ≤ Ly) (i : ZMod Lx) (q : TorusSite Lx Ly) :
    Commute (extEtaCol (Ly := Ly) i) (extBarePlaquette q) := by
  rw [← physLift_etaCol, ← physLift_barePlaquette]
  exact (etaCol_comm_barePlaquette hLy i q).map (physLift Lx Ly)

lemma extEtaRow_comm_ancZ (j : ZMod Ly) (s : BoundarySite Lx Ly) :
    Commute (extEtaRow (Lx := Lx) j) (ancZ s) := by
  rw [Commute, SemiconjBy, extEtaRow_def, ancZ_def, ← pauliZProd_singleton,
    pauliXProd_mul_pauliZProd_comm]
  have hinter : (Finset.univ.image (fun i : ZMod Lx ↦ physIdx (i, j))) ∩ {ancIdx s} = ∅ := by
    ext k
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro ⟨i, rfl⟩ h
    exact physIdx_ne_ancIdx (i, j) s h
  rw [hinter, Finset.card_empty, pow_zero, one_smul]

lemma extEtaCol_comm_ancZ (i : ZMod Lx) (s : BoundarySite Lx Ly) :
    Commute (extEtaCol (Ly := Ly) i) (ancZ s) := by
  rw [Commute, SemiconjBy, extEtaCol_def, ancZ_def, ← pauliZProd_singleton,
    pauliXProd_mul_pauliZProd_comm]
  have hinter : (Finset.univ.image (fun j : ZMod Ly ↦ physIdx (i, j))) ∩ {ancIdx s} = ∅ := by
    ext k
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro ⟨j, rfl⟩ h
    exact physIdx_ne_ancIdx (i, j) s h
  rw [hinter, Finset.card_empty, pow_zero, one_smul]

lemma extEtaRow_comm_ancZOpt (j : ZMod Ly) (q : TorusSite Lx Ly) :
    Commute (extEtaRow (Lx := Lx) j) (ancZOpt q) := by
  by_cases h : q.1 = 0 ∨ q.2 = 0
  · rw [ancZOpt_of_mem h]; exact extEtaRow_comm_ancZ j ⟨q, h⟩
  · rw [ancZOpt_of_notMem h]; exact Commute.one_right _

lemma extEtaCol_comm_ancZOpt (i : ZMod Lx) (q : TorusSite Lx Ly) :
    Commute (extEtaCol (Ly := Ly) i) (ancZOpt q) := by
  by_cases h : q.1 = 0 ∨ q.2 = 0
  · rw [ancZOpt_of_mem h]; exact extEtaCol_comm_ancZ i ⟨q, h⟩
  · rw [ancZOpt_of_notMem h]; exact Commute.one_right _

lemma extEtaRow_comm_extPlaquette (hLx : 2 ≤ Lx) (j : ZMod Ly) (q : TorusSite Lx Ly) :
    Commute (extEtaRow (Lx := Lx) j) (extPlaquette q) := by
  rw [extPlaquette_eq_mul_ancZOpt]
  exact (extEtaRow_comm_extBarePlaquette hLx j q).mul_right (extEtaRow_comm_ancZOpt j q)

lemma extEtaCol_comm_extPlaquette (hLy : 2 ≤ Ly) (i : ZMod Lx) (q : TorusSite Lx Ly) :
    Commute (extEtaCol (Ly := Ly) i) (extPlaquette q) := by
  rw [extPlaquette_eq_mul_ancZOpt]
  exact (extEtaCol_comm_extBarePlaquette hLy i q).mul_right (extEtaCol_comm_ancZOpt i q)

lemma extEtaRow_comm_extXuMooreHam (hLx : 2 ≤ Lx) (j : ZMod Ly) (g : ℝ) :
    Commute (extEtaRow (Lx := Lx) j) (extXuMooreHam g) := by
  rw [extXuMooreHam_def]
  refine Commute.sum_right Finset.univ _ _ fun q _ ↦ ?_
  exact Commute.add_right ((extEtaRow_comm_extPlaquette hLx j q).smul_right _)
    ((extEtaRow_comm_extX j q).smul_right _)

lemma extEtaCol_comm_extXuMooreHam (hLy : 2 ≤ Ly) (i : ZMod Lx) (g : ℝ) :
    Commute (extEtaCol (Ly := Ly) i) (extXuMooreHam g) := by
  rw [extXuMooreHam_def]
  refine Commute.sum_right Finset.univ _ _ fun q _ ↦ ?_
  exact Commute.add_right ((extEtaCol_comm_extPlaquette hLy i q).smul_right _)
    ((extEtaCol_comm_extX i q).smul_right _)

theorem prod_etaRow_eq_allX :
    Finset.univ.noncommProd (etaRow (Lx := Lx) (Ly := Ly))
      (fun j₁ _ j₂ _ _ ↦ etaRow_comm j₁ j₂) = pauliXProd Finset.univ := by
  classical
  have hrec : ∀ (S : Finset (ZMod Ly))
      (hS : (↑S : Set (ZMod Ly)).Pairwise (Function.onFun Commute (etaRow (Lx := Lx)))),
      S.noncommProd (etaRow (Lx := Lx)) hS =
        pauliXProd (S.biUnion (fun j ↦ Finset.univ.image (fun i : ZMod Lx ↦ bareIdx (i, j)))) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty =>
        rw [Finset.noncommProd_empty, Finset.biUnion_empty, pauliXProd_empty]
    | insert j S hj ih =>
        rw [Finset.noncommProd_insert_of_notMem S j _ hS hj,
          ih (hS.mono (Finset.subset_insert j S)), etaRow_def, pauliXProd_mul,
          Finset.biUnion_insert]
        congr 1
        refine Disjoint.symmDiff_eq_sup ?_
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hk1
        simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and] at hk2
        rcases hk1 with ⟨i₁, rfl⟩
        rcases hk2 with ⟨j', hj', i₂, h'⟩
        have heq := Prod.ext_iff.mp (bareIdx_inj.mp h')
        dsimp only at heq
        exact hj (heq.2 ▸ hj')
  refine (hrec Finset.univ _).trans ?_
  congr 1
  ext k
  simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and, iff_true]
  exact ⟨((bareIdxEquiv Lx Ly).symm k).2, ((bareIdxEquiv Lx Ly).symm k).1, bareIdx_symm_apply k⟩

theorem prod_etaCol_eq_allX :
    Finset.univ.noncommProd (etaCol (Lx := Lx) (Ly := Ly))
      (fun i₁ _ i₂ _ _ ↦ etaCol_comm i₁ i₂) = pauliXProd Finset.univ := by
  classical
  have hrec : ∀ (S : Finset (ZMod Lx))
      (hS : (↑S : Set (ZMod Lx)).Pairwise (Function.onFun Commute (etaCol (Ly := Ly)))),
      S.noncommProd (etaCol (Ly := Ly)) hS =
        pauliXProd (S.biUnion (fun i ↦ Finset.univ.image (fun j : ZMod Ly ↦ bareIdx (i, j)))) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty =>
        rw [Finset.noncommProd_empty, Finset.biUnion_empty, pauliXProd_empty]
    | insert i S hi ih =>
        rw [Finset.noncommProd_insert_of_notMem S i _ hS hi,
          ih (hS.mono (Finset.subset_insert i S)), etaCol_def, pauliXProd_mul,
          Finset.biUnion_insert]
        congr 1
        refine Disjoint.symmDiff_eq_sup ?_
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hk1
        simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and] at hk2
        rcases hk1 with ⟨j₁, rfl⟩
        rcases hk2 with ⟨i', hi', j₂, h'⟩
        have heq := Prod.ext_iff.mp (bareIdx_inj.mp h')
        dsimp only at heq
        exact hi (heq.1 ▸ hi')
  refine (hrec Finset.univ _).trans ?_
  congr 1
  ext k
  simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and, iff_true]
  exact ⟨((bareIdxEquiv Lx Ly).symm k).1, ((bareIdxEquiv Lx Ly).symm k).2, bareIdx_symm_apply k⟩

theorem prod_etaRow_eq_prod_etaCol :
    Finset.univ.noncommProd (etaRow (Lx := Lx) (Ly := Ly))
      (fun j₁ _ j₂ _ _ ↦ etaRow_comm j₁ j₂) =
      Finset.univ.noncommProd (etaCol (Lx := Lx) (Ly := Ly))
        (fun i₁ _ i₂ _ _ ↦ etaCol_comm i₁ i₂) :=
  prod_etaRow_eq_allX.trans prod_etaCol_eq_allX.symm

theorem prod_extEtaRow_eq_prod_extEtaCol :
    Finset.univ.noncommProd (extEtaRow (Lx := Lx) (Ly := Ly))
      (fun j₁ _ j₂ _ _ ↦ extEtaRow_comm j₁ j₂) =
      Finset.univ.noncommProd (extEtaCol (Lx := Lx) (Ly := Ly))
        (fun i₁ _ i₂ _ _ ↦ extEtaCol_comm i₁ i₂) := by
  have h1 : Finset.univ.noncommProd (extEtaRow (Lx := Lx) (Ly := Ly))
      (fun j₁ _ j₂ _ _ ↦ extEtaRow_comm j₁ j₂) =
      physLift Lx Ly (Finset.univ.noncommProd (etaRow (Lx := Lx) (Ly := Ly))
        (fun j₁ _ j₂ _ _ ↦ etaRow_comm j₁ j₂)) := by
    refine Eq.trans ?_ (Finset.map_noncommProd _ _ _ (physLift Lx Ly)).symm
    exact Finset.noncommProd_congr rfl (fun j _ ↦ (physLift_etaRow j).symm) _
  have h2 : Finset.univ.noncommProd (extEtaCol (Lx := Lx) (Ly := Ly))
      (fun i₁ _ i₂ _ _ ↦ extEtaCol_comm i₁ i₂) =
      physLift Lx Ly (Finset.univ.noncommProd (etaCol (Lx := Lx) (Ly := Ly))
        (fun i₁ _ i₂ _ _ ↦ etaCol_comm i₁ i₂)) := by
    refine Eq.trans ?_ (Finset.map_noncommProd _ _ _ (physLift Lx Ly)).symm
    exact Finset.noncommProd_congr rfl (fun i _ ↦ (physLift_etaCol i).symm) _
  rw [h1, h2, prod_etaRow_eq_prod_etaCol]

/-- Row symmetry indicator vector on `TorusSite Lx Ly` over `ZMod 2`. -/
def etaRowVec (j : ZMod Ly) : TorusSite Lx Ly → ZMod 2 :=
  fun q ↦ if q.2 = j then 1 else 0

omit [NeZero Lx] [NeZero Ly] in
lemma etaRowVec_def (j : ZMod Ly) :
    etaRowVec (Lx := Lx) (Ly := Ly) j = fun q ↦ if q.2 = j then 1 else 0 := by rfl

omit [NeZero Lx] [NeZero Ly] in
@[simp]
lemma etaRowVec_apply (j : ZMod Ly) (q : TorusSite Lx Ly) :
    etaRowVec (Lx := Lx) (Ly := Ly) j q = if q.2 = j then 1 else 0 := by rfl

/-- Column symmetry indicator vector on `TorusSite Lx Ly` over `ZMod 2`. -/
def etaColVec (i : ZMod Lx) : TorusSite Lx Ly → ZMod 2 :=
  fun q ↦ if q.1 = i then 1 else 0

omit [NeZero Lx] [NeZero Ly] in
lemma etaColVec_def (i : ZMod Lx) :
    etaColVec (Lx := Lx) (Ly := Ly) i = fun q ↦ if q.1 = i then 1 else 0 := by rfl

omit [NeZero Lx] [NeZero Ly] in
@[simp]
lemma etaColVec_apply (i : ZMod Lx) (q : TorusSite Lx Ly) :
    etaColVec (Lx := Lx) (Ly := Ly) i q = if q.1 = i then 1 else 0 := by rfl

/-- The `Lx + Ly - 1` independent symmetry vectors indexed by `ZMod Ly ⊕ {i : ZMod Lx // i ≠ 0}`. -/
def indSymmVec (Lx Ly : ℕ) :
    (ZMod Ly ⊕ {i : ZMod Lx // i ≠ 0}) → (TorusSite Lx Ly → ZMod 2)
  | Sum.inl j => etaRowVec j
  | Sum.inr i => etaColVec i.1

omit [NeZero Lx] [NeZero Ly] in
@[simp]
lemma indSymmVec_inl (j : ZMod Ly) : indSymmVec Lx Ly (Sum.inl j) = etaRowVec j := by rfl

omit [NeZero Lx] [NeZero Ly] in
@[simp]
lemma indSymmVec_inr (i : {i : ZMod Lx // i ≠ 0}) :
    indSymmVec Lx Ly (Sum.inr i) = etaColVec i.1 := by rfl

theorem linearIndependent_indSymmVec :
    LinearIndependent (ZMod 2) (indSymmVec Lx Ly) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have heval : ∀ q : TorusSite Lx Ly,
      (∑ x : ZMod Ly ⊕ {i : ZMod Lx // i ≠ 0}, g x * indSymmVec Lx Ly x q) = 0 := fun q ↦ by
    have hq := congr_fun hg q
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hq
  have hrow : ∀ j : ZMod Ly, g (Sum.inl j) = 0 := fun j ↦ by
    have hq := heval (0, j)
    rw [Fintype.sum_sum_type] at hq
    have hcol0 : (∑ i : {i : ZMod Lx // i ≠ 0},
        g (Sum.inr i) * indSymmVec Lx Ly (Sum.inr i) (0, j)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [i.2.symm]
    rw [hcol0, add_zero] at hq
    simpa [Finset.sum_ite_eq'] using hq
  have hcol : ∀ i : {i : ZMod Lx // i ≠ 0}, g (Sum.inr i) = 0 := fun i ↦ by
    have hq := heval (i.1, 0)
    rw [Fintype.sum_sum_type] at hq
    have hrow0 : (∑ j : ZMod Ly, g (Sum.inl j) * indSymmVec Lx Ly (Sum.inl j) (i.1, 0)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [hrow j]
    rw [hrow0, zero_add, Finset.sum_eq_single i] at hq
    · simpa using hq
    · intro x _ hx
      have hne : i.1 ≠ x.1 := fun h ↦ hx (Subtype.ext h.symm)
      simp [hne]
    · simp
  rintro (j | i)
  · exact hrow j
  · exact hcol i

theorem span_indSymmVec_eq_span_etaVec :
    Submodule.span (ZMod 2) (Set.range (indSymmVec Lx Ly)) =
      Submodule.span (ZMod 2)
        (Set.range (etaRowVec (Lx := Lx) (Ly := Ly)) ∪
          Set.range (etaColVec (Lx := Lx) (Ly := Ly))) := by
  classical
  apply le_antisymm
  · refine Submodule.span_mono ?_
    rintro _ ⟨j | i, rfl⟩
    · exact Or.inl ⟨j, rfl⟩
    · exact Or.inr ⟨i.1, rfl⟩
  · refine Submodule.span_le.mpr ?_
    rintro v (⟨j, rfl⟩ | ⟨i, rfl⟩)
    · exact Submodule.subset_span ⟨Sum.inl j, rfl⟩
    · by_cases hi : i = 0
      · subst hi
        have hsum : etaColVec (Lx := Lx) (Ly := Ly) 0 =
            (∑ j : ZMod Ly, etaRowVec (Lx := Lx) (Ly := Ly) j) +
              ∑ i : {i : ZMod Lx // i ≠ 0}, etaColVec (Lx := Lx) (Ly := Ly) i.1 := by
          ext q
          simp only [Pi.add_apply, Finset.sum_apply, etaColVec_apply, etaRowVec_apply]
          have hr : (∑ j : ZMod Ly, if q.2 = j then (1 : ZMod 2) else 0) = 1 := by
            simp [Finset.sum_ite_eq]
          rw [hr]
          by_cases hq1 : q.1 = 0
          · have hc : (∑ i : {i : ZMod Lx // i ≠ 0},
                if q.1 = i.1 then (1 : ZMod 2) else 0) = 0 :=
              Finset.sum_eq_zero fun i _ ↦ by
                have hne : q.1 ≠ i.1 := by simpa [hq1] using i.2.symm
                simp [hne]
            rw [hc]
            simp [hq1]
          · have hc : (∑ i : {i : ZMod Lx // i ≠ 0},
                if q.1 = i.1 then (1 : ZMod 2) else 0) = 1 := by
              rw [Finset.sum_eq_single (⟨q.1, hq1⟩ : {i : ZMod Lx // i ≠ 0})]
              · simp
              · intro i _ hi
                have hne : q.1 ≠ i.1 := fun h ↦ hi (Subtype.ext h.symm)
                simp [hne]
              · simp
            rw [hc]
            simp only [hq1, ↓reduceIte]
            decide
        rw [hsum]
        exact Submodule.add_mem _
          (Submodule.sum_mem _ fun j _ ↦ Submodule.subset_span ⟨Sum.inl j, rfl⟩)
          (Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ⟨Sum.inr i, rfl⟩)
      · exact Submodule.subset_span ⟨Sum.inr ⟨i, hi⟩, rfl⟩

theorem finrank_span_etaVec :
    Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2)
        (Set.range (etaRowVec (Lx := Lx) (Ly := Ly)) ∪
          Set.range (etaColVec (Lx := Lx) (Ly := Ly)))) = Lx + Ly - 1 := by
  classical
  rw [← span_indSymmVec_eq_span_etaVec, finrank_span_eq_card (linearIndependent_indSymmVec)]
  rw [Fintype.card_sum, ZMod.card]
  have hcol : Fintype.card {i : ZMod Lx // i ≠ 0} = Lx - 1 := by
    have hs := Fintype.card_subtype_compl (fun i : ZMod Lx ↦ i = 0)
    have h0 : Fintype.card {i : ZMod Lx // i = 0} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨0, rfl⟩, fun ⟨i, hi⟩ ↦ Subtype.ext hi⟩
    rw [h0, ZMod.card] at hs
    exact hs
  rw [hcol]
  have hLx := NeZero.pos Lx
  omega

/-- Subset product of the `Lx + Ly - 1` independent subsystem symmetries on `physSpace`. -/
def symmSubsetProd (p : (ZMod Ly → Bool) × ({i : ZMod Lx // i ≠ 0} → Bool)) :
    physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly :=
  (Finset.univ.noncommProd (fun j : ZMod Ly ↦ if p.1 j then etaRow j else 1)
    (fun j₁ _ j₂ _ _ ↦ by
      change Commute (if p.1 j₁ then etaRow j₁ else 1) (if p.1 j₂ then etaRow j₂ else 1)
      split_ifs
      · exact etaRow_comm j₁ j₂
      · exact Commute.one_right _
      · exact Commute.one_left _
      · exact Commute.one_left _)) *
  (Finset.univ.noncommProd (fun i : {i : ZMod Lx // i ≠ 0} ↦ if p.2 i then etaCol i.1 else 1)
    (fun i₁ _ i₂ _ _ ↦ by
      change Commute (if p.2 i₁ then etaCol i₁.1 else 1) (if p.2 i₂ then etaCol i₂.1 else 1)
      split_ifs
      · exact etaCol_comm i₁.1 i₂.1
      · exact Commute.one_right _
      · exact Commute.one_left _
      · exact Commute.one_left _))

lemma symmSubsetProd_def
    (p : (ZMod Ly → Bool) × ({i : ZMod Lx // i ≠ 0} → Bool)) :
    symmSubsetProd (Lx := Lx) (Ly := Ly) p =
      (Finset.univ.noncommProd (fun j : ZMod Ly ↦ if p.1 j then etaRow j else 1)
        (fun j₁ _ j₂ _ _ ↦ by
          change Commute (if p.1 j₁ then etaRow j₁ else 1) (if p.1 j₂ then etaRow j₂ else 1)
          split_ifs
          · exact etaRow_comm j₁ j₂
          · exact Commute.one_right _
          · exact Commute.one_left _
          · exact Commute.one_left _)) *
      (Finset.univ.noncommProd (fun i : {i : ZMod Lx // i ≠ 0} ↦ if p.2 i then etaCol i.1 else 1)
        (fun i₁ _ i₂ _ _ ↦ by
          change Commute (if p.2 i₁ then etaCol i₁.1 else 1) (if p.2 i₂ then etaCol i₂.1 else 1)
          split_ifs
          · exact etaCol_comm i₁.1 i₂.1
          · exact Commute.one_right _
          · exact Commute.one_left _
          · exact Commute.one_left _)) := by
  rfl

private def symmSubsetSupport
    (p : (ZMod Ly → Bool) × ({i : ZMod Lx // i ≠ 0} → Bool)) : Finset (Fin (Lx * Ly)) :=
  (Finset.univ.filter (fun q : TorusSite Lx Ly ↦
    xor (p.1 q.2) (if h : q.1 = 0 then false else p.2 ⟨q.1, h⟩))).image bareIdx

private lemma symmSubsetProd_eq_pauliXProd
    (p : (ZMod Ly → Bool) × ({i : ZMod Lx // i ≠ 0} → Bool)) :
    symmSubsetProd (Lx := Lx) (Ly := Ly) p = pauliXProd (symmSubsetSupport p) := by
  classical
  have hrow : ∀ (S : Finset (ZMod Ly))
      (hS : (↑S : Set (ZMod Ly)).Pairwise
        (Function.onFun Commute (fun j ↦ if p.1 j then etaRow (Lx := Lx) j else 1))),
      S.noncommProd (fun j ↦ if p.1 j then etaRow (Lx := Lx) j else 1) hS =
        pauliXProd ((Finset.univ.filter (fun q : TorusSite Lx Ly ↦
          q.2 ∈ S ∧ p.1 q.2 = true)).image bareIdx) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty =>
        rw [Finset.noncommProd_empty, Finset.filter_false_of_mem (by simp),
          Finset.image_empty, pauliXProd_empty]
    | insert j S hj ih =>
        rw [Finset.noncommProd_insert_of_notMem S j _ hS hj,
          ih (hS.mono (Finset.subset_insert j S))]
        by_cases hpj : p.1 j = true
        · simp only [hpj, ↓reduceIte, etaRow_def, pauliXProd_mul]
          congr 1
          ext k
          simp only [Finset.mem_symmDiff, Finset.mem_image, Finset.mem_univ, true_and,
            Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro (⟨⟨i, rfl⟩, hnot⟩ | ⟨⟨q, ⟨hqS, hqp⟩, rfl⟩, hnot⟩)
            · exact ⟨(i, j), ⟨Or.inl rfl, hpj⟩, rfl⟩
            · exact ⟨q, ⟨Or.inr hqS, hqp⟩, rfl⟩
          · rintro ⟨q, ⟨hqj | hqS, hqp⟩, rfl⟩
            · left
              refine ⟨⟨q.1, congrArg (fun b ↦ bareIdx (q.1, b)) hqj.symm⟩, ?_⟩
              rintro ⟨q', ⟨hq'S, _⟩, hqq'⟩
              have heq := Prod.ext_iff.mp (bareIdx_inj.mp hqq')
              exact hj (hqj ▸ heq.2 ▸ hq'S)
            · right
              refine ⟨⟨q, ⟨hqS, hqp⟩, rfl⟩, ?_⟩
              rintro ⟨i, hi⟩
              have heq := Prod.ext_iff.mp (bareIdx_inj.mp hi)
              have hjq : j = q.2 := heq.2
              exact hj (hjq ▸ hqS)
        · have hpjf : p.1 j = false := Bool.eq_false_iff.mpr hpj
          simp only [hpjf, Bool.false_eq_true, ↓reduceIte, one_mul]
          congr 2
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro ⟨hqS, hqp⟩
            exact ⟨Or.inr hqS, hqp⟩
          · rintro ⟨rfl | hqS, hqp⟩
            · exact absurd hqp hpj
            · exact ⟨hqS, hqp⟩
  have hcol : ∀ (S : Finset {i : ZMod Lx // i ≠ 0})
      (hS : (↑S : Set {i : ZMod Lx // i ≠ 0}).Pairwise
        (Function.onFun Commute (fun i ↦ if p.2 i then etaCol (Ly := Ly) i.1 else 1))),
      S.noncommProd (fun i ↦ if p.2 i then etaCol (Ly := Ly) i.1 else 1) hS =
        pauliXProd ((Finset.univ.filter (fun q : TorusSite Lx Ly ↦
          ∃ h : q.1 ≠ 0, ⟨q.1, h⟩ ∈ S ∧ p.2 ⟨q.1, h⟩ = true)).image bareIdx) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty =>
        rw [Finset.noncommProd_empty, Finset.filter_false_of_mem (by simp),
          Finset.image_empty, pauliXProd_empty]
    | insert i S hi ih =>
        rw [Finset.noncommProd_insert_of_notMem S i _ hS hi,
          ih (hS.mono (Finset.subset_insert i S))]
        by_cases hpi : p.2 i = true
        · simp only [hpi, ↓reduceIte, etaCol_def, pauliXProd_mul]
          congr 1
          ext k
          simp only [Finset.mem_symmDiff, Finset.mem_image, Finset.mem_univ, true_and,
            Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro (⟨⟨j, rfl⟩, _⟩ | ⟨⟨q, ⟨hq0, hqS, hqp⟩, rfl⟩, _⟩)
            · exact ⟨(i.1, j), ⟨i.2, Or.inl rfl, hpi⟩, rfl⟩
            · exact ⟨q, ⟨hq0, Or.inr hqS, hqp⟩, rfl⟩
          · rintro ⟨q, ⟨hq0, hqi | hqS, hqp⟩, rfl⟩
            · left
              have hq1 : i.1 = q.1 := by simpa using congrArg Subtype.val hqi.symm
              refine ⟨⟨q.2, congrArg (fun a ↦ bareIdx (a, q.2)) hq1⟩, ?_⟩
              rintro ⟨q', ⟨hq0', hqS', _⟩, hqj⟩
              have heq := Prod.ext_iff.mp (bareIdx_inj.mp hqj)
              have hsub : i = ⟨q'.1, hq0'⟩ := Subtype.ext (hq1.trans heq.1.symm)
              exact hi (hsub ▸ hqS')
            · right
              refine ⟨⟨q, ⟨hq0, hqS, hqp⟩, rfl⟩, ?_⟩
              rintro ⟨j, hj⟩
              have heq := Prod.ext_iff.mp (bareIdx_inj.mp hj)
              have hsub : i = ⟨q.1, hq0⟩ := Subtype.ext heq.1
              exact hi (hsub ▸ hqS)
        · have hpif : p.2 i = false := Bool.eq_false_iff.mpr hpi
          simp only [hpif, Bool.false_eq_true, ↓reduceIte, one_mul]
          congr 2
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro ⟨hq0, hqS, hqp⟩
            exact ⟨hq0, Or.inr hqS, hqp⟩
          · rintro ⟨hq0, hqi | hqS, hqp⟩
            · have heq : (⟨q.1, hq0⟩ : {i : ZMod Lx // i ≠ 0}) = i := hqi
              rw [heq] at hqp
              exact absurd hqp hpi
            · exact ⟨hq0, hqS, hqp⟩
  have hrow' := hrow Finset.univ (fun j₁ _ j₂ _ _ ↦ by
    change Commute (if p.1 j₁ then etaRow (Lx := Lx) j₁ else 1)
      (if p.1 j₂ then etaRow (Lx := Lx) j₂ else 1)
    split_ifs
    · exact etaRow_comm j₁ j₂
    · exact Commute.one_right _
    · exact Commute.one_left _
    · exact Commute.one_left _)
  have hcol' := hcol Finset.univ (fun i₁ _ i₂ _ _ ↦ by
    change Commute (if p.2 i₁ then etaCol (Ly := Ly) i₁.1 else 1)
      (if p.2 i₂ then etaCol (Ly := Ly) i₂.1 else 1)
    split_ifs
    · exact etaCol_comm i₁.1 i₂.1
    · exact Commute.one_right _
    · exact Commute.one_left _
    · exact Commute.one_left _)
  refine (symmSubsetProd_def p).trans ?_
  rw [hrow', hcol', pauliXProd_mul]
  congr 1
  ext k
  simp only [symmSubsetSupport, Finset.mem_symmDiff, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  have hk : ∃ q : TorusSite Lx Ly, bareIdx q = k :=
    ⟨(bareIdxEquiv Lx Ly).symm k, bareIdx_symm_apply k⟩
  rcases hk with ⟨q, rfl⟩
  simp only [bareIdx_inj, exists_eq_right]
  by_cases hq0 : q.1 = 0
  · simp [hq0]
  · cases h1 : p.1 q.2 <;> cases h2 : p.2 ⟨q.1, hq0⟩ <;> simp [hq0, h2]

theorem symmSubsetProd_injective :
    Function.Injective (symmSubsetProd (Lx := Lx) (Ly := Ly)) := by
  intro p₁ p₂ hp
  rw [symmSubsetProd_eq_pauliXProd, symmSubsetProd_eq_pauliXProd] at hp
  have hmul : pauliXProd (symmSubsetSupport p₁) * pauliZProd (∅ : Finset (Fin (Lx * Ly))) =
      pauliXProd (symmSubsetSupport p₂) * pauliZProd (∅ : Finset (Fin (Lx * Ly))) := by
    simpa using hp
  have hsup := (pauliWord_inj hmul).1
  have hmem : ∀ (p : (ZMod Ly → Bool) × ({i : ZMod Lx // i ≠ 0} → Bool))
      (q : TorusSite Lx Ly), bareIdx q ∈ symmSubsetSupport p ↔
      xor (p.1 q.2) (if h : q.1 = 0 then false else p.2 ⟨q.1, h⟩) = true := by
    intro p q
    simp [symmSubsetSupport]
  have hfst : p₁.1 = p₂.1 := by
    ext j
    have hq : bareIdx (0, j) ∈ symmSubsetSupport p₁ ↔ bareIdx (0, j) ∈ symmSubsetSupport p₂ :=
      by rw [hsup]
    simpa [hmem] using hq
  have hsnd : p₁.2 = p₂.2 := by
    ext i
    have hq : bareIdx (i.1, 0) ∈ symmSubsetSupport p₁ ↔
        bareIdx (i.1, 0) ∈ symmSubsetSupport p₂ := by rw [hsup]
    rw [hmem, hmem] at hq
    simp only [i.2, ↓reduceDIte] at hq
    have h0 : p₁.1 0 = p₂.1 0 := congrFun hfst 0
    rw [h0] at hq
    cases hb : p₂.1 0 <;> cases hc₁ : p₁.2 i <;> cases hc₂ : p₂.2 i <;>
      simp [hb, hc₁, hc₂] at hq ⊢
  exact Prod.ext hfst hsnd

theorem card_range_symmSubsetProd :
    @Fintype.card (Set.range (symmSubsetProd (Lx := Lx) (Ly := Ly)))
      (by classical exact Set.fintypeRange _) = 2 ^ (Lx + Ly - 1) := by
  classical
  let : Fintype (Set.range (symmSubsetProd (Lx := Lx) (Ly := Ly))) := Set.fintypeRange _
  have e : ((ZMod Ly → Bool) × ({i : ZMod Lx // i ≠ 0} → Bool)) ≃
      Set.range (symmSubsetProd (Lx := Lx) (Ly := Ly)) :=
    Equiv.ofBijective (fun p ↦ ⟨symmSubsetProd p, p, rfl⟩)
      ⟨fun _ _ h ↦ symmSubsetProd_injective (congrArg Subtype.val h),
        fun ⟨_, p, hp⟩ ↦ ⟨p, Subtype.ext hp⟩⟩
  rw [← Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_bool, ZMod.card]
  have hcol : Fintype.card {i : ZMod Lx // i ≠ 0} = Lx - 1 := by
    have hs := Fintype.card_subtype_compl (fun i : ZMod Lx ↦ i = 0)
    have h0 : Fintype.card {i : ZMod Lx // i = 0} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨0, rfl⟩, fun ⟨i, hi⟩ ↦ Subtype.ext hi⟩
    rw [h0, ZMod.card] at hs
    exact hs
  rw [hcol, ← pow_add]
  have hLx := NeZero.pos Lx
  congr 1
  omega

end SubsystemSymmetries

end Papers.arxiv_2512_21436
