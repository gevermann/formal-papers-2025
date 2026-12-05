module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marwa Ennaceur, Amel Jadlaoui, "Hodge
   Laplacians on Weighted Simplicial Complexes: Forms, Closures, and Bounded Realizations",
   arXiv:2510.15546, https://arxiv.org/abs/2510.15546. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marwa Ennaceur and Amel Jadlaoui, "Hodge Laplacians on Weighted Simplicial Complexes: Forms,
Closures, and Bounded Realizations", arXiv:2510.15546, https://arxiv.org/abs/2510.15546.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2510_15546/README.md.
-/

public import Papers.arxiv_2510_15546.TopDegreeKernel

import Mathlib.SetTheory.Cardinal.Order

/-!
# Top-Degree Hodge Laplacian: Line-Complex Reduction and Operator Bounds

Formalizes Section 6 (`subsec:line-complex`: `thm:kn-esa`, `eq:Delta-n-local-skew`,
`eq:Delta-n-local-sym`, `cor:kn-line-degree`, and `rem:BaKe-thm63`) of Ennaceur and Jadlaoui
(`arXiv:2510.15546`) under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2510_15546`:

* `cofaceEquivOfClique`, `canonicalHodgeBlock_top_eq`, `hodgeBlockFun_ref_eq`:
  local top-degree coordinate formulas in skew and canonical color-ordered bases.
* `topSchrodingerOpOfRef`, `topSchrodingerOp`, `isSelfAdjoint_topSchrodingerOpOfRef`,
  `opNorm_topSchrodingerOpOfRef_le`, `lineComplexUnitaryOfRef_hodgeBlockFun_eq`:
  symmetrized line-complex Schrödinger operator `A_η + Q(V_n)` and pointwise core intertwining.
* `topHodgeCoreLM`, `topHodgeOp`, `toCochain_topHodgeOp`, `lineComplexUnitaryOfRef_topHodgeOp_eq`,
  `topHodgeOp_isFormalAdjoint`, `norm_topHodgeOp_le`, `topHodgeBoundedOp`,
  `isSelfAdjoint_topHodgeBoundedOp`, `opNorm_topHodgeBoundedOp_le`,
  `lineComplexUnitaryOfRef_intertwines_topHodgeBoundedOp`,
  `lineComplexUnitary_intertwines_topHodgeBoundedOp`, `closure_topHodgeOp_eq`,
  `isEssentiallySelfAdjoint_topHodgeOp`, `hasUniqueSelfAdjointExtension_topHodgeOp`:
  line-complex Schrödinger reduction `U Δ_n U⁻¹ = A_η + Q(V_n)`, norm bound
  `‖Δ_n‖ ≤ ‖D‖_∞ + ‖V_n‖_∞`, and essential self-adjointness on `compactSkewCore` without local
  finiteness.
* `topHodgeOp_eq_hodgeBlockOp`, `isEssentiallySelfAdjoint_hodgeBlockOp_top`,
  `hasUniqueSelfAdjointExtension_hodgeBlockOp_top`, `closure_hodgeBlockOp_top_eq`:
  locally finite specialization identifying `topHodgeOp` with `hodgeBlockOp S n`.
* `schurDegree_topWeightedKernel_le_of_line_degree`,
  `schurDegreeSup_topWeightedKernel_le_of_line_degree`, `topDiagPotential_sup_le_of_bounds`,
  `isEssentiallySelfAdjoint_topHodgeOp_of_line_degree`:
  uniform line-degree `L` and weight bounds `(m_-, m^+)` yielding boundedness and essential
  self-adjointness.

## Source correspondence

Corresponds to `0712_v26.tex`:
* `eq:Delta-n-local-sym` — `canonicalHodgeBlock_top_eq`.
* `eq:Delta-n-local-skew` — `hodgeBlockFun_ref_eq`.
* `thm:kn-esa`, `rem:BaKe-thm63` — `topSchrodingerOpOfRef`, `topHodgeOp`, `topHodgeBoundedOp`,
  `opNorm_topHodgeBoundedOp_le`, `lineComplexUnitaryOfRef_intertwines_topHodgeBoundedOp`,
  `isEssentiallySelfAdjoint_topHodgeOp`, `isEssentiallySelfAdjoint_hodgeBlockOp_top`.
* `cor:kn-line-degree` — `schurDegreeSup_topWeightedKernel_le_of_line_degree`,
  `topDiagPotential_sup_le_of_bounds`, `isEssentiallySelfAdjoint_topHodgeOp_of_line_degree`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_15546

open scoped ENNReal InnerProductSpace

/-! ### 3. Local top-degree formulas, Schrödinger reduction, and line-degree bound -/

noncomputable section TopDegreeReduction

variable {V : Type*} {n : ℕ}

private noncomputable def cofaceWitness {G : SimpleGraph V} {m : ℕ} (y : OrderedClique G m)
    (σ' : UnorientedSimplex G (m + 1)) (_h : y.toUnoriented.1 ⊆ σ'.1) : V :=
  (Finset.exists_mem_notMem_of_card_lt_card
    (by rw [y.toUnoriented.2.1, σ'.2.1]; omega : y.toUnoriented.1.card < σ'.1.card)).choose

private lemma cofaceWitness_spec {G : SimpleGraph V} {m : ℕ} (y : OrderedClique G m)
    (σ' : UnorientedSimplex G (m + 1)) (h : y.toUnoriented.1 ⊆ σ'.1) :
    cofaceWitness y σ' h ∈ σ'.1 ∧ cofaceWitness y σ' h ∉ y.toUnoriented.1 :=
  (Finset.exists_mem_notMem_of_card_lt_card
    (by rw [y.toUnoriented.2.1, σ'.2.1]; omega : y.toUnoriented.1.card < σ'.1.card)).choose_spec

/-- Equivalence between common neighbors of an `m`-clique `y` and unoriented `(m + 1)`-simplices
containing `y`. -/
def cofaceEquivOfClique {G : SimpleGraph V} {m : ℕ} (y : OrderedClique G m) :
    { z : V // z ∈ commonNeighbors G y } ≃
      { σ' : UnorientedSimplex G (m + 1) // y.toUnoriented.1 ⊆ σ'.1 } where
  toFun z := ⟨(y.insertAt 0 z.1 z.2).toUnoriented, fun v hv ↦ by
    rcases y.mem_toUnoriented_iff.mp hv with ⟨a, rfl⟩
    exact (y.insertAt 0 z.1 z.2).mem_toUnoriented_iff.mpr
      ⟨a.succ, y.insertAt_apply_succAbove 0 z.1 z.2 a⟩⟩
  invFun σ' :=
    let w := cofaceWitness y σ'.1 σ'.2
    let hw := cofaceWitness_spec y σ'.1 σ'.2
    ⟨w, fun a ↦ σ'.1.2.2 (σ'.2 (y.apply_mem_toUnoriented a)) hw.1
      fun h ↦ hw.2 (by
        have h' : y.1 a = cofaceWitness y σ'.1 σ'.2 := h
        rw [← h']; exact y.apply_mem_toUnoriented a)⟩
  left_inv z := by
    apply Subtype.ext
    let σ' : UnorientedSimplex G (m + 1) := (y.insertAt 0 z.1 z.2).toUnoriented
    have hsub : y.toUnoriented.1 ⊆ σ'.1 := fun v hv ↦ by
      rcases y.mem_toUnoriented_iff.mp hv with ⟨a, rfl⟩
      exact (y.insertAt 0 z.1 z.2).mem_toUnoriented_iff.mpr
        ⟨a.succ, y.insertAt_apply_succAbove 0 z.1 z.2 a⟩
    have hw := cofaceWitness_spec y σ' hsub
    rcases (y.insertAt 0 z.1 z.2).mem_toUnoriented_iff.mp hw.1 with ⟨p, hp⟩
    refine Fin.cases (fun hp₀ ↦ by simpa using hp₀.symm) (fun a hp' ↦ ?_) p hp
    exfalso; apply hw.2
    rw [← hp', ← Fin.succAbove_zero, y.insertAt_apply_succAbove]
    exact y.apply_mem_toUnoriented a
  right_inv σ' := by
    apply Subtype.ext; apply Subtype.ext
    let w := cofaceWitness y σ'.1 σ'.2
    have hw := cofaceWitness_spec y σ'.1 σ'.2
    have hw_cn : w ∈ commonNeighbors G y := fun a ↦
      σ'.1.2.2 (σ'.2 (y.apply_mem_toUnoriented a)) hw.1
        fun h ↦ hw.2 (by
          have h' : y.1 a = cofaceWitness y σ'.1 σ'.2 := h
          rw [← h']; exact y.apply_mem_toUnoriented a)
    refine Finset.eq_of_subset_of_card_le (fun v hv ↦ ?_)
      (by rw [(y.insertAt 0 w hw_cn).toUnoriented.2.1, σ'.1.2.1])
    rcases (y.insertAt 0 w hw_cn).mem_toUnoriented_iff.mp hv with ⟨p, rfl⟩
    exact Fin.cases (by simpa using hw.1) (fun a ↦ by
      rw [← Fin.succAbove_zero, y.insertAt_apply_succAbove]
      exact σ'.2 (y.apply_mem_toUnoriented a)) p

@[simp] theorem cofaceEquivOfClique_apply_coe {G : SimpleGraph V} {m : ℕ} (y : OrderedClique G m)
    (z : { z : V // z ∈ commonNeighbors G y }) :
    (cofaceEquivOfClique y z).1 = (y.insertAt 0 z.1 z.2).toUnoriented := by rfl

private lemma image_face_toUnoriented_eq_codimOneFaces {G : SimpleGraph V} {m : ℕ}
    [DecidableEq (UnorientedSimplex G m)] (x : OrderedClique G (m + 1)) :
    Finset.univ.image (fun i : Fin (m + 2) ↦ (x.face i).toUnoriented) =
      codimOneFaces (Nat.succ_pos m) x.toUnoriented := by
  have hinj : Function.Injective (fun i : Fin (m + 2) ↦ (x.face i).toUnoriented) := by
    intro i j hij
    have hsub : ((x.face j).toUnoriented).1 ⊆ x.toUnoriented.1 := fun v hv ↦ by
      rcases (x.face j).mem_toUnoriented_iff.mp hv with ⟨a, rfl⟩
      exact x.apply_mem_toUnoriented (j.succAbove a)
    have huniq := (existsUnique_face_toUnoriented_eq x (x.face j).toUnoriented hsub).choose_spec.2
    exact (huniq i hij).trans (huniq j rfl).symm
  refine Finset.eq_of_subset_of_card_le (fun τ hτ ↦ ?_) ?_
  · rcases Finset.mem_image.mp hτ with ⟨i, -, rfl⟩
    refine mem_codimOneFaces_iff.mpr fun v hv ↦ ?_
    rcases (x.face i).mem_toUnoriented_iff.mp hv with ⟨a, rfl⟩
    exact x.apply_mem_toUnoriented (i.succAbove a)
  · rw [card_codimOneFaces, Finset.card_image_of_injective _ hinj, Finset.card_fin]

/-- Closed-form local canonical-basis top-degree Hodge Laplacian formula on finitely supported
cochains. -/
theorem canonicalHodgeBlock_top_eq {C : Type*} [LinearOrder C] (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C)
    {u : UnorientedSimplex S.graph.toSimpleGraph n → ℂ} (hsupp : (Function.support u).Finite)
    (σ : UnorientedSimplex S.graph.toSimpleGraph n) :
    canonicalHodgeBlock S c n u σ =
      (topDiagPotential S σ : ℂ) * u σ +
        ∑' σ' : UnorientedSimplex S.graph.toSimpleGraph n, (by
          classical exact
            if hadj : (lineComplex S.graph.toSimpleGraph n).Adj σ σ' then
              ((-1 : ℂ) ^
                ((unsharedColorRank c hadj : ℕ) + (unsharedColorRank c hadj.symm : ℕ))) *
                ((S.weightOnUnoriented σ' /
                  S.weightOnUnoriented (lineComplexCommonFace S.hn hadj) : ℝ) : ℂ) * u σ'
            else 0) := by
  classical
  have hn := S.hn
  rcases n with _ | m
  · cases Nat.not_succ_le_zero 0 hn
  · let G := S.graph.toSimpleGraph
    let F : Finset (UnorientedSimplex G (m + 1)) := insert σ hsupp.toFinset
    have hF : ∀ σ', u σ' ≠ 0 → σ' ∈ F := fun σ' h ↦
      Finset.mem_insert_of_mem (hsupp.mem_toFinset.mpr h)
    have hup : canonicalUpBlock S c (m + 1) u = 0 := by
      have h : canonicalUpBlock S c (m + 1) u =
          if m + 1 < m + 1 then canonicalCodifferential S c (m + 1)
            (canonicalCoboundary G c (m + 1) u) else 0 := rfl
      rw [h, ite_eq_right_iff.mpr fun hlt ↦ (lt_irrefl _ hlt).elim]
    change (canonicalDownBlock S c (m + 1) u + canonicalUpBlock S c (m + 1) u) σ = _
    rw [hup, Pi.add_apply, Pi.zero_apply, add_zero]
    change canonicalCoboundary G c m (canonicalCodifferential S c m u) σ = _
    rw [canonicalCoboundary_def]
    have hcod : ∀ τ : UnorientedSimplex G m,
        canonicalCodifferential S c m u τ =
          ((S.weightOnUnoriented τ)⁻¹ : ℂ) *
            ∑ σ' ∈ F,
              if hτσ : τ.1 ⊆ σ'.1 then
                (S.weightOnUnoriented σ' : ℂ) *
                  ((-1 : ℂ) ^ ((existsUnique_face_toUnoriented_eq (canonRep c σ') τ
                    (by rwa [canonRep_toUnoriented])).choose : ℕ)) * u σ'
              else 0 := fun τ ↦ by
      rw [canonicalCodifferential_def]; congr 1
      let y := canonRep c τ
      let ψ : { σ' : UnorientedSimplex G (m + 1) // y.toUnoriented.1 ⊆ σ'.1 } → ℂ := fun s ↦
        (S.weightOnUnoriented s.1 : ℂ) *
          ((-1 : ℂ) ^ ((existsUnique_face_toUnoriented_eq (canonRep c s.1) τ
            (by rw [canonRep_toUnoriented, ← canonRep_toUnoriented c τ]; exact s.2)).choose : ℕ)) *
          u s.1
      have hterm : ∀ z : { z : V // z ∈ commonNeighbors G y },
          (S.weightOnUnoriented (y.insertAt 0 z.1 z.2).toUnoriented : ℂ) *
            (((colorSign (c ∘ (y.insertAt 0 z.1 z.2).1) : ℤ) : ℂ) *
              u (y.insertAt 0 z.1 z.2).toUnoriented) = ψ (cofaceEquivOfClique y z) := fun z ↦ by
        let x₀ := y.insertAt 0 z.1 z.2; let σ' := x₀.toUnoriented
        have hsub' : τ.1 ⊆ (canonRep c σ').toUnoriented.1 := by
          rw [canonRep_toUnoriented, ← canonRep_toUnoriented c τ]; exact (cofaceEquivOfClique y z).2
        let j := (existsUnique_face_toUnoriented_eq (canonRep c σ') τ hsub').choose
        have hj_face : (canonRep c σ').face j = y := by
          rw [face_canonRep_eq c σ' j,
            (existsUnique_face_toUnoriented_eq (canonRep c σ') τ hsub').choose_spec.1]
        have hz_eq : (canonRep c σ').1 j = z.1 := by
          have hmem : z.1 ∈ (canonRep c σ').toUnoriented.1 := by
            rw [canonRep_toUnoriented]; exact x₀.apply_mem_toUnoriented 0
          rcases (canonRep c σ').mem_toUnoriented_iff.mp hmem with ⟨k, hk⟩
          by_cases hkj : k = j
          · exact hkj ▸ hk
          · obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hkj
            exact (G.loopless.irrefl z.1
              ((by rw [← hk, ← ha, ← OrderedClique.face_apply, hj_face] : z.1 = y.1 a) ▸
                z.2 a)).elim
        have hperm : canonRep c σ' = x₀.permute j.cycleRange := by
          have h1 := y.insertAt_eq_insertAt_zero_permute_cycleRange j z.1 z.2
          have h2 : y.insertAt j z.1 z.2 = canonRep c σ' := by
            ext p; rw [← (canonRep c σ').insertAt_face_self j]
            refine j.succAboveCases (by simp [hz_eq]) (fun a ↦ by
              rw [OrderedClique.insertAt_apply_succAbove, OrderedClique.insertAt_apply_succAbove,
                hj_face]) p
          exact h2.symm.trans h1
        have hcs : colorSign (c ∘ x₀.1) = (-1 : ℤˣ) ^ (j : ℕ) := by
          have h1 : colorSign (c ∘ (canonRep c σ').1) = 1 :=
            colorSign_of_strictMono (strictMono_comp_canonRep c σ')
          rw [hperm, show c ∘ (x₀.permute j.cycleRange).1 = (c ∘ x₀.1) ∘ j.cycleRange from rfl,
            colorSign_comp_perm (coloring_injective_on_clique c x₀.2) j.cycleRange,
            Fin.sign_cycleRange] at h1
          have hsq : (-1 : ℤˣ) ^ (j : ℕ) * (-1 : ℤˣ) ^ (j : ℕ) = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
          calc colorSign (c ∘ x₀.1)
              = (-1 : ℤˣ) ^ (j : ℕ) * ((-1 : ℤˣ) ^ (j : ℕ) * colorSign (c ∘ x₀.1)) := by
                rw [← mul_assoc, hsq, one_mul]
            _ = (-1 : ℤˣ) ^ (j : ℕ) := by rw [h1, mul_one]
        have hcoe : (cofaceEquivOfClique y z).1 = σ' := cofaceEquivOfClique_apply_coe y z
        have hsub_coe : τ.1 ⊆ (canonRep c (cofaceEquivOfClique y z).1).toUnoriented.1 := by
          rw [canonRep_toUnoriented, ← canonRep_toUnoriented c τ]
          exact (cofaceEquivOfClique y z).2
        have hchoose :
            (existsUnique_face_toUnoriented_eq (canonRep c (cofaceEquivOfClique y z).1) τ
              hsub_coe).choose = j :=
          ((existsUnique_face_toUnoriented_eq (canonRep c (cofaceEquivOfClique y z).1) τ
            hsub_coe).choose_spec.2 j (by
              rw [hcoe]
              exact (existsUnique_face_toUnoriented_eq
                (canonRep c σ') τ hsub').choose_spec.1)).symm
        dsimp only [ψ]
        rw [hchoose, hcoe, hcs, Units.val_pow_eq_pow_val]
        change (S.weightOnUnoriented σ' : ℂ) * ((((-1 : ℤ) ^ (j : ℕ) : ℤ) : ℂ) * u σ') =
          (S.weightOnUnoriented σ' : ℂ) * ((-1 : ℂ) ^ (j : ℕ)) * u σ'
        push_cast; ring
      have htsum : (∑' z : { z : V // z ∈ commonNeighbors G y },
          (S.weightOnUnoriented (y.insertAt 0 z.1 z.2).toUnoriented : ℂ) *
            (((colorSign (c ∘ (y.insertAt 0 z.1 z.2).1) : ℤ) : ℂ) *
              u (y.insertAt 0 z.1 z.2).toUnoriented)) =
          ∑' z : { z : V // z ∈ commonNeighbors G y }, ψ (cofaceEquivOfClique y z) :=
        tsum_congr hterm
      rw [htsum, Equiv.tsum_eq (cofaceEquivOfClique y) ψ,
        tsum_eq_sum (s := F.subtype fun σ' ↦ y.toUnoriented.1 ⊆ σ'.1) fun s hs ↦ by
          have hu0 : u s.1 = 0 := by by_contra hne; exact hs (Finset.mem_subtype.mpr (hF s.1 hne))
          simp [ψ, hu0]]
      symm
      refine Finset.sum_bij_ne_zero
        (fun σ' _ hne ↦ ⟨σ', by rw [canonRep_toUnoriented]; by_contra hn; simp [hn] at hne⟩)
        (fun σ' hmem _ ↦ Finset.mem_subtype.mpr hmem)
        (fun _ _ _ _ _ _ h ↦ congr_arg Subtype.val h)
        (fun s hs hne ↦ by
          have hτσ : τ.1 ⊆ s.1.1 := fun v hv ↦ s.2 (by rw [canonRep_toUnoriented]; exact hv)
          exact ⟨s.1, Finset.mem_subtype.mp hs, by simpa [hτσ, ψ] using hne, rfl⟩)
        (fun σ' _ hne ↦ by
          have hτσ : τ.1 ⊆ σ'.1 := by by_contra hn; simp [hn] at hne
          simp [hτσ, ψ])
    have hstep : ∀ i : Fin (m + 2),
        ((-1 : ℂ) ^ (i : ℕ)) *
          canonicalCodifferential S c m u ((canonRep c σ).face i).toUnoriented =
          ∑ σ' ∈ F,
            if hτσ : ((canonRep c σ).face i).toUnoriented.1 ⊆ σ'.1 then
              ((-1 : ℂ) ^ ((i : ℕ) + (existsUnique_face_toUnoriented_eq (canonRep c σ')
                ((canonRep c σ).face i).toUnoriented
                (by rwa [canonRep_toUnoriented])).choose)) *
                ((S.weightOnUnoriented σ' /
                  S.weightOnUnoriented ((canonRep c σ).face i).toUnoriented : ℝ) : ℂ) * u σ'
            else 0 := fun i ↦ by
      rw [hcod, ← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ' _ ↦ ?_
      split_ifs with hτσ
      · rw [pow_add]; push_cast; ring
      · simp
    simp_rw [hstep]; rw [Finset.sum_comm]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_insert_self σ hsupp.toFinset)]
    congr 1
    · have hdiag : ∀ i : Fin (m + 2),
          (if hτσ : ((canonRep c σ).face i).toUnoriented.1 ⊆ σ.1 then
            ((-1 : ℂ) ^ ((i : ℕ) + (existsUnique_face_toUnoriented_eq (canonRep c σ)
              ((canonRep c σ).face i).toUnoriented
              (by rwa [canonRep_toUnoriented])).choose)) *
              ((S.weightOnUnoriented σ /
                S.weightOnUnoriented ((canonRep c σ).face i).toUnoriented : ℝ) : ℂ) * u σ
          else 0) =
            ((S.weightOnUnoriented σ /
              S.weightOnUnoriented
                ((canonRep c σ).face i).toUnoriented : ℝ) : ℂ) * u σ := fun i ↦ by
        have hτσ : ((canonRep c σ).face i).toUnoriented.1 ⊆ σ.1 := by
          have := image_face_toUnoriented_eq_codimOneFaces (canonRep c σ)
          rw [canonRep_toUnoriented] at this
          exact mem_codimOneFaces_iff.mp (this ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
        simp only [hτσ, ↓reduceDIte]
        have hi_eq : ∀ hsub, (existsUnique_face_toUnoriented_eq (canonRep c σ)
            ((canonRep c σ).face i).toUnoriented hsub).choose = i := fun hsub ↦
          ((existsUnique_face_toUnoriented_eq (canonRep c σ)
            ((canonRep c σ).face i).toUnoriented hsub).choose_spec.2 i rfl).symm
        rw [hi_eq (by rw [canonRep_toUnoriented]; exact hτσ), ← two_mul, pow_mul]; simp
      simp_rw [hdiag, ← Finset.sum_mul]; congr 1
      have himg := image_face_toUnoriented_eq_codimOneFaces (canonRep c σ)
      rw [canonRep_toUnoriented] at himg
      have hinj : Function.Injective
          (fun i : Fin (m + 2) ↦ ((canonRep c σ).face i).toUnoriented) := by
        intro i j hij
        have hsub : ((canonRep c σ).face j).toUnoriented.1 ⊆ (canonRep c σ).toUnoriented.1 :=
          fun v hv ↦ by
            rcases ((canonRep c σ).face j).mem_toUnoriented_iff.mp hv with ⟨a, rfl⟩
            exact (canonRep c σ).apply_mem_toUnoriented _
        have huniq := (existsUnique_face_toUnoriented_eq (canonRep c σ)
          ((canonRep c σ).face j).toUnoriented hsub).choose_spec.2
        exact (huniq i hij).trans (huniq j rfl).symm
      rw [topDiagPotential_def, Complex.ofReal_sum]
      symm
      calc ∑ τ ∈ codimOneFaces S.hn σ,
            ((S.weightOnUnoriented σ / S.weightOnUnoriented τ : ℝ) : ℂ)
          = ∑ τ ∈ Finset.univ.image (fun i : Fin (m + 2) ↦ ((canonRep c σ).face i).toUnoriented),
              ((S.weightOnUnoriented σ / S.weightOnUnoriented τ : ℝ) : ℂ) :=
            Finset.sum_congr himg.symm fun _ _ ↦ rfl
        _ = ∑ i : Fin (m + 2),
              ((S.weightOnUnoriented σ /
                S.weightOnUnoriented ((canonRep c σ).face i).toUnoriented : ℝ) : ℂ) :=
            Finset.sum_image fun i _ j _ h ↦ hinj h
    · have hoff : ∀ σ' ∈ F.erase σ,
          (∑ i : Fin (m + 2),
            if hτσ : ((canonRep c σ).face i).toUnoriented.1 ⊆ σ'.1 then
              ((-1 : ℂ) ^ ((i : ℕ) + (existsUnique_face_toUnoriented_eq (canonRep c σ')
                ((canonRep c σ).face i).toUnoriented
                (by rwa [canonRep_toUnoriented])).choose)) *
                ((S.weightOnUnoriented σ' /
                  S.weightOnUnoriented ((canonRep c σ).face i).toUnoriented : ℝ) : ℂ) * u σ'
            else 0) =
          if hadj : (lineComplex S.graph.toSimpleGraph (m + 1)).Adj σ σ' then
            ((-1 : ℂ) ^ ((unsharedColorRank c hadj : ℕ) + (unsharedColorRank c hadj.symm : ℕ))) *
              ((S.weightOnUnoriented σ' /
                S.weightOnUnoriented
                  (lineComplexCommonFace (Nat.succ_pos m) hadj) : ℝ) : ℂ) * u σ'
          else 0 := fun σ' hσ' ↦ by
        have hne : σ ≠ σ' := (Finset.mem_erase.mp hσ').1.symm
        by_cases hadj : (lineComplex S.graph.toSimpleGraph (m + 1)).Adj σ σ'
        · simp only [hadj, ↓reduceDIte]
          let i₀ := unsharedColorRank c hadj
          rw [Finset.sum_eq_single i₀]
          · have hface_i₀ := face_canonRep_unsharedColorRank c hadj
            have hτσ : ((canonRep c σ).face i₀).toUnoriented.1 ⊆ σ'.1 := by
              rw [hface_i₀]; exact lineComplexCommonFace_subset_right (Nat.succ_pos m) hadj
            simp only [hτσ, ↓reduceDIte]
            have hj_eq : ∀ hsub, (existsUnique_face_toUnoriented_eq (canonRep c σ')
                ((canonRep c σ).face i₀).toUnoriented hsub).choose =
                unsharedColorRank c hadj.symm := fun hsub ↦
              ((existsUnique_face_toUnoriented_eq (canonRep c σ')
                ((canonRep c σ).face i₀).toUnoriented hsub).choose_spec.2
                (unsharedColorRank c hadj.symm) (by
                  dsimp only
                  rw [face_canonRep_unsharedColorRank c hadj.symm, hface_i₀,
                    lineComplexCommonFace_symm])).symm
            rw [hj_eq (by rw [canonRep_toUnoriented]; exact hτσ), hface_i₀]
          · intro i _ hi_ne
            refine dite_eq_right_iff.mpr fun hsub₂ ↦ ?_
            have hsub₁ : ((canonRep c σ).face i).toUnoriented.1 ⊆ σ.1 := fun v hv ↦ by
              rcases ((canonRep c σ).face i).mem_toUnoriented_iff.mp hv with ⟨a, rfl⟩
              have hm := (canonRep c σ).apply_mem_toUnoriented (i.succAbove a)
              rwa [canonRep_toUnoriented] at hm
            have heq_cf := (eq_lineComplexCommonFace_iff (Nat.succ_pos m) hadj).mpr ⟨hsub₁, hsub₂⟩
            have huniq := (existsUnique_face_toUnoriented_eq (canonRep c σ)
              (lineComplexCommonFace (Nat.succ_pos m) hadj)
              (by rw [canonRep_toUnoriented]
                  exact lineComplexCommonFace_subset_left (Nat.succ_pos m) hadj)).choose_spec.2
            exact (hi_ne ((huniq i heq_cf).trans
              (huniq i₀ (face_canonRep_unsharedColorRank c hadj)).symm)).elim
          · exact fun h ↦ (h (Finset.mem_univ i₀)).elim
        · simp only [hadj, ↓reduceDIte]
          refine Finset.sum_eq_zero fun i _ ↦ dite_eq_right_iff.mpr fun hsub₂ ↦ ?_
          exfalso; apply hadj
          have hsub₁ : ((canonRep c σ).face i).toUnoriented.1 ⊆ σ.1 := fun v hv ↦ by
            rcases ((canonRep c σ).face i).mem_toUnoriented_iff.mp hv with ⟨a, rfl⟩
            have hm := (canonRep c σ).apply_mem_toUnoriented (i.succAbove a)
            rwa [canonRep_toUnoriented] at hm
          have hle₁ := Finset.card_le_card (Finset.subset_inter hsub₁ hsub₂)
          rw [((canonRep c σ).face i).toUnoriented.2.1] at hle₁
          exact lineComplex_adj_iff.mpr ⟨hne, le_antisymm (card_inter_le_of_ne hne) hle₁⟩
      rw [Finset.sum_congr rfl hoff]; symm
      refine tsum_eq_sum (s := F.erase σ) fun σ' hσ' ↦ ?_
      split_ifs with hadj
      · have hu0 : u σ' = 0 := by
          by_contra hne_u; exact hσ' (Finset.mem_erase.mpr ⟨hadj.ne', hF σ' hne_u⟩)
        simp [hu0]
      · rfl

private lemma hodgeBlockFun_eq_skewHodgeBlock (S : WeightedFlagComplex V n) (k : ℕ)
    (f : OrderedClique S.graph.toSimpleGraph k → ℂ) :
    hodgeBlockFun S k f = skewHodgeBlock S k f := by
  ext x
  have hd : downBlockFun S k f = skewDownBlock S k f := by cases k <;> rfl
  have hu : upBlockFun S k f = skewUpBlock S k f := rfl
  change (downBlockFun S k f + upBlockFun S k f) x = (skewDownBlock S k f + skewUpBlock S k f) x
  rw [hd, hu]

private lemma isSkewCochain_hodgeBlockFun (S : WeightedFlagComplex V n)
    {u : OrderedClique S.graph.toSimpleGraph n → ℂ}
    (hu : IsSkewCochain S.graph.toSimpleGraph n u) :
    IsSkewCochain S.graph.toSimpleGraph n (hodgeBlockFun S n u) := by
  rw [hodgeBlockFun_def, upBlockFun_top, add_zero]
  have hn := S.hn
  rcases n with _ | m
  · cases Nat.not_succ_le_zero 0 hn
  · exact isSkewCochain_coboundary (isSkewCochain_codifferential hu)

/-- Local top-degree skew formula on compactly supported skew cochains, valid without any local
finiteness hypothesis. -/
theorem hodgeBlockFun_ref_eq (S : WeightedFlagComplex V n)
    (refN : UnorientedSimplex S.graph.toSimpleGraph n → OrderedClique S.graph.toSimpleGraph n)
    (hrefN : ∀ σ, (refN σ).toUnoriented = σ)
    {u : OrderedClique S.graph.toSimpleGraph n → ℂ}
    (hu : IsSkewCochain S.graph.toSimpleGraph n u)
    (hsupp : (Function.support u).Finite)
    (σ : UnorientedSimplex S.graph.toSimpleGraph n) :
    hodgeBlockFun S n u (refN σ) =
      (topDiagPotential S σ : ℂ) * u (refN σ) +
        ∑' σ' : UnorientedSimplex S.graph.toSimpleGraph n, (by
          classical exact
            if hadj : (lineComplex S.graph.toSimpleGraph n).Adj σ σ' then
              ((orientationSignOfRef S.hn refN hrefN σ σ' : ℤ) : ℂ) *
                ((S.weightOnUnoriented σ' /
                  S.weightOnUnoriented (lineComplexCommonFace S.hn hadj) : ℝ) : ℂ) *
                (u (refN σ'))
            else 0) := by
  classical
  let G := S.graph.toSimpleGraph
  let lo : LinearOrder V := @linearOrderOfSTO V WellOrderingRel inferInstance (Classical.decRel _)
  let c₀ : G.Coloring V := SimpleGraph.Coloring.mk id fun hadj ↦ G.ne_of_adj hadj
  let ref₀ := @canonRep V V G lo c₀ n
  have href₀ : ∀ s, (ref₀ s).toUnoriented = s := @canonRep_toUnoriented V V G lo c₀ n
  let sSign := refSwitchingSign ref₀ href₀ refN hrefN
  have hs_sq : ∀ t, ((sSign t : ℤ) : ℂ) * ((sSign t : ℤ) : ℂ) = 1 := fun t ↦ by
    rcases Int.units_eq_one_or (sSign t) with h | h <;> simp [h]
  have hu_rel : ∀ t, u (ref₀ t) = ((sSign t : ℤ) : ℂ) * u (refN t) := fun t ↦ by
    rw [isSkewCochain_apply_refSwitchingSign ref₀ href₀ refN hrefN hu t,
      ← mul_assoc, hs_sq t, one_mul]
  have hΔ_rel : hodgeBlockFun S n u (refN σ) =
      ((sSign σ : ℤ) : ℂ) * @canonicalHodgeBlock V n S V lo c₀ n (fun t ↦ u (ref₀ t)) σ := by
    rw [isSkewCochain_apply_refSwitchingSign ref₀ href₀ refN hrefN
      (isSkewCochain_hodgeBlockFun S hu) σ, hodgeBlockFun_eq_skewHodgeBlock]
    congr 1; exact @skewHodgeBlock_canonRep V n V lo S c₀ n u hu σ
  have hsupp₀ : (Function.support fun t ↦ u (ref₀ t)).Finite :=
    (hsupp.preimage (refRep_injective ref₀ href₀).injOn).subset fun _ h ↦ h
  rw [hΔ_rel, @canonicalHodgeBlock_top_eq V n V lo S c₀ _ hsupp₀ σ, mul_add, ← tsum_mul_left]
  congr 1
  · rw [hu_rel σ]
    calc ((sSign σ : ℤ) : ℂ) *
          ((topDiagPotential S σ : ℂ) * (((sSign σ : ℤ) : ℂ) * u (refN σ)))
        = (((sSign σ : ℤ) : ℂ) * ((sSign σ : ℤ) : ℂ)) *
            ((topDiagPotential S σ : ℂ) * u (refN σ)) := by ring
      _ = (topDiagPotential S σ : ℂ) * u (refN σ) := by rw [hs_sq σ, one_mul]
  · refine tsum_congr fun σ' ↦ ?_
    by_cases hadj : (lineComplex S.graph.toSimpleGraph n).Adj σ σ'
    · simp only [hadj, ↓reduceDIte]
      rw [hu_rel σ']
      have hsw := orientationSignOfRef_switching S.hn ref₀ href₀ refN hrefN hadj
      rw [@orientationSignOfRef_canonRep V n G V lo S.hn c₀ σ σ' hadj] at hsw
      have hsw_c : ((orientationSignOfRef S.hn refN hrefN σ σ' : ℤ) : ℂ) =
          ((sSign σ : ℤ) : ℂ) *
            ((-1 : ℂ) ^ ((@unsharedColorRank V n G V lo c₀ σ σ' hadj : ℕ) +
              (@unsharedColorRank V n G V lo c₀ σ' σ hadj.symm : ℕ))) *
            ((sSign σ' : ℤ) : ℂ) := by
        rw [hsw, Units.val_mul, Units.val_mul, Int.cast_mul, Int.cast_mul, Units.val_pow_eq_pow_val]
        simp [sSign, ref₀]
      rw [hsw_c]; ring
    · simp only [hadj, ↓reduceDIte, mul_zero]

section SchrodingerReduction

variable (S : WeightedFlagComplex V n)
  (hA1_sum : ∀ σ, Summable fun σ' ↦ |topWeightedKernel S σ σ'|)
  (hA1 : BddAbove (Set.range (schurDegree (topWeightedKernel S))))
  (hA2 : BddAbove (Set.range fun σ ↦ |topDiagPotential S σ|))

/-- Symmetrized line-complex action `A_η + Q(V_n)` on `ℓ²(V̂)` attached to `refN`. -/
def topSchrodingerOpOfRef
    (refN : UnorientedSimplex S.graph.toSimpleGraph n → OrderedClique S.graph.toSimpleGraph n)
    (hrefN : ∀ σ, (refN σ).toUnoriented = σ) :
    lp (fun _ : UnorientedSimplex S.graph.toSimpleGraph n ↦ ℂ) 2 →L[ℂ]
      lp (fun _ : UnorientedSimplex S.graph.toSimpleGraph n ↦ ℂ) 2 :=
  schurOp (topSignedKernelOfRef S refN hrefN) (topSignedKernelOfRef_symm S refN hrefN)
    (fun σ ↦ by simpa only [abs_topSignedKernelOfRef, abs_topWeightedKernel] using hA1_sum σ)
    (by
      have hfun : schurDegree (topSignedKernelOfRef S refN hrefN) =
          schurDegree (topWeightedKernel S) :=
        funext (schurDegree_topSignedKernelOfRef S refN hrefN)
      rwa [hfun]) +
    diagMulOp (topDiagPotential S) hA2

@[simp] theorem topSchrodingerOpOfRef_apply
    (refN : UnorientedSimplex S.graph.toSimpleGraph n → OrderedClique S.graph.toSimpleGraph n)
    (hrefN : ∀ σ, (refN σ).toUnoriented = σ)
    (g : lp (fun _ : UnorientedSimplex S.graph.toSimpleGraph n ↦ ℂ) 2)
    (σ : UnorientedSimplex S.graph.toSimpleGraph n) :
    topSchrodingerOpOfRef S hA1_sum hA1 hA2 refN hrefN g σ =
      (∑' σ', (topSignedKernelOfRef S refN hrefN σ σ' : ℂ) * g σ') +
        (topDiagPotential S σ : ℂ) * g σ := by
  change (schurOp (topSignedKernelOfRef S refN hrefN) _ _ _ g +
    diagMulOp (topDiagPotential S) hA2 g) σ = _
  rw [lp.coeFn_add, Pi.add_apply, schurOp_apply, diagMulOp_apply]

/-- Default symmetrized line-complex operator `A_η + Q(V_n)` attached to `defaultRefRep`. -/
def topSchrodingerOp :
    lp (fun _ : UnorientedSimplex S.graph.toSimpleGraph n ↦ ℂ) 2 →L[ℂ]
      lp (fun _ : UnorientedSimplex S.graph.toSimpleGraph n ↦ ℂ) 2 :=
  topSchrodingerOpOfRef S hA1_sum hA1 hA2 (defaultRefRep S.graph.toSimpleGraph n)
    (defaultRefRep_toUnoriented S.graph.toSimpleGraph n)

theorem topSchrodingerOp_def :
    topSchrodingerOp S hA1_sum hA1 hA2 =
      topSchrodingerOpOfRef S hA1_sum hA1 hA2 (defaultRefRep S.graph.toSimpleGraph n)
        (defaultRefRep_toUnoriented S.graph.toSimpleGraph n) := by rfl

theorem isSelfAdjoint_topSchrodingerOpOfRef
    (refN : UnorientedSimplex S.graph.toSimpleGraph n → OrderedClique S.graph.toSimpleGraph n)
    (hrefN : ∀ σ, (refN σ).toUnoriented = σ) :
    IsSelfAdjoint (topSchrodingerOpOfRef S hA1_sum hA1 hA2 refN hrefN) :=
  (isSelfAdjoint_schurOp _ _ _ _).add (isSelfAdjoint_diagMulOp _ _)

theorem opNorm_topSchrodingerOpOfRef_le
    (refN : UnorientedSimplex S.graph.toSimpleGraph n → OrderedClique S.graph.toSimpleGraph n)
    (hrefN : ∀ σ, (refN σ).toUnoriented = σ) :
    ‖topSchrodingerOpOfRef S hA1_sum hA1 hA2 refN hrefN‖ ≤
      schurDegreeSup (topWeightedKernel S) +
        sSup (Set.range fun σ ↦ |topDiagPotential S σ|) := by
  calc ‖topSchrodingerOpOfRef S hA1_sum hA1 hA2 refN hrefN‖
      ≤ ‖schurOp (topSignedKernelOfRef S refN hrefN) (topSignedKernelOfRef_symm S refN hrefN) _ _‖ +
          ‖diagMulOp (topDiagPotential S) hA2‖ := norm_add_le _ _
    _ ≤ schurDegreeSup (topSignedKernelOfRef S refN hrefN) +
          sSup (Set.range fun σ ↦ |topDiagPotential S σ|) :=
        add_le_add (opNorm_schurOp_le _ _ _ _) (opNorm_diagMulOp_le _ _)
    _ = schurDegreeSup (topWeightedKernel S) +
          sSup (Set.range fun σ ↦ |topDiagPotential S σ|) := by
        rw [schurDegreeSup_topSignedKernelOfRef]

/-- Pointwise symmetrization `√(m_n(σ)) (Δ_n u)(refN σ) = ((A_η + Q(V_n)) (U u)) σ` on the core. -/
theorem lineComplexUnitaryOfRef_hodgeBlockFun_eq
    (refN : UnorientedSimplex S.graph.toSimpleGraph n → OrderedClique S.graph.toSimpleGraph n)
    (hrefN : ∀ σ, (refN σ).toUnoriented = σ)
    {u : WeightedL2Cochain S n le_rfl} (hu : u ∈ compactSkewCore S n le_rfl)
    (σ : UnorientedSimplex S.graph.toSimpleGraph n) :
    (Real.sqrt (S.weightOnUnoriented σ) : ℂ) * hodgeBlockFun S n u.toCochain (refN σ) =
      topSchrodingerOpOfRef S hA1_sum hA1 hA2 refN hrefN
        (lineComplexUnitaryOfRef S refN hrefN u) σ := by
  classical
  rw [hodgeBlockFun_ref_eq S refN hrefN (isSkewCochain_toCochain u)
    (mem_compactSkewCore_iff.mp hu) σ, mul_add, ← tsum_mul_left]
  rw [topSchrodingerOpOfRef_apply, lineComplexUnitaryOfRef_apply]
  conv_rhs => rw [add_comm]
  congr 1
  · exact mul_left_comm _ _ _
  · refine tsum_congr fun σ' ↦ ?_
    by_cases hadj : (lineComplex S.graph.toSimpleGraph n).Adj σ σ'
    · simp only [hadj, ↓reduceDIte]
      rw [topSignedKernelOfRef_def, topWeightedKernel_of_adj S hadj, lineComplexUnitaryOfRef_apply]
      set a : ℝ := Real.sqrt (S.weightOnUnoriented σ)
      set b : ℝ := Real.sqrt (S.weightOnUnoriented σ')
      have hb : S.weightOnUnoriented σ' = b * b :=
        (Real.mul_self_sqrt (S.weightOnUnoriented_pos le_rfl σ').le).symm
      have hab : Real.sqrt (S.weightOnUnoriented σ * S.weightOnUnoriented σ') = a * b :=
        Real.sqrt_mul (S.weightOnUnoriented_pos le_rfl σ).le _
      rw [hab, hb]
      push_cast
      ring
    · simp only [hadj, ↓reduceDIte]
      rw [topSignedKernelOfRef_def, topWeightedKernel_of_not_adj S hadj]; simp

/-- Linear map on `compactSkewCore` representing `Δ_n` under `(A1)`–`(A2)` without local
finiteness. -/
def topHodgeCoreLM : compactSkewCore S n le_rfl →ₗ[ℂ] WeightedL2Cochain S n le_rfl :=
  (lineComplexUnitary S).symm.toLinearMap.comp
    ((topSchrodingerOp S hA1_sum hA1 hA2).toLinearMap.comp
      ((lineComplexUnitary S).toLinearMap.comp (compactSkewCore S n le_rfl).subtype))

/-- Top-degree Hodge Laplacian `Δ_n` on `compactSkewCore` under `(A1)`–`(A2)` alone (no local
finiteness required). -/
@[expose] def topHodgeOp :
    WeightedL2Cochain S n le_rfl →ₗ.[ℂ] WeightedL2Cochain S n le_rfl :=
  ⟨compactSkewCore S n le_rfl, topHodgeCoreLM S hA1_sum hA1 hA2⟩

@[simp] theorem toCochain_topHodgeOp (u : (topHodgeOp S hA1_sum hA1 hA2).domain) :
    (topHodgeOp S hA1_sum hA1 hA2 u).toCochain = hodgeBlockFun S n u.1.toCochain := by
  let ref₀ := defaultRefRep S.graph.toSimpleGraph n
  have href₀ := defaultRefRep_toUnoriented S.graph.toSimpleGraph n
  have href_eq : ∀ σ, (topHodgeOp S hA1_sum hA1 hA2 u).toCochain (ref₀ σ) =
      hodgeBlockFun S n u.1.toCochain (ref₀ σ) := fun σ ↦ by
    change ((lineComplexUnitary S).symm
      (topSchrodingerOp S hA1_sum hA1 hA2
        (lineComplexUnitary S u.1))).toCochain (ref₀ σ) = _
    rw [lineComplexUnitary_def, topSchrodingerOp_def]
    have hpos : (Real.sqrt (S.weightOnUnoriented σ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (S.weightOnUnoriented_pos le_rfl σ)).ne'
    rw [lineComplexUnitaryOfRef_symm_toCochain_ref,
      ← lineComplexUnitaryOfRef_hodgeBlockFun_eq S hA1_sum hA1 hA2 ref₀ href₀ u.2 σ,
      mul_div_cancel_left₀ _ hpos]
  ext x
  obtain ⟨π, hπ⟩ := OrderedClique.toUnoriented_eq_iff_exists_perm.mp (href₀ x.toUnoriented).symm
  conv_lhs => rw [hπ]
  conv_rhs => rw [hπ]
  rw [isSkewCochain_def _ _ _ |>.mp (isSkewCochain_toCochain _) _ π,
    isSkewCochain_def _ _ _ |>.mp (isSkewCochain_hodgeBlockFun S (isSkewCochain_toCochain u.1)) _ π,
    href_eq]

/-- Intertwining `U (Δ_n u) = (A_η + Q(V_n)) (U u)` on `compactSkewCore` for any `refN`. -/
theorem lineComplexUnitaryOfRef_topHodgeOp_eq
    (refN : UnorientedSimplex S.graph.toSimpleGraph n → OrderedClique S.graph.toSimpleGraph n)
    (hrefN : ∀ σ, (refN σ).toUnoriented = σ)
    (u : (topHodgeOp S hA1_sum hA1 hA2).domain) :
    lineComplexUnitaryOfRef S refN hrefN (topHodgeOp S hA1_sum hA1 hA2 u) =
      topSchrodingerOpOfRef S hA1_sum hA1 hA2 refN hrefN
        (lineComplexUnitaryOfRef S refN hrefN u.1) := by
  ext σ
  rw [lineComplexUnitaryOfRef_apply, toCochain_topHodgeOp,
    lineComplexUnitaryOfRef_hodgeBlockFun_eq S hA1_sum hA1 hA2 refN hrefN u.2 σ]

theorem topHodgeOp_isFormalAdjoint :
    (topHodgeOp S hA1_sum hA1 hA2).IsFormalAdjoint (topHodgeOp S hA1_sum hA1 hA2) := by
  intro u v
  let ref₀ := defaultRefRep S.graph.toSimpleGraph n
  have href₀ := defaultRefRep_toUnoriented S.graph.toSimpleGraph n
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (isSelfAdjoint_topSchrodingerOpOfRef S hA1_sum hA1 hA2 ref₀ href₀)
  calc ⟪topHodgeOp S hA1_sum hA1 hA2 u, (v : WeightedL2Cochain S n le_rfl)⟫_ℂ
      = ⟪lineComplexUnitaryOfRef S ref₀ href₀ (topHodgeOp S hA1_sum hA1 hA2 u),
          lineComplexUnitaryOfRef S ref₀ href₀ v.1⟫_ℂ :=
        ((lineComplexUnitaryOfRef S ref₀ href₀).inner_map_map _ _).symm
    _ = ⟪topSchrodingerOpOfRef S hA1_sum hA1 hA2 ref₀ href₀
          (lineComplexUnitaryOfRef S ref₀ href₀ u.1),
          lineComplexUnitaryOfRef S ref₀ href₀ v.1⟫_ℂ := by
        rw [lineComplexUnitaryOfRef_topHodgeOp_eq]
    _ = ⟪lineComplexUnitaryOfRef S ref₀ href₀ u.1,
          topSchrodingerOpOfRef S hA1_sum hA1 hA2 ref₀ href₀
            (lineComplexUnitaryOfRef S ref₀ href₀ v.1)⟫_ℂ := hsym _ _
    _ = ⟪lineComplexUnitaryOfRef S ref₀ href₀ u.1,
          lineComplexUnitaryOfRef S ref₀ href₀ (topHodgeOp S hA1_sum hA1 hA2 v)⟫_ℂ := by
        rw [lineComplexUnitaryOfRef_topHodgeOp_eq]
    _ = ⟪(u : WeightedL2Cochain S n le_rfl), topHodgeOp S hA1_sum hA1 hA2 v⟫_ℂ :=
        (lineComplexUnitaryOfRef S ref₀ href₀).inner_map_map _ _

/-- Core operator norm estimate `‖Δ_n u‖ ≤ (‖D‖_∞ + ‖V_n‖_∞) ‖u‖` on `compactSkewCore`. -/
theorem norm_topHodgeOp_le (u : (topHodgeOp S hA1_sum hA1 hA2).domain) :
    ‖topHodgeOp S hA1_sum hA1 hA2 u‖ ≤
      (schurDegreeSup (topWeightedKernel S) +
        sSup (Set.range fun σ ↦ |topDiagPotential S σ|)) *
        ‖(u : WeightedL2Cochain S n le_rfl)‖ := by
  let ref₀ := defaultRefRep S.graph.toSimpleGraph n
  have href₀ := defaultRefRep_toUnoriented S.graph.toSimpleGraph n
  calc ‖topHodgeOp S hA1_sum hA1 hA2 u‖
      = ‖lineComplexUnitaryOfRef S ref₀ href₀ (topHodgeOp S hA1_sum hA1 hA2 u)‖ :=
        ((lineComplexUnitaryOfRef S ref₀ href₀).norm_map _).symm
    _ = ‖topSchrodingerOpOfRef S hA1_sum hA1 hA2 ref₀ href₀
          (lineComplexUnitaryOfRef S ref₀ href₀ u.1)‖ := by
        rw [lineComplexUnitaryOfRef_topHodgeOp_eq]
    _ ≤ ‖topSchrodingerOpOfRef S hA1_sum hA1 hA2 ref₀ href₀‖ *
          ‖lineComplexUnitaryOfRef S ref₀ href₀ u.1‖ :=
        (topSchrodingerOpOfRef S hA1_sum hA1 hA2 ref₀ href₀).le_opNorm _
    _ ≤ (schurDegreeSup (topWeightedKernel S) +
          sSup (Set.range fun σ ↦ |topDiagPotential S σ|)) *
          ‖(u : WeightedL2Cochain S n le_rfl)‖ := by
        rw [(lineComplexUnitaryOfRef S ref₀ href₀).norm_map]
        exact mul_le_mul_of_nonneg_right
          (opNorm_topSchrodingerOpOfRef_le S hA1_sum hA1 hA2 ref₀ href₀) (norm_nonneg _)

/-- Unique bounded self-adjoint extension of `topHodgeOp` to all of `WeightedL2Cochain`. -/
def topHodgeBoundedOp :
    WeightedL2Cochain S n le_rfl →L[ℂ] WeightedL2Cochain S n le_rfl :=
  extendBoundedSymmetric (topHodgeOp S hA1_sum hA1 hA2)
    ⟨_, norm_topHodgeOp_le S hA1_sum hA1 hA2⟩

@[simp] theorem topHodgeBoundedOp_apply_core (u : compactSkewCore S n le_rfl) :
    topHodgeBoundedOp S hA1_sum hA1 hA2 (u : WeightedL2Cochain S n le_rfl) =
      topHodgeOp S hA1_sum hA1 hA2 u := by
  exact extendBoundedSymmetric_apply (A := topHodgeOp S hA1_sum hA1 hA2)
    (dense_compactSkewCore S n le_rfl) _ u

theorem isSelfAdjoint_topHodgeBoundedOp :
    IsSelfAdjoint (topHodgeBoundedOp S hA1_sum hA1 hA2) :=
  isSelfAdjoint_extendBoundedSymmetric (dense_compactSkewCore S n le_rfl)
    (topHodgeOp_isFormalAdjoint S hA1_sum hA1 hA2) _

/-- Bounded operator norm estimate `‖Δ_n‖ ≤ ‖D‖_∞ + ‖V_n‖_∞`. -/
theorem opNorm_topHodgeBoundedOp_le :
    ‖topHodgeBoundedOp S hA1_sum hA1 hA2‖ ≤
      schurDegreeSup (topWeightedKernel S) +
        sSup (Set.range fun σ ↦ |topDiagPotential S σ|) := by
  have hV_nonneg : 0 ≤ sSup (Set.range fun σ ↦ |topDiagPotential S σ|) := by
    by_cases hne : Nonempty (UnorientedSimplex S.graph.toSimpleGraph n)
    · obtain ⟨σ₀⟩ := hne; exact le_trans (abs_nonneg _) (le_csSup hA2 ⟨σ₀, rfl⟩)
    · rw [not_nonempty_iff] at hne
      rw [Set.range_eq_empty (fun σ : UnorientedSimplex S.graph.toSimpleGraph n ↦
        |topDiagPotential S σ|), Real.sSup_empty]
  exact opNorm_extendBoundedSymmetric_le (dense_compactSkewCore S n le_rfl) _
    (add_nonneg (schurDegreeSup_nonneg hA1) hV_nonneg)
    (norm_topHodgeOp_le S hA1_sum hA1 hA2)

/-- Full Hilbert-space unitary intertwining `U Δ_n U⁻¹ = A_η + Q(V_n)`. -/
theorem lineComplexUnitaryOfRef_intertwines_topHodgeBoundedOp
    (refN : UnorientedSimplex S.graph.toSimpleGraph n → OrderedClique S.graph.toSimpleGraph n)
    (hrefN : ∀ σ, (refN σ).toUnoriented = σ) :
    (lineComplexUnitaryOfRef S refN hrefN).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((topHodgeBoundedOp S hA1_sum hA1 hA2).comp
        (lineComplexUnitaryOfRef S refN hrefN).symm.toContinuousLinearEquiv.toContinuousLinearMap) =
      topSchrodingerOpOfRef S hA1_sum hA1 hA2 refN hrefN := by
  let U := lineComplexUnitaryOfRef S refN hrefN
  let B := topSchrodingerOpOfRef S hA1_sum hA1 hA2 refN hrefN
  have hpull : U.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (B.comp U.toContinuousLinearEquiv.toContinuousLinearMap) =
      topHodgeBoundedOp S hA1_sum hA1 hA2 :=
    extendBoundedSymmetric_unique (dense_compactSkewCore S n le_rfl) _ fun u ↦ by
      change U.symm (B (U u.1)) = topHodgeOp S hA1_sum hA1 hA2 u
      rw [← lineComplexUnitaryOfRef_topHodgeOp_eq S hA1_sum hA1 hA2 refN hrefN u,
        U.symm_apply_apply]
  ext g σ; rw [← hpull]; simp [U, B]

theorem lineComplexUnitary_intertwines_topHodgeBoundedOp :
    (lineComplexUnitary S).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((topHodgeBoundedOp S hA1_sum hA1 hA2).comp
        (lineComplexUnitary S).symm.toContinuousLinearEquiv.toContinuousLinearMap) =
      topSchrodingerOp S hA1_sum hA1 hA2 := by
  rw [lineComplexUnitary_def, topSchrodingerOp_def]
  exact lineComplexUnitaryOfRef_intertwines_topHodgeBoundedOp S hA1_sum hA1 hA2 _ _

/-- Closure of `topHodgeOp` equals `topHodgeBoundedOp` on all of `WeightedL2Cochain`. -/
theorem closure_topHodgeOp_eq :
    (topHodgeOp S hA1_sum hA1 hA2).closure =
      (topHodgeBoundedOp S hA1_sum hA1 hA2 : _ →ₗ[ℂ] _).toPMap ⊤ :=
  closure_eq_extendBoundedSymmetric (dense_compactSkewCore S n le_rfl) _

/-- Essential self-adjointness of `topHodgeOp` on `compactSkewCore` without local finiteness. -/
theorem isEssentiallySelfAdjoint_topHodgeOp :
    (topHodgeOp S hA1_sum hA1 hA2).IsEssentiallySelfAdjoint :=
  isEssentiallySelfAdjoint_of_bounded_on_dense (dense_compactSkewCore S n le_rfl)
    (topHodgeOp_isFormalAdjoint S hA1_sum hA1 hA2) ⟨_, norm_topHodgeOp_le S hA1_sum hA1 hA2⟩

theorem hasUniqueSelfAdjointExtension_topHodgeOp :
    (topHodgeOp S hA1_sum hA1 hA2).HasUniqueSelfAdjointExtension :=
  (isEssentiallySelfAdjoint_topHodgeOp S hA1_sum hA1 hA2).hasUniqueSelfAdjointExtension

end SchrodingerReduction

/-- Under local finiteness, `topHodgeOp` coincides with `hodgeBlockOp S n le_rfl hlf`. -/
theorem topHodgeOp_eq_hodgeBlockOp (S : WeightedFlagComplex V n) (hlf : S.graph.IsLocallyFinite)
    (hA1 : BddAbove (Set.range (schurDegree (topWeightedKernel S))))
    (hA2 : BddAbove (Set.range fun σ ↦ |topDiagPotential S σ|)) :
    topHodgeOp S (summable_topWeightedKernel_of_isLocallyFinite S hlf) hA1 hA2 =
      hodgeBlockOp S n le_rfl hlf :=
  LinearPMap.ext rfl fun u _ _ ↦ WeightedL2Cochain.toCochain_injective <| by
    rw [toCochain_topHodgeOp, toCochain_hodgeBlockOp]

/-- Locally finite specialization: `hodgeBlockOp S n` is essentially self-adjoint on
`compactSkewCore` with bounded closure `topHodgeBoundedOp`. -/
theorem isEssentiallySelfAdjoint_hodgeBlockOp_top (S : WeightedFlagComplex V n)
    (hlf : S.graph.IsLocallyFinite)
    (hA1 : BddAbove (Set.range (schurDegree (topWeightedKernel S))))
    (hA2 : BddAbove (Set.range fun σ ↦ |topDiagPotential S σ|)) :
    (hodgeBlockOp S n le_rfl hlf).IsEssentiallySelfAdjoint := by
  rw [← topHodgeOp_eq_hodgeBlockOp S hlf hA1 hA2]
  exact isEssentiallySelfAdjoint_topHodgeOp S _ hA1 hA2

theorem hasUniqueSelfAdjointExtension_hodgeBlockOp_top (S : WeightedFlagComplex V n)
    (hlf : S.graph.IsLocallyFinite)
    (hA1 : BddAbove (Set.range (schurDegree (topWeightedKernel S))))
    (hA2 : BddAbove (Set.range fun σ ↦ |topDiagPotential S σ|)) :
    (hodgeBlockOp S n le_rfl hlf).HasUniqueSelfAdjointExtension :=
  (isEssentiallySelfAdjoint_hodgeBlockOp_top S hlf hA1 hA2).hasUniqueSelfAdjointExtension

theorem closure_hodgeBlockOp_top_eq (S : WeightedFlagComplex V n)
    (hlf : S.graph.IsLocallyFinite)
    (hA1 : BddAbove (Set.range (schurDegree (topWeightedKernel S))))
    (hA2 : BddAbove (Set.range fun σ ↦ |topDiagPotential S σ|)) :
    (hodgeBlockOp S n le_rfl hlf).closure =
      (topHodgeBoundedOp S (summable_topWeightedKernel_of_isLocallyFinite S hlf) hA1 hA2 :
        _ →ₗ[ℂ] _).toPMap ⊤ := by
  rw [← topHodgeOp_eq_hodgeBlockOp S hlf hA1 hA2]
  exact closure_topHodgeOp_eq S _ hA1 hA2

/-- Line-degree and uniform weight row-sum bound on `topWeightedKernel`. -/
theorem schurDegree_topWeightedKernel_le_of_line_degree (S : WeightedFlagComplex V n)
    {L : ℕ} {m_lo m_hi : ℝ} (hm_lo : 0 < m_lo) (hm_hi : 0 ≤ m_hi)
    (hlo : ∀ τ : UnorientedSimplex S.graph.toSimpleGraph (n - 1), m_lo ≤ S.weightOnUnoriented τ)
    (hhi : ∀ σ : UnorientedSimplex S.graph.toSimpleGraph n, S.weightOnUnoriented σ ≤ m_hi)
    {σ : UnorientedSimplex S.graph.toSimpleGraph n}
    (hfin : ((lineComplex S.graph.toSimpleGraph n).neighborSet σ).Finite)
    (hdeg : ((lineComplex S.graph.toSimpleGraph n).neighborSet σ).ncard ≤ L) :
    schurDegree (topWeightedKernel S) σ ≤ L * (m_hi / m_lo) := by
  classical
  rw [schurDegree_def, tsum_eq_sum (s := hfin.toFinset) fun σ' hσ' ↦ by
    simp [topWeightedKernel_of_not_adj S (fun hadj ↦ hσ' (hfin.mem_toFinset.mpr hadj))]]
  have hterm : ∀ σ' ∈ hfin.toFinset, |topWeightedKernel S σ σ'| ≤ m_hi / m_lo := fun σ' hσ' ↦ by
    have hadj : (lineComplex S.graph.toSimpleGraph n).Adj σ σ' := hfin.mem_toFinset.mp hσ'
    rw [abs_topWeightedKernel, topWeightedKernel_of_adj S hadj]
    have hnum : Real.sqrt (S.weightOnUnoriented σ * S.weightOnUnoriented σ') ≤ m_hi := by
      rw [← Real.sqrt_sq hm_hi, sq]
      exact Real.sqrt_le_sqrt (mul_le_mul (hhi σ) (hhi σ')
        (S.weightOnUnoriented_pos le_rfl σ').le hm_hi)
    exact div_le_div₀ hm_hi hnum hm_lo (hlo _)
  have hcard : (hfin.toFinset.card : ℝ) ≤ L := by
    exact_mod_cast (by rwa [← Set.ncard_eq_toFinset_card _ hfin] : hfin.toFinset.card ≤ L)
  calc ∑ σ' ∈ hfin.toFinset, |topWeightedKernel S σ σ'|
      ≤ ∑ _ ∈ hfin.toFinset, (m_hi / m_lo) := Finset.sum_le_sum hterm
    _ = (hfin.toFinset.card : ℝ) * (m_hi / m_lo) := by simp [nsmul_eq_mul]
    _ ≤ L * (m_hi / m_lo) := mul_le_mul_of_nonneg_right hcard (div_nonneg hm_hi hm_lo.le)

theorem schurDegreeSup_topWeightedKernel_le_of_line_degree (S : WeightedFlagComplex V n)
    {L : ℕ} {m_lo m_hi : ℝ} (hm_lo : 0 < m_lo) (hm_hi : 0 ≤ m_hi)
    (hlo : ∀ τ : UnorientedSimplex S.graph.toSimpleGraph (n - 1), m_lo ≤ S.weightOnUnoriented τ)
    (hhi : ∀ σ : UnorientedSimplex S.graph.toSimpleGraph n, S.weightOnUnoriented σ ≤ m_hi)
    (hfin : ∀ σ, ((lineComplex S.graph.toSimpleGraph n).neighborSet σ).Finite)
    (hdeg : ∀ σ, ((lineComplex S.graph.toSimpleGraph n).neighborSet σ).ncard ≤ L) :
    schurDegreeSup (topWeightedKernel S) ≤ L * (m_hi / m_lo) :=
  schurDegreeSup_le_of_forall (mul_nonneg (Nat.cast_nonneg L) (div_nonneg hm_hi hm_lo.le))
    fun σ ↦ schurDegree_topWeightedKernel_le_of_line_degree S hm_lo hm_hi hlo hhi (hfin σ) (hdeg σ)

/-- Uniform weight bound `‖V_n‖_∞ ≤ (n + 1) (m^+ / m_-)`. -/
theorem topDiagPotential_sup_le_of_bounds (S : WeightedFlagComplex V n)
    {m_lo m_hi : ℝ} (hm_lo : 0 < m_lo) (hm_hi : 0 ≤ m_hi)
    (hlo : ∀ τ : UnorientedSimplex S.graph.toSimpleGraph (n - 1), m_lo ≤ S.weightOnUnoriented τ)
    (hhi : ∀ σ : UnorientedSimplex S.graph.toSimpleGraph n, S.weightOnUnoriented σ ≤ m_hi) :
    BddAbove (Set.range fun σ ↦ |topDiagPotential S σ|) ∧
      sSup (Set.range fun σ ↦ |topDiagPotential S σ|) ≤ (n + 1 : ℝ) * (m_hi / m_lo) := by
  have hpt : ∀ σ, |topDiagPotential S σ| ≤ (n + 1 : ℝ) * (m_hi / m_lo) := fun σ ↦ by
    rw [abs_topDiagPotential, topDiagPotential_def]
    calc ∑ τ ∈ codimOneFaces S.hn σ, S.weightOnUnoriented σ / S.weightOnUnoriented τ
        ≤ ∑ _ ∈ codimOneFaces S.hn σ, (m_hi / m_lo) :=
          Finset.sum_le_sum fun τ _ ↦ div_le_div₀ hm_hi (hhi σ) hm_lo (hlo τ)
      _ = (n + 1 : ℝ) * (m_hi / m_lo) := by
          rw [Finset.sum_const, card_codimOneFaces, nsmul_eq_mul]; push_cast; rfl
  refine ⟨⟨(n + 1 : ℝ) * (m_hi / m_lo), by rintro _ ⟨σ, rfl⟩; exact hpt σ⟩, ?_⟩
  by_cases hne : Nonempty (UnorientedSimplex S.graph.toSimpleGraph n)
  · obtain ⟨σ₀⟩ := hne
    exact csSup_le ⟨|topDiagPotential S σ₀|, ⟨σ₀, rfl⟩⟩ fun _ ⟨σ, hσ⟩ ↦ hσ ▸ hpt σ
  · rw [not_nonempty_iff] at hne
    rw [Set.range_eq_empty (fun σ : UnorientedSimplex S.graph.toSimpleGraph n ↦
      |topDiagPotential S σ|), Real.sSup_empty]
    exact mul_nonneg (by positivity) (div_nonneg hm_hi hm_lo.le)

/-- Boundedness and essential self-adjointness of `Δ_n` under uniform line-degree `L` and weight
bounds `(m_-, m^+)`. -/
theorem isEssentiallySelfAdjoint_topHodgeOp_of_line_degree (S : WeightedFlagComplex V n)
    {L : ℕ} {m_lo m_hi : ℝ} (hm_lo : 0 < m_lo) (hm_hi : 0 ≤ m_hi)
    (hlo : ∀ τ : UnorientedSimplex S.graph.toSimpleGraph (n - 1), m_lo ≤ S.weightOnUnoriented τ)
    (hhi : ∀ σ : UnorientedSimplex S.graph.toSimpleGraph n, S.weightOnUnoriented σ ≤ m_hi)
    (hfin : ∀ σ, ((lineComplex S.graph.toSimpleGraph n).neighborSet σ).Finite)
    (hdeg : ∀ σ, ((lineComplex S.graph.toSimpleGraph n).neighborSet σ).ncard ≤ L) :
    ∃ (hA1_sum : ∀ σ, Summable fun σ' ↦ |topWeightedKernel S σ σ'|)
      (hA1 : BddAbove (Set.range (schurDegree (topWeightedKernel S))))
      (hA2 : BddAbove (Set.range fun σ ↦ |topDiagPotential S σ|)),
      (topHodgeOp S hA1_sum hA1 hA2).IsEssentiallySelfAdjoint ∧
      ‖topHodgeBoundedOp S hA1_sum hA1 hA2‖ ≤ (L + n + 1 : ℝ) * (m_hi / m_lo) := by
  classical
  have hA1_sum : ∀ σ, Summable fun σ' ↦ |topWeightedKernel S σ σ'| := fun σ ↦
    summable_of_ne_finset_zero (s := (hfin σ).toFinset) fun σ' hσ' ↦ by
      simp [topWeightedKernel_of_not_adj S (fun hadj ↦ hσ' ((hfin σ).mem_toFinset.mpr hadj))]
  have hA1 : BddAbove (Set.range (schurDegree (topWeightedKernel S))) :=
    ⟨L * (m_hi / m_lo), by
      rintro _ ⟨σ, rfl⟩
      exact schurDegree_topWeightedKernel_le_of_line_degree S hm_lo hm_hi hlo hhi (hfin σ) (hdeg σ)⟩
  obtain ⟨hA2, hVsup⟩ := topDiagPotential_sup_le_of_bounds S hm_lo hm_hi hlo hhi
  refine ⟨hA1_sum, hA1, hA2, isEssentiallySelfAdjoint_topHodgeOp S hA1_sum hA1 hA2, ?_⟩
  calc ‖topHodgeBoundedOp S hA1_sum hA1 hA2‖
      ≤ schurDegreeSup (topWeightedKernel S) + sSup (Set.range fun σ ↦ |topDiagPotential S σ|) :=
        opNorm_topHodgeBoundedOp_le S hA1_sum hA1 hA2
    _ ≤ L * (m_hi / m_lo) + (n + 1 : ℝ) * (m_hi / m_lo) :=
        add_le_add (schurDegreeSup_topWeightedKernel_le_of_line_degree S hm_lo hm_hi hlo hhi hfin
          hdeg) hVsup
    _ = (L + n + 1 : ℝ) * (m_hi / m_lo) := by ring

end TopDegreeReduction

end Papers.arxiv_2510_15546
