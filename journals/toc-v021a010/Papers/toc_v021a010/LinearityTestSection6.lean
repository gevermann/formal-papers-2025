module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Khot, Dor Minzer, Muli Safra, "On
   Independent Sets, 2-to-2 Games and Grassmann Graphs", toc-v021a010, DOI:
   https://doi.org/10.4086/toc.2025.v021a010. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.toc_v021a010.LinearityTest

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6: `ConnectedComponentConjecture` Implies the `j = 1` Case of `MainHypothesis`

This module formalizes Section 6 of Khot–Minzer–Safra (Theory of Computing 2025, `toc-v021a010`),
deriving the `j = 1` case of Hypothesis 2.5 (`MainHypothesis`) with zoom-in dimension `q = 0`
from Hypothesis 2.7 (`ConnectedComponentConjecture`) and Theorem B.1.

## Main results

* `Papers.«toc-v021a010».connectedComponentHypothesis_implies_mainHypothesis_one` (Section 6).
-/

public section

namespace Papers.toc_v021a010

open Finset
open scoped BigOperators

/-! ### Section 6: `ConnectedComponentConjecture` implies the `j = 1` case of `MainHypothesis` -/

private noncomputable def grassmannGraphMapEquiv {V W : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W]
    (e : V ≃ₗ[ZMod 2] W) (k : ℕ) :
    grassmannGraph (ZMod 2) V k ≃g grassmannGraph (ZMod 2) W k where
  toFun M := ⟨M.1.map e.toLinearMap, by rw [finrank_map_of_injective e.injective, M.2]⟩
  invFun M := ⟨M.1.map e.symm.toLinearMap, by rw [finrank_map_of_injective e.symm.injective, M.2]⟩
  left_inv M := by ext x; simp
  right_inv M := by ext x; simp
  map_rel_iff' {M₁ M₂} := by
    simp only [grassmannGraph_adj, Equiv.coe_fn_mk]
    have hinf : M₁.1.map e.toLinearMap ⊓ M₂.1.map e.toLinearMap =
        (M₁.1 ⊓ M₂.1).map e.toLinearMap := (Submodule.map_inf _ e.injective).symm
    rw [hinf, finrank_map_of_injective e.injective]

/-- **Section 6**: `ConnectedComponentConjecture` (Hypothesis 2.7) implies the `j = 1` case of
`MainHypothesis` (Hypothesis 2.5) without needing any zoom-in (`q = 0`, `α(ℓ) = 1`). -/
theorem connectedComponentHypothesis_implies_mainHypothesis_one
    (hConn : ConnectedComponentConjecture) :
    ∀ δ : ℝ, 0 < δ →
      ∃ C : ℝ, 0 < C ∧ C < 1 ∧
        ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
          ∀ (S : Finset (GrassmannVertex (ZMod 2) (F2Vec n) ℓ))
            (F : ∀ L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ, Finset (L.1 →ₗ[ZMod 2] ZMod 2)),
            IsGrassmannJDAssignment n ℓ 1 δ S F →
            ∃ g : F2Vec n →ₗ[ZMod 2] ZMod 2,
              C ≤ zoomAgreement (⊥ : Submodule (ZMod 2) (F2Vec n)) S F g := by
  classical
  intro δ hδ
  obtain ⟨ε₀, hε₀_pos, ℓ_c, hConn_spec⟩ := hConn (δ / 2) (by linarith)
  set η : ℝ := min (δ * ε₀ / 4) (1 / 2)
  have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
  have hη_le_half : η ≤ 1 / 2 := min_le_right _ _
  have hη_le_prod : η ≤ δ * ε₀ / 4 := min_le_left _ _
  -- Choose `b₀` large enough that `2^(-b₀) ≤ η` AND `2^(2 - b₀/4) ≤ η` (i.e. `2^(b₀/4) ≥ 4/η`).
  obtain ⟨m₀, hm₀⟩ :=
    exists_pow_lt_of_lt_one (show 0 < η / 4 by positivity) (by norm_num : (1 / 2 : ℝ) < 1)
  let b₀ : ℕ := max 1 (4 * m₀)
  let ℓ₀ : ℕ := max (10 * b₀) (2 * ℓ_c + 10)
  refine ⟨η ^ 3 / 300, by positivity, ?_, ℓ₀, fun ℓ hℓ => ?_⟩
  · have : η ^ 3 ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ hη_pos.le hη_le_half 3
    linarith
  let b : ℕ := ℓ / 10
  have hb_ge : b₀ ≤ b := by
    have : 10 * b₀ ≤ ℓ := le_trans (le_max_left _ _) hℓ
    omega
  have hb1 : 1 ≤ b := le_trans (le_max_left _ _) hb_ge
  have h4b : 4 * b ≤ ℓ := by omega
  have hℓsub_ge : ℓ_c ≤ ℓ - b := by
    have : 2 * ℓ_c + 10 ≤ ℓ := le_trans (le_max_right _ _) hℓ
    omega
  obtain ⟨n_c, hnc_spec⟩ := hConn_spec (ℓ - b) hℓsub_ge
  refine ⟨max (n_c + b) ℓ, fun n hn S F hSF => ?_⟩
  have hℓn : ℓ ≤ n := le_trans (le_max_right _ _) hn
  have hnb_ge : n_c ≤ n - b := by
    have : n_c + b ≤ n := le_trans (le_max_left _ _) hn
    omega
  -- Since `|F L| = 1` for every `L ∈ S`, pick the unique functional `f L : L.1 →ₗ ZMod 2` for `L ∈
  -- S`
  -- (and `0` outside `S`).
  let f (L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ) : L.1 →ₗ[ZMod 2] ZMod 2 :=
    if h : (F L).Nonempty then h.choose else 0
  have hf_mem {L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ} (hL : L ∈ S) : f L ∈ F L := by
    have hne : (F L).Nonempty := Finset.card_pos.1 (by rw [hSF.2.1 L hL]; norm_num)
    simp only [f, dite_eq_left hne]
    exact hne.choose_spec
  have hf_eq_of_mem {L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ} (hL : L ∈ S)
      {a : L.1 →ₗ[ZMod 2] ZMod 2} (ha : a ∈ F L) : a = f L := by
    have hcard : (F L).card = 1 := hSF.2.1 L hL
    obtain ⟨u, hu⟩ := Finset.card_eq_one.1 hcard
    have ha' : a = u := Finset.mem_singleton.1 (hu ▸ ha)
    have hf' : f L = u := Finset.mem_singleton.1 (hu ▸ hf_mem hL)
    exact ha'.trans hf'.symm
  -- Step 1: Average density of `Zoom_B[S]` over `B ∈ G(𝔽₂ⁿ, b)` equals `density S ≥ δ`.
  set NLinB : ℝ := (Fintype.card (GrassmannVertex (ZMod 2) (F2Vec (n - b)) (ℓ - b)) : ℝ)
  set NBinL : ℝ := (Fintype.card (GrassmannVertex (ZMod 2) (F2Vec ℓ) b) : ℝ)
  set NB : ℝ := (Fintype.card (GrassmannVertex (ZMod 2) (F2Vec n) b) : ℝ)
  set NL : ℝ := (Fintype.card (GrassmannVertex (ZMod 2) (F2Vec n) ℓ) : ℝ)
  have hNLinB_pos : 0 < NLinB := by
    dsimp only [NLinB]
    exact_mod_cast card_grassmannVertex_pos (F := ZMod 2) (V := F2Vec (n - b)) (ℓ := ℓ - b)
      (by rw [Module.finrank_fin_fun]; omega)
  have hNBinL_pos : 0 < NBinL := by
    dsimp only [NBinL]
    exact_mod_cast card_grassmannVertex_pos (F := ZMod 2) (V := F2Vec ℓ) (ℓ := b)
      (by rw [Module.finrank_fin_fun]; omega)
  have hNB_pos : 0 < NB := by
    dsimp only [NB]
    exact_mod_cast card_grassmannVertex_pos (F := ZMod 2) (V := F2Vec n) (ℓ := b)
      (by rw [Module.finrank_fin_fun]; omega)
  have hNL_pos : 0 < NL := by
    dsimp only [NL]
    exact_mod_cast card_grassmannVertex_pos (F := ZMod 2) (V := F2Vec n) (ℓ := ℓ)
      (by rw [Module.finrank_fin_fun]; exact hℓn)
  have hInc_eq : NL * NBinL = NB * NLinB := by
    have h1 := card_subspaceIncidencePairs_eq_L (n := n) (b := b) (ℓ := ℓ) (by omega)
    have h2 := card_subspaceIncidencePairs_eq_B (n := n) (b := b) (ℓ := ℓ) (by omega) hℓn
    dsimp only [NL, NBinL, NB, NLinB]
    exact_mod_cast h1.symm.trans h2
  -- Define `ℬgood = {B | |Zoom_B[S]| / NLinB ≥ δ / 2}`.
  let zoomS (B : GrassmannVertex (ZMod 2) (F2Vec n) b) :
      Finset (GrassmannVertex (ZMod 2) (F2Vec n) ℓ) :=
    S.filter fun L => B.1 ≤ L.1
  let ℬgood := Finset.univ.filter fun B : GrassmannVertex (ZMod 2) (F2Vec n) b =>
    δ / 2 ≤ ((zoomS B).card : ℝ) / NLinB
  have hℬgood_dens : δ / 2 ≤ (ℬgood.card : ℝ) / NB := by
    have hsum_zoom :
        ∑ B : GrassmannVertex (ZMod 2) (F2Vec n) b, ((zoomS B).card : ℝ) =
          (S.card : ℝ) * NBinL := by
      have hpt1 (B : GrassmannVertex (ZMod 2) (F2Vec n) b) :
          ((zoomS B).card : ℝ) = ∑ L ∈ S, if B.1 ≤ L.1 then (1 : ℝ) else 0 := by
        rw [Finset.sum_boole]
      simp_rw [hpt1]
      rw [Finset.sum_comm]
      have hpt2 (L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ) :
          ∑ B : GrassmannVertex (ZMod 2) (F2Vec n) b, (if B.1 ≤ L.1 then (1 : ℝ) else 0) =
            NBinL := by
        rw [Finset.sum_boole]
        dsimp only [NBinL]
        exact_mod_cast card_subspaces_in_L_const (by omega) L
      simp_rw [hpt2, Finset.sum_const, nsmul_eq_mul]
    have hS_ge : δ * (NB * NLinB) ≤ (S.card : ℝ) * NBinL := by
      have h1 := hSF.1
      rw [density_eq_card_div] at h1
      rw [le_div_iff₀ hNL_pos] at h1
      rw [← hInc_eq]
      exact (mul_assoc δ NL NBinL ▸ mul_le_mul_of_nonneg_right h1 hNBinL_pos.le)
    have hupper :
        ∑ B : GrassmannVertex (ZMod 2) (F2Vec n) b, ((zoomS B).card : ℝ) ≤
          (ℬgood.card : ℝ) * NLinB + NB * ((δ / 2) * NLinB) := by
      rw [← Finset.union_compl ℬgood, Finset.sum_union disjoint_compl_right]
      refine add_le_add ?_ ?_
      · calc ∑ B ∈ ℬgood, ((zoomS B).card : ℝ)
            ≤ ∑ _B ∈ ℬgood, NLinB := Finset.sum_le_sum fun B _ => by
                dsimp only [NLinB]
                rw [← card_superspaces_of_B_const (by omega) hℓn B]
                exact_mod_cast Finset.card_le_card fun L hL =>
                  Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hL).2⟩
          _ = (ℬgood.card : ℝ) * NLinB := by rw [Finset.sum_const, nsmul_eq_mul]
      · calc ∑ B ∈ ℬgoodᶜ, ((zoomS B).card : ℝ)
            ≤ ∑ _B ∈ ℬgoodᶜ, (δ / 2) * NLinB := Finset.sum_le_sum fun B hB => by
                have hlt : ¬(δ / 2 ≤ ((zoomS B).card : ℝ) / NLinB) := fun hge =>
                  (Finset.mem_compl.1 hB) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hge⟩)
                push Not at hlt
                exact (div_lt_iff₀ hNLinB_pos).1 hlt |>.le
          _ = (ℬgoodᶜ.card : ℝ) * ((δ / 2) * NLinB) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ NB * ((δ / 2) * NLinB) :=
                mul_le_mul_of_nonneg_right
                  (by dsimp only [NB]; exact_mod_cast Finset.card_le_univ _) (by positivity)
    rw [le_div_iff₀ hNB_pos]
    nlinarith [hsum_zoom, hS_ge, hupper]
  -- Step 2: For every `B ∈ ℬgood`, apply `hConn` inside `Zoom_B ≃g G(F2Vec (n - b), ℓ - b)` to get
  -- a
  -- connected subset `C_B ⊆ Zoom_B[S]` of size `≥ ε₀ * NLinB` where all `f L|_B` agree with one `A
  -- B`!
  have hgood_B (B : GrassmannVertex (ZMod 2) (F2Vec n) b) (hB : B ∈ ℬgood) :
      ∃ a : B.1 →ₗ[ZMod 2] ZMod 2,
        ε₀ * NLinB ≤
          ((Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
            B.1 ≤ L.1 ∧ L ∈ S ∧ ∀ (x : F2Vec n) (hxB : x ∈ B.1) (hxL : x ∈ L.1),
              f L ⟨x, hxL⟩ = a ⟨x, hxB⟩).card : ℝ) := by
    have hquot_rk : Module.finrank (ZMod 2) (F2Vec n ⧸ B.1) = n - b := by
      have := Submodule.finrank_quotient_add_finrank B.1
      rw [Module.finrank_fin_fun, B.2] at this; omega
    let eQ : (F2Vec n ⧸ B.1) ≃ₗ[ZMod 2] F2Vec (n - b) :=
      LinearEquiv.ofFinrankEq _ _ (by rw [hquot_rk, Module.finrank_fin_fun])
    -- Graph iso `isoB : (grassmannGraph (ZMod 2) (F2Vec n) ℓ).induce (zoomSet B.1) ≃g
    -- grassmannGraph (ZMod 2) (F2Vec (n - b)) (ℓ - b)`.
    let mapQ : grassmannGraph (ZMod 2) (F2Vec n ⧸ B.1) (ℓ - b) ≃g
        grassmannGraph (ZMod 2) (F2Vec (n - b)) (ℓ - b) :=
      grassmannGraphMapEquiv eQ (ℓ - b)
    let isoB := (zoomEquiv B.1 B.2 (by omega : b ≤ ℓ)).trans mapQ
    -- Push `zoomS B` forward into `G(F2Vec (n - b), ℓ - b)`.
    let S_B : Finset (GrassmannVertex (ZMod 2) (F2Vec (n - b)) (ℓ - b)) :=
      (zoomS B).attach.image fun L => isoB ⟨L.1, (Finset.mem_filter.1 L.2).2⟩
    have hSB_card : S_B.card = (zoomS B).card := by
      dsimp only [S_B]
      rw [Finset.card_image_of_injective]
      · exact Finset.card_attach
      · intro a b hab; exact Subtype.ext (congrArg (fun x => x.1) (isoB.injective hab))
    have hSB_dens : δ / 2 ≤ density S_B := by
      rw [density_eq_card_div]
      rw [hSB_card]
      exact (Finset.mem_filter.1 hB).2
    obtain ⟨C, hCS, hCdens, hCreach⟩ := hnc_spec (n - b) hnb_ge S_B hSB_dens
    have hCne : C.Nonempty := by
      refine Finset.card_pos.1 ?_
      rw [density_eq_card_div] at hCdens
      rw [le_div_iff₀ hNLinB_pos] at hCdens
      have : (0 : ℝ) < C.card := lt_of_lt_of_le (mul_pos hε₀_pos hNLinB_pos) hCdens
      exact_mod_cast this
    obtain ⟨u₀, hu₀C⟩ := hCne
    let L₀ := (isoB.symm u₀).1
    have hL₀_zoom : L₀ ∈ zoomS B := by
      have hu₀S : u₀ ∈ S_B := hCS hu₀C
      obtain ⟨⟨L, hL⟩, _, hLu⟩ := Finset.mem_image.1 hu₀S
      have h1 : isoB.symm u₀ = ⟨L, (Finset.mem_filter.1 hL).2⟩ := by
        rw [← hLu]; exact isoB.symm_apply_apply _
      have h2 : L₀ = L := congrArg (fun x => x.1) h1
      exact h2.symm ▸ hL
    have hBL₀ : B.1 ≤ L₀.1 := (Finset.mem_filter.1 hL₀_zoom).2
    let a : B.1 →ₗ[ZMod 2] ZMod 2 := (f L₀).comp (Submodule.inclusion hBL₀)
    -- Any two adjacent vertices in `S_B` have preimages in `zoomS B` adjacent in `G(F2Vec n, ℓ)`,
    -- so their `f`-restrictions to `B` coincide! Induct on a walk in `G.induce S_B`!
    have hwalk_eq : ∀ {u v : {x // x ∈ (S_B : Set _)}},
        ((grassmannGraph (ZMod 2) (F2Vec (n - b)) (ℓ - b)).induce (S_B : Set _)).Walk u v →
        ∀ (x : F2Vec n) (hxB : x ∈ B.1),
          f (isoB.symm u.1).1 ⟨x, (isoB.symm u.1).2 hxB⟩ =
            f (isoB.symm v.1).1 ⟨x, (isoB.symm v.1).2 hxB⟩ := by
      intro u v p
      induction p with
      | nil => intro x hxB; rfl
      | @cons u₁ u₂ u₃ hadj _ ih =>
        intro x hxB
        -- `u₁, u₂ ∈ S_B` ⇒ `L₁ = (isoB.symm u₁).1`, `L₂ = (isoB.symm u₂).1` are in `zoomS B` and
        -- adjacent!
        have hmem_zoom : ∀ w : {x // x ∈ (S_B : Set _)}, (isoB.symm w.1).1 ∈ zoomS B := fun w => by
          obtain ⟨⟨L, hL⟩, _, hLw⟩ := Finset.mem_image.1 w.2
          have : isoB.symm w.1 = ⟨L, (Finset.mem_filter.1 hL).2⟩ := by
            rw [← hLw]; exact isoB.symm_apply_apply _
          exact (congrArg Subtype.val this) ▸ hL
        have hL₁S : (isoB.symm u₁.1).1 ∈ S := (Finset.mem_filter.1 (hmem_zoom u₁)).1
        have hL₂S : (isoB.symm u₂.1).1 ∈ S := (Finset.mem_filter.1 (hmem_zoom u₂)).1
        have hadjG : (grassmannGraph (ZMod 2) (F2Vec n) ℓ).Adj
            (isoB.symm u₁.1).1 (isoB.symm u₂.1).1 := by
          have := isoB.symm.map_rel_iff.2 hadj
          exact this
        obtain ⟨a₁, ha₁, a₂, ha₂, hagree⟩ := hSF.2.2 _ hL₁S _ hL₂S hadjG
        have hstep : f (isoB.symm u₁.1).1 ⟨x, (isoB.symm u₁.1).2 hxB⟩ =
            f (isoB.symm u₂.1).1 ⟨x, (isoB.symm u₂.1).2 hxB⟩ := by
          rw [← hf_eq_of_mem hL₁S ha₁, ← hf_eq_of_mem hL₂S ha₂]
          exact hagree x ((isoB.symm u₁.1).2 hxB) ((isoB.symm u₂.1).2 hxB)
        exact hstep.trans (ih x hxB)
    refine ⟨a, ?_⟩
    -- Every `u ∈ C` maps injectively via `(isoB.symm u).1` into the agreeing `L`s!
    have hcard_le : C.card ≤
        (Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
          B.1 ≤ L.1 ∧ L ∈ S ∧ ∀ (x : F2Vec n) (hxB : x ∈ B.1) (hxL : x ∈ L.1),
            f L ⟨x, hxL⟩ = a ⟨x, hxB⟩).card := by
      have hsub : C.image (fun u => (isoB.symm u).1) ⊆
          Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
            B.1 ≤ L.1 ∧ L ∈ S ∧ ∀ (x : F2Vec n) (hxB : x ∈ B.1) (hxL : x ∈ L.1),
              f L ⟨x, hxL⟩ = a ⟨x, hxB⟩ := by
        intro L hL
        obtain ⟨u, huC, rfl⟩ := Finset.mem_image.1 hL
        have huS : u ∈ S_B := hCS huC
        have hLu_zoom : (isoB.symm u).1 ∈ zoomS B := by
          obtain ⟨⟨L', hL'⟩, _, hLu'⟩ := Finset.mem_image.1 huS
          have : isoB.symm u = ⟨L', (Finset.mem_filter.1 hL').2⟩ := by
            rw [← hLu']; exact isoB.symm_apply_apply _
          exact (congrArg Subtype.val this) ▸ hL'
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (isoB.symm u).2,
          (Finset.mem_filter.1 hLu_zoom).1,
          fun x hxB _ => ?_⟩
        obtain ⟨p⟩ := hCreach u huC u₀ hu₀C
        exact hwalk_eq p x hxB
      have hinj : Function.Injective (fun u : GrassmannVertex (ZMod 2) (F2Vec (n - b)) (ℓ - b) =>
          (isoB.symm u).1) := fun u₁ u₂ h => isoB.symm.injective (Subtype.ext h)
      rw [← Finset.card_image_of_injective C hinj]
      exact Finset.card_le_card hsub
    rw [density_eq_card_div] at hCdens
    rw [le_div_iff₀ hNLinB_pos] at hCdens
    exact hCdens.trans (by exact_mod_cast hcard_le)
  -- Build the `b`-space table `A` from `hgood_B` and verify the linearity test acceptance `≥ 2^(-b)
  -- + η`!
  let A (B : GrassmannVertex (ZMod 2) (F2Vec n) b) : B.1 →ₗ[ZMod 2] ZMod 2 :=
    if h : B ∈ ℬgood then (hgood_B B h).choose else 0
  have hpass_η : (2 : ℝ) ^ (-(b : ℤ)) + η ≤ subspaceLinearityTestProb S f A := by
    have h2neg_le : (2 : ℝ) ^ (-(b : ℤ)) ≤ η := by
      have hm_le : (1 / 2 : ℝ) ^ m₀ < η / 4 := hm₀
      have hb_ge' : m₀ ≤ b := by
        have : 4 * m₀ ≤ b₀ := le_max_right _ _
        omega
      have hpow : (2 : ℝ) ^ (-(b : ℤ)) ≤ (1 / 2 : ℝ) ^ m₀ := by
        rw [one_div, inv_pow, ← zpow_natCast, ← zpow_neg]
        exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      linarith
    have htest_ge : (δ / 2) * ε₀ ≤ subspaceLinearityTestProb S f A := by
      rw [subspaceLinearityTestProb_eq_card_div]
      rw [show ((subspaceIncidencePairs n b ℓ).card : ℝ) = NB * NLinB from
        by dsimp only [NB, NLinB]; exact_mod_cast card_subspaceIncidencePairs_eq_B (by omega) hℓn,
        le_div_iff₀ (mul_pos hNB_pos hNLinB_pos)]
      have hfib_sum :
          ((subspaceIncidencePairs n b ℓ |>.filter fun p =>
              p.2 ∈ S ∧ ∀ (x : F2Vec n) (hxB : x ∈ p.1.1) (hxL : x ∈ p.2.1),
                f p.2 ⟨x, hxL⟩ = A p.1 ⟨x, hxB⟩).card : ℝ) =
          ∑ B : GrassmannVertex (ZMod 2) (F2Vec n) b,
            ((Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
              B.1 ≤ L.1 ∧ L ∈ S ∧ ∀ (x : F2Vec n) (hxB : x ∈ B.1) (hxL : x ∈ L.1),
                f L ⟨x, hxL⟩ = A B ⟨x, hxB⟩).card : ℝ) := by
        have hnat :
            (subspaceIncidencePairs n b ℓ |>.filter fun p =>
              p.2 ∈ S ∧ ∀ (x : F2Vec n) (hxB : x ∈ p.1.1) (hxL : x ∈ p.2.1),
                f p.2 ⟨x, hxL⟩ = A p.1 ⟨x, hxB⟩).card =
            ∑ B : GrassmannVertex (ZMod 2) (F2Vec n) b,
              (Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
                B.1 ≤ L.1 ∧ L ∈ S ∧ ∀ (x : F2Vec n) (hxB : x ∈ B.1) (hxL : x ∈ L.1),
                  f L ⟨x, hxL⟩ = A B ⟨x, hxB⟩).card := by
          rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun B _ => ?_
          refine Finset.card_bij (fun p _ => p.2)
            (fun p hp => by
              simp only [mem_subspaceIncidencePairs, Finset.mem_filter, Finset.mem_univ,
                true_and] at hp ⊢
              obtain ⟨⟨hBL, hS, hag⟩, rfl⟩ := hp; exact ⟨hBL, hS, hag⟩)
            (fun p₁ hp₁ p₂ hp₂ h =>
              Prod.ext ((Finset.mem_filter.1 hp₁).2.trans (Finset.mem_filter.1 hp₂).2.symm) h)
            (fun L hL => ⟨(B, L), by
              simp only [mem_subspaceIncidencePairs, Finset.mem_filter, Finset.mem_univ,
                true_and] at hL ⊢
              exact ⟨⟨hL.1, hL.2.1, hL.2.2⟩, trivial⟩, rfl⟩)
        exact_mod_cast hnat
      rw [hfib_sum]
      calc (δ / 2) * ε₀ * (NB * NLinB)
          = (δ / 2 * NB) * (ε₀ * NLinB) := by ring
        _ ≤ (ℬgood.card : ℝ) * (ε₀ * NLinB) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              rwa [le_div_iff₀ hNB_pos] at hℬgood_dens
        _ = ∑ _B ∈ ℬgood, (ε₀ * NLinB) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ B ∈ ℬgood,
              ((Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
                B.1 ≤ L.1 ∧ L ∈ S ∧ ∀ (x : F2Vec n) (hxB : x ∈ B.1) (hxL : x ∈ L.1),
                  f L ⟨x, hxL⟩ = A B ⟨x, hxB⟩).card : ℝ) := by
              refine Finset.sum_le_sum fun B hB => ?_
              have hspec := (hgood_B B hB).choose_spec
              simpa only [A, dite_eq_left hB] using hspec
        _ ≤ ∑ B : GrassmannVertex (ZMod 2) (F2Vec n) b, _ :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
    linarith
  have hη_rpow : (2 : ℝ) ^ (2 - (b : ℝ) / 4) ≤ η := by
    have h4m : 4 * m₀ ≤ b := le_trans (le_max_right _ _) hb_ge
    have hexp : 2 - (b : ℝ) / 4 ≤ 2 - (m₀ : ℝ) := by
      have : (4 * m₀ : ℝ) ≤ (b : ℝ) := by exact_mod_cast h4m
      linarith
    calc (2 : ℝ) ^ (2 - (b : ℝ) / 4)
        ≤ (2 : ℝ) ^ (2 - (m₀ : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = 4 * (1 / 2 : ℝ) ^ m₀ := by
            rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              Real.rpow_neg (by norm_num),
              Real.rpow_natCast, one_div, inv_pow]
            norm_num
      _ ≤ η := by linarith
  -- Apply Theorem B.1 (`subspaceLinearityTest_soundness_partial`)!
  obtain ⟨g, hg⟩ := subspaceLinearityTest_soundness_partial hb1 h4b hℓn hη_rpow S f A hpass_η
  rw [setDensity_eq_density_filter, density_eq_card_div] at hg
  refine ⟨g, ?_⟩
  rw [zoomAgreement_eq_card_div]
  have hbot : (Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
      (⊥ : Submodule (ZMod 2) (F2Vec n)) ≤ L.1) = Finset.univ := by ext L; simp
  rw [hbot, Finset.card_univ]
  refine hg.trans (div_le_div_of_nonneg_right ?_ hNL_pos.le)
  exact_mod_cast Finset.card_le_card fun L hL => by
    obtain ⟨hLS, hgf⟩ := (Finset.mem_filter.1 hL).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, bot_le, hLS, hgf ▸ hf_mem hLS⟩


end Papers.toc_v021a010
