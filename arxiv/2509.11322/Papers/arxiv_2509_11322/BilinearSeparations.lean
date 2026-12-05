module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ramya, Pratik Shastri, "Lower bounds for
   planar Arithmetic Circuits", arXiv:2509.11322, https://arxiv.org/abs/2509.11322. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11322.BilinearLowerBounds
public import Papers.arxiv_2509_11322.Planarization
public import Papers.arxiv_2509_11322.SuperconcentratorGraphs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separation Corollaries for Planar Circuits, Read-Once Planar Circuits, and ABPs

Proves the explicit Cauchy corollary, linear-size superconcentrator circuit and ABP upper bounds,
separations against planar circuits, read-once planar circuits, and planar ABPs, and the
planarization observation (`planar-circuit.tex:171-200`, `ro-planar-circuits.tex:44-69`,
`planar-abps.tex:37-51`, `intro.tex:66-85`).

## Main results

* `explicit_cauchy_planar_circuit_lower_bound` (`Corollary`, `planar-circuit.tex:173-175`).
* `exists_linear_abp_totallyRegular` (`Lemma lem:smallabp`, `planar-abps.tex:37-45`).
* `abp_vs_planar_abp_separation` (`Corollary`, `planar-abps.tex:49-51`).
* `circuit_vs_planar_circuit_separation` (`Corollary cor:separation`, `planar-circuit.tex:198-200`).
* `circuit_vs_ro_planar_separation` (`Corollary cor:separation1`, `ro-planar-circuits.tex:67-69`).
* `circuit_to_readOnce` and `ro_planar_superquadratic_implies_circuit_superlinear`
  (`Observation`, `ro-planar-circuits.tex:44-46`).
-/

public section

namespace Papers.arxiv_2509_11322

open MvPolynomial Matrix Finset

/-! ### 2. Explicit Cauchy Corollary (`planar-circuit.tex:173-175`) -/

section CauchyCorollary

/-- **`Corollary` (`planar-circuit.tex:173-175`)**: over any infinite field `F`, the explicit
Cauchy matrices `A_n = infiniteFieldCauchyMatrix F n` satisfy
`L(yᵀ A_n x) ≥ C_p(yᵀ A_n x) = Ω(n log n)`. -/
theorem explicit_cauchy_planar_circuit_lower_bound {F : Type*} [Field F] [Infinite F] :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
      let A := infiniteFieldCauchyMatrix F n
      c * (n : ℝ) * Real.log (n : ℝ) ≤ (planarCircuitSize (bilinearForm A) : ℝ) ∧
      (planarCircuitSize (bilinearForm A) : ℝ) ≤ (formulaSize (bilinearForm A) : ℝ) := by
  obtain ⟨c, hc, hlb⟩ := planar_circuit_lower_bound (F := F)
  exact ⟨c, hc, fun n => hlb n (infiniteFieldCauchyMatrix F n)
    (isTotallyRegular_infiniteFieldCauchyMatrix F n)⟩

end CauchyCorollary

/-! ### 3. Superconcentrator Linear-Size Circuits & ABPs (`cor:separation`, `cor:separation1`,
  `lem:smallabp`) -/

section LinearSuperconcentratorUpperBounds

variable {F : Type*} [Field F]

/-- Active superconcentrator vertices: inputs, outputs, and vertices with positive in-degree. -/
private def scActive {n : ℕ} (G : Superconcentrator n) : Finset (Fin G.numVerts) :=
  Finset.univ.filter fun v =>
    (∃ i : Fin n, G.inputs i = v) ∨ (∃ i : Fin n, G.outputs i = v) ∨ (G.inEdges v).Nonempty

private lemma scActive_card_le {n : ℕ} (G : Superconcentrator n) :
    (scActive G).card ≤ G.edgeCount + 2 * n := by
  classical
  let A1 : Finset (Fin G.numVerts) := Finset.univ.image G.inputs
  let A2 : Finset (Fin G.numVerts) := Finset.univ.image G.outputs
  let A3 : Finset (Fin G.numVerts) := Finset.univ.filter fun v => (G.inEdges v).Nonempty
  have hsub : scActive G ⊆ A1 ∪ A2 ∪ A3 := by
    intro v hv
    rcases (Finset.mem_filter.mp hv).2 with ⟨i, rfl⟩ | ⟨i, rfl⟩ | hne
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
  have h1 : A1.card ≤ n := (Finset.card_image_le).trans (by simp)
  have h2 : A2.card ≤ n := (Finset.card_image_le).trans (by simp)
  have hsum_in : ∑ v : Fin G.numVerts, (G.inEdges v).card = G.edgeCount := by
    rw [G.edgeCount_eq]
    have hcard : ∀ v : Fin G.numVerts, (G.inEdges v).card =
        ∑ u : Fin G.numVerts, if v ∈ G.outEdges u then 1 else 0 := fun v => by
      rw [← Finset.card_filter]
      congr 1; ext u; simp [G.mem_inEdges_iff]
    have hcard2 : ∀ u : Fin G.numVerts, (G.outEdges u).card =
        ∑ v : Fin G.numVerts, if v ∈ G.outEdges u then 1 else 0 := fun u => by
      simp [Finset.sum_ite_mem]
    simp_rw [hcard, hcard2]; exact Finset.sum_comm
  have h3 : A3.card ≤ G.edgeCount := by
    rw [← hsum_in]
    calc A3.card = ∑ _v ∈ A3, 1 := by simp
      _ ≤ ∑ v ∈ A3, (G.inEdges v).card := Finset.sum_le_sum fun v hv =>
          Finset.card_pos.mpr (Finset.mem_filter.mp hv).2
      _ ≤ ∑ v : Fin G.numVerts, (G.inEdges v).card :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hu := (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  omega

private lemma evalLinear_eq_zero_of_not_scActive {n : ℕ} (G : Superconcentrator n)
    (w : Fin G.numVerts → Fin G.numVerts → F) {v : Fin G.numVerts} (hv : v ∉ scActive G)
    (j : Fin n) : G.evalLinear w v j = 0 := by
  have hnot : ¬ ((∃ i, G.inputs i = v) ∨ (∃ i, G.outputs i = v) ∨ (G.inEdges v).Nonempty) := by
    intro h; exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hni : ∀ i, G.inputs i ≠ v := fun i hi => hnot (Or.inl ⟨i, hi⟩)
  have hemp : G.inEdges v = ∅ := Finset.not_nonempty_iff_eq_empty.mp fun hne =>
    hnot (Or.inr (Or.inr hne))
  rw [G.evalLinear_not_input w hni j, hemp, Finset.sum_empty]

/-- From any `n`-superconcentrator `G` and edge weighting `w`, build an ABP of size
`≤ G.edgeCount + 2 * n + 2` computing `bilinearForm (G.transferMatrix w)`. -/
private lemma exists_abp_of_superconcentrator {n : ℕ} (G : Superconcentrator n)
    (w : Fin G.numVerts → Fin G.numVerts → F) :
    ∃ P : ABP F (Fin n ⊕ Fin n),
      P.size ≤ G.edgeCount + 2 * n + 2 ∧ P.evalPoly = bilinearForm (G.transferMatrix w) := by
  classical
  let Act := scActive G
  let m := Act.card
  let e : Fin m ↪o Fin G.numVerts := Act.orderEmbOfFin rfl
  have he_mem : ∀ k : Fin m, e k ∈ Act := fun k => Act.orderEmbOfFin_mem rfl k
  have hmem_e : ∀ v ∈ Act, ∃ k : Fin m, e k = v := fun v hv => by
    have : v ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hv
    exact this
  let idxOf (v : Fin G.numVerts) (hv : v ∈ Act) : Fin m := (hmem_e v hv).choose
  have hidx_spec : ∀ v (hv : v ∈ Act), e (idxOf v hv) = v := fun v hv => (hmem_e v hv).choose_spec
  let sz := m + 2
  let src : Fin sz := ⟨0, by omega⟩
  let snk : Fin sz := ⟨m + 1, by omega⟩
  let mid (k : Fin m) : Fin sz := ⟨k.val + 1, by omega⟩
  let inV (j : Fin n) : Fin m := idxOf (G.inputs j)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨j, rfl⟩⟩)
  let outV (i : Fin n) : Fin m := idxOf (G.outputs i)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inl ⟨i, rfl⟩)⟩)
  have hinV_e : ∀ j, e (inV j) = G.inputs j := fun j =>
    hidx_spec (G.inputs j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨j, rfl⟩⟩)
  have houtV_e : ∀ i, e (outV i) = G.outputs i := fun i =>
    hidx_spec (G.outputs i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inl ⟨i, rfl⟩)⟩)
  let P : ABP F (Fin n ⊕ Fin n) :=
    { size := sz
      source := src
      sink := snk
      outEdges := fun u =>
        if h0 : u.val = 0 then Finset.univ.image fun j : Fin n => mid (inV j)
        else if h : u.val ≤ m then
          let k : Fin m := ⟨u.val - 1, by omega⟩
          let img := (Finset.univ.filter fun k' : Fin m => e k' ∈ G.outEdges (e k)).image mid
          if ∃ i : Fin n, e k = G.outputs i then insert snk img else img
        else ∅
      edgeLabel := fun u v =>
        if h0 : u.val = 0 then
          if h : ∃ j : Fin n, mid (inV j) = v then .inl (.inl h.choose) else .inr 0
        else if hu : u.val ≤ m then
          let k : Fin m := ⟨u.val - 1, by omega⟩
          if v.val = m + 1 then
            if h : ∃ i : Fin n, e k = G.outputs i then .inl (.inr h.choose) else .inr 0
          else if hv : 1 ≤ v.val ∧ v.val ≤ m then
            .inr (w (e k) (e ⟨v.val - 1, by omega⟩))
          else .inr 0
        else .inr 0
      acyclic := fun u v hv => by
        dsimp only at hv
        split_ifs at hv with h0 h1 h2
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
          exact Fin.lt_def.mpr (by dsimp [mid]; omega)
        · rcases Finset.mem_insert.mp hv with rfl | h'
          · exact Fin.lt_def.mpr (by dsimp [snk]; omega)
          · obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp h'
            have hlt := G.acyclic _ _ (Finset.mem_filter.mp hk').2
            have hkl := Fin.lt_def.mp (e.lt_iff_lt.mp hlt); dsimp only at hkl
            exact Fin.lt_def.mpr (by dsimp [mid]; omega)
        · obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hv
          have hlt := G.acyclic _ _ (Finset.mem_filter.mp hk').2
          have hkl := Fin.lt_def.mp (e.lt_iff_lt.mp hlt); dsimp only at hkl
          exact Fin.lt_def.mpr (by dsimp [mid]; omega)
        · exact (Finset.notMem_empty _ hv).elim
      source_indeg_zero := fun u hu => by
        dsimp only at hu
        split_ifs at hu with h0 h1 h2
        · obtain ⟨j, _, h⟩ := Finset.mem_image.mp hu
          have := congrArg Fin.val h; dsimp [src, mid] at this; omega
        · rcases Finset.mem_insert.mp hu with h | h'
          · have := congrArg Fin.val h; dsimp [src, snk] at this; omega
          · obtain ⟨k', _, h⟩ := Finset.mem_image.mp h'
            have := congrArg Fin.val h; dsimp [src, mid] at this; omega
        · obtain ⟨k', _, h⟩ := Finset.mem_image.mp hu
          have := congrArg Fin.val h; dsimp [src, mid] at this; omega
        · exact Finset.notMem_empty _ hu
      sink_outdeg_zero := by
        dsimp only; rw [dite_eq_right (by dsimp [snk]; omega),
          dite_eq_right (by dsimp [snk]; omega)] }
  have hmid : ∀ t (k : Fin m), k.val < t →
      P.pathPoly (mid k) = ∑ j : Fin n, C (G.evalLinear w (e k) j) * X (.inl j) := by
    intro t; induction t with
    | zero => intro k hk; omega
    | succ t ih =>
      intro k hk
      have hne_src : mid k ≠ P.source := fun h => by
        have := congrArg Fin.val h; dsimp [P, src, mid] at this; omega
      by_cases hin : ∃ j₀ : Fin n, G.inputs j₀ = e k
      · obtain ⟨j₀, hj₀⟩ := hin
        have hkeq : k = inV j₀ := e.injective (hj₀.symm.trans (hinV_e j₀).symm)
        have hinE : P.inEdges (mid k) = {src} := by
          ext u; rw [P.mem_inEdges_iff, Finset.mem_singleton]
          dsimp only [P]
          split_ifs with h0 h1 h2
          · constructor
            · intro _; exact Fin.ext h0
            · intro _; exact Finset.mem_image.mpr ⟨j₀, Finset.mem_univ _, by rw [hkeq]⟩
          · constructor
            · intro hm
              rcases Finset.mem_insert.mp hm with h | h'
              · have := congrArg Fin.val h; dsimp [mid, snk] at this; omega
              · obtain ⟨k', hk', heq⟩ := Finset.mem_image.mp h'
                have hk'k : k' = k := Fin.ext (by
                  have := congrArg Fin.val heq; dsimp [mid] at this; omega)
                subst hk'k
                exfalso; exact G.inputs_indeg_zero j₀ _ (hj₀.symm ▸ (Finset.mem_filter.mp hk').2)
            · intro h; rw [h] at h0; exact absurd rfl h0
          · constructor
            · intro hm
              obtain ⟨k', hk', heq⟩ := Finset.mem_image.mp hm
              have hk'k : k' = k := Fin.ext (by
                have := congrArg Fin.val heq; dsimp [mid] at this; omega)
              subst hk'k
              exfalso; exact G.inputs_indeg_zero j₀ _ (hj₀.symm ▸ (Finset.mem_filter.mp hk').2)
            · intro h; rw [h] at h0; exact absurd rfl h0
          · simp only [Finset.notMem_empty, false_iff]
            intro h; rw [h] at h0; exact h0 rfl
        have hlab : P.edgeLabel src (mid k) = .inl (.inl j₀) := by
          dsimp only [P]
          rw [dite_eq_left rfl]
          have hex : ∃ j : Fin n, mid (inV j) = mid k := ⟨j₀, by rw [hkeq]⟩
          rw [dite_eq_left hex]
          have hch : hex.choose = j₀ := by
            have h1 := congrArg Fin.val hex.choose_spec
            dsimp [mid] at h1
            have h2 : inV hex.choose = k := Fin.ext (by omega)
            exact G.inputs.injective ((hinV_e _).symm.trans (by rw [h2, ← hj₀]))
          rw [hch]
        rw [P.pathPoly_eq, ite_eq_right hne_src, zero_add, hinE, Finset.sum_singleton, hlab,
          ABP.labelPoly_inl, show P.pathPoly src = 1 from P.pathPoly_source, one_mul]
        rw [Finset.sum_eq_single j₀]
        · rw [← hj₀, G.evalLinear_input]; simp
        · intro j _ hne; rw [← hj₀, G.evalLinear_input]; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · push Not at hin
        let pre : Finset (Fin m) := Finset.univ.filter fun k' : Fin m => e k ∈ G.outEdges (e k')
        have hinE : P.inEdges (mid k) = pre.image mid := by
          ext u; rw [P.mem_inEdges_iff, Finset.mem_image]
          dsimp only [P]
          split_ifs with h0 h1 h2
          · constructor
            · intro hm
              obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hm
              have hk' : inV j = k := Fin.ext (by
                have := congrArg Fin.val heq; dsimp [mid] at this; omega)
              exact absurd ((hinV_e j).symm.trans (congrArg e hk')) (hin j)
            · rintro ⟨k', _, rfl⟩; dsimp [mid] at h0; omega
          · constructor
            · intro hm
              rcases Finset.mem_insert.mp hm with h | h'
              · have := congrArg Fin.val h; dsimp [mid, snk] at this; omega
              · obtain ⟨k', hk', heq⟩ := Finset.mem_image.mp h'
                have hk'k : k' = k := Fin.ext (by
                  have := congrArg Fin.val heq; dsimp [mid] at this; omega)
                subst hk'k
                refine ⟨⟨u.val - 1, by omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk').2⟩,
                  Fin.ext (by dsimp [mid]; omega)⟩
            · rintro ⟨k', hk', rfl⟩
              apply Finset.mem_insert_of_mem
              refine Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
              have heq : (⟨(mid k').val - 1, by dsimp [mid]; omega⟩ : Fin m) = k' :=
                Fin.ext rfl
              rw [heq]; exact (Finset.mem_filter.mp hk').2
          · constructor
            · intro hm
              obtain ⟨k', hk', heq⟩ := Finset.mem_image.mp hm
              have hk'k : k' = k := Fin.ext (by
                have := congrArg Fin.val heq; dsimp [mid] at this; omega)
              subst hk'k
              refine ⟨⟨u.val - 1, by omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk').2⟩,
                Fin.ext (by dsimp [mid]; omega)⟩
            · rintro ⟨k', hk', rfl⟩
              refine Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
              have heq : (⟨(mid k').val - 1, by dsimp [mid]; omega⟩ : Fin m) = k' :=
                Fin.ext rfl
              rw [heq]; exact (Finset.mem_filter.mp hk').2
          · constructor
            · intro hm; exact (Finset.notMem_empty _ hm).elim
            · rintro ⟨k', _, rfl⟩; dsimp [mid] at h1; omega
        have hmid_inj : Function.Injective mid := fun a b h =>
          Fin.ext (by have := congrArg Fin.val h; dsimp [mid] at this; omega)
        rw [P.pathPoly_eq, ite_eq_right hne_src, zero_add, hinE,
          Finset.sum_image (fun _ _ _ _ h => hmid_inj h)]
        have hterm : ∀ k' ∈ pre,
          P.pathPoly (mid k') * ABP.labelPoly (P.edgeLabel (mid k') (mid k)) =
            ∑ j : Fin n, C (w (e k') (e k) * G.evalLinear w (e k') j) * X (.inl j) := by
          intro k' hk'
          have hlt : k'.val < t := by
            have := e.lt_iff_lt.mp (G.acyclic _ _ (Finset.mem_filter.mp hk').2)
            have := Fin.lt_def.mp this; omega
          have hlab : P.edgeLabel (mid k') (mid k) = .inr (w (e k') (e k)) := by
            dsimp only [P]
            rw [dite_eq_right (by dsimp [mid]; omega), dite_eq_left (by dsimp [mid]; omega),
              ite_eq_right (by dsimp [mid]; omega), dite_eq_left (by dsimp [mid]; omega)]
            have h1 : (⟨(mid k').val - 1, by dsimp [mid]; omega⟩ : Fin m) = k' := Fin.ext rfl
            have h2 : (⟨(mid k).val - 1, by dsimp [mid]; omega⟩ : Fin m) = k := Fin.ext rfl
            rw [h1, h2]
          rw [ih k' hlt, hlab, ABP.labelPoly_inr, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_; rw [map_mul]; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_mul, ← map_sum, G.evalLinear_not_input w hin j]
        congr 2
        have hsub_in : pre.image e ⊆ G.inEdges (e k) := fun u hu => by
          obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hu
          exact G.mem_inEdges_iff.mpr (Finset.mem_filter.mp hk').2
        rw [← Finset.sum_image (f := fun u => w u (e k) * G.evalLinear w u j)
          (fun _ _ _ _ h => e.injective h)]
        refine Finset.sum_subset hsub_in fun u hu hnot => ?_
        by_cases huA : u ∈ Act
        · exfalso
          apply hnot
          refine Finset.mem_image.mpr ⟨idxOf u huA, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by rw [hidx_spec u huA]; exact G.mem_inEdges_iff.mp hu⟩,
            hidx_spec u huA⟩
        · rw [evalLinear_eq_zero_of_not_scActive G w huA j, mul_zero]
  have hsnk : P.evalPoly = bilinearForm (G.transferMatrix w) := by
    rw [P.evalPoly_eq]
    have hne_src : P.sink ≠ P.source := fun h => by
      have := congrArg Fin.val h; dsimp [P, src, snk] at this; omega
    have hinS : P.inEdges snk = Finset.univ.image fun i : Fin n => mid (outV i) := by
      ext u; rw [P.mem_inEdges_iff, Finset.mem_image]
      dsimp only [P]
      split_ifs with h0 h1 h2
      · constructor
        · intro hm; obtain ⟨j, _, h⟩ := Finset.mem_image.mp hm
          have := congrArg Fin.val h; dsimp [snk, mid] at this; omega
        · rintro ⟨i, _, rfl⟩; dsimp [mid] at h0; omega
      · obtain ⟨i, hi⟩ := h2
        constructor
        · intro _
          refine ⟨i, Finset.mem_univ _, Fin.ext ?_⟩
          have heq : outV i = ⟨u.val - 1, by omega⟩ := e.injective ((houtV_e i).trans hi.symm)
          have := congrArg Fin.val heq; dsimp [mid] at this ⊢; omega
        · intro _; exact Finset.mem_insert_self _ _
      · constructor
        · intro hm; obtain ⟨k', _, h⟩ := Finset.mem_image.mp hm
          have := congrArg Fin.val h; dsimp [snk, mid] at this; omega
        · rintro ⟨i, _, rfl⟩
          exfalso; apply h2
          refine ⟨i, ?_⟩
          have heq : (⟨(mid (outV i)).val - 1, by dsimp [mid]; omega⟩ : Fin m) = outV i :=
            Fin.ext rfl
          rw [heq, houtV_e i]
      · constructor
        · intro hm; exact (Finset.notMem_empty _ hm).elim
        · rintro ⟨i, _, rfl⟩; dsimp [mid] at h1; omega
    have hout_inj : Function.Injective fun i : Fin n => mid (outV i) := fun a b h => by
      have h1 := congrArg Fin.val h; dsimp [mid] at h1
      have h2 : outV a = outV b := Fin.ext (by omega)
      exact G.outputs.injective ((houtV_e a).symm.trans (by rw [h2, houtV_e b]))
    change P.pathPoly snk = _
    rw [P.pathPoly_eq, ite_eq_right hne_src, zero_add, hinS,
      Finset.sum_image (fun _ _ _ _ h => hout_inj h), bilinearForm_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hlab : P.edgeLabel (mid (outV i)) snk = .inl (.inr i) := by
      dsimp only [P]
      rw [dite_eq_right (by dsimp [mid]; omega), dite_eq_left (by dsimp [mid]; omega),
        ite_eq_left rfl]
      have heq : (⟨(mid (outV i)).val - 1, by dsimp [mid]; omega⟩ : Fin m) = outV i :=
        Fin.ext rfl
      have hex : ∃ i' : Fin n, e ⟨(mid (outV i)).val - 1, by dsimp [mid]; omega⟩ = G.outputs i' :=
        ⟨i, by rw [heq, houtV_e i]⟩
      rw [dite_eq_left hex]
      have hch : hex.choose = i :=
        G.outputs.injective (hex.choose_spec.symm.trans (by rw [heq, houtV_e i]))
      rw [hch]
    rw [hmid m (outV i) (outV i).isLt, hlab, ABP.labelPoly_inl, Finset.sum_mul, houtV_e i]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [G.transferMatrix_apply]; ring
  exact ⟨P, by dsimp [P, sz, m, Act]; have := scActive_card_le G; omega, hsnk⟩

/-- **`Lemma lem:smallabp`** (`planar-abps.tex:37-45`): over any infinite field `F`, there exists
an infinite family of totally regular matrices `{M_n}` with `A(yᵀ M_n x) = O(n)`. -/
theorem exists_linear_abp_totallyRegular [Infinite F] :
    ∃ C : ℕ, ∀ n : ℕ, ∃ M : Matrix (Fin n) (Fin n) F,
      IsTotallyRegular M ∧ abpSize (bilinearForm M) ≤ C * n + 2 := by
  obtain ⟨C_sc, hsc⟩ := exists_linear_superconcentrator
  refine ⟨C_sc + 2, fun n => ?_⟩
  obtain ⟨G, hE, _⟩ := hsc n
  obtain ⟨w, hTR⟩ := exists_totallyRegular_weight_of_superconcentrator (F := F) G
  obtain ⟨P, hPsz, hPev⟩ := exists_abp_of_superconcentrator G w
  refine ⟨G.transferMatrix w, hTR, ?_⟩
  have hmem : P.size ∈ {s : ℕ | ∃ Q : ABP F (Fin n ⊕ Fin n),
      Q.size = s ∧ Q.evalPoly = bilinearForm (G.transferMatrix w)} := ⟨P, rfl, hPev⟩
  exact (Nat.sInf_le hmem).trans (by nlinarith)

/-- **`Corollary` (`planar-abps.tex:49-51`)**: separation between general ABP size `O(n)` and
planar ABP size `Ω(n log n)` for totally regular bilinear forms over any infinite field. -/
theorem abp_vs_planar_abp_separation [Infinite F] :
    ∃ (C : ℕ) (c : ℝ), 0 < c ∧ ∀ n : ℕ, ∃ M : Matrix (Fin n) (Fin n) F,
      IsTotallyRegular M ∧
      abpSize (bilinearForm M) ≤ C * n + 2 ∧
      c * (n : ℝ) * Real.log (n : ℝ) ≤ (planarAbpSize (bilinearForm M) : ℝ) := by
  obtain ⟨C, hU⟩ := exists_linear_abp_totallyRegular (F := F)
  obtain ⟨c, hc, hL⟩ := planar_abp_lower_bound (F := F)
  refine ⟨C, c, hc, fun n => ?_⟩
  obtain ⟨M, hTR, hAbp⟩ := hU n
  exact ⟨M, hTR, hAbp, hL n M hTR⟩

private lemma list_map_sum_eq_fin_sum {α β : Type*} [AddCommMonoid β] (l : List α)
    (f : α → β) : (l.map f).sum = ∑ i : Fin l.length, f l[i.val] := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih]
    exact (Fin.sum_univ_succ (fun i : Fin (xs.length + 1) => f (x :: xs)[i.val])).symm

/-- Any ABP `P` with `e` edges and `v` vertices can be converted into a fan-in-2 arithmetic circuit
of size `≤ 4 * v + 4 * e + 2` (non-planar version of `Lemma lemma:abptockt`, used to obtain
`C(yᵀ M x) = O(n)` from `exists_linear_abp_totallyRegular`). -/
private lemma exists_circuit_of_superconcentrator {n : ℕ} (G : Superconcentrator n)
    (w : Fin G.numVerts → Fin G.numVerts → F) :
    ∃ Φ : ArithCircuit F (Fin n ⊕ Fin n),
      Φ.size ≤ 2 * G.edgeCount + 5 * n + 2 ∧
      Φ.IsFanInTwo ∧ Φ.Computes (bilinearForm (G.transferMatrix w)) := by
  classical
  -- Order active vertices `Act` by increasing `Fin.val`.
  -- For each `k < m`, let `inL k` be the list of active predecessors `(k', w(e k', e k))` of `e k`.
  -- Assign gate slots:
  -- * `off k`: start of block for `e k`, with block length `max 1 (inL k).length` (or `1` if
  -- input),
  --   computing `∑ j, C (G.evalLinear w (e k) j) * X (.inl j)` at the LAST gate of block `k`!
  -- * Wait: if we prepend `1` zero-constant gate at index `0` (`c0`), then every active non-input
  -- `e k`
  --   with `d` active predecessors needs `d` binary `.add` gates (chained from `c0`), or `1` copy
  --   if `d = 0`! Total gates for all `Act`: `1 + n + G.edgeCount`!
  -- * Then `n` leaves for `y_i`, `n` `.mul` gates for `y_i * out_i`, `n` `.add` gates summing them!
  -- Total size `≤ 1 + n + (G.edgeCount + n) + 3 * n + 1 = G.edgeCount + 5 * n + 2`!
  let Act := scActive G
  let m := Act.card
  let e : Fin m ↪o Fin G.numVerts := Act.orderEmbOfFin rfl
  have hmem_e : ∀ v ∈ Act, ∃ k : Fin m, e k = v := fun v hv => by
    have : v ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hv
    exact this
  let idxOf (v : Fin G.numVerts) (hv : v ∈ Act) : Fin m := (hmem_e v hv).choose
  have hidx_spec : ∀ v (hv : v ∈ Act), e (idxOf v hv) = v := fun v hv => (hmem_e v hv).choose_spec
  -- Build a list of nodes incrementally in topological order!
  -- Node representation: `(GateLabel F (Fin n ⊕ Fin n), Finset ℕ, ℕ → F)` with strict `< idx`.
  let preds (k : Fin m) : List (Fin m) :=
    (Finset.univ.filter fun k' : Fin m => e k ∈ G.outEdges (e k')).toList
  let blockLen (k : Fin m) : ℕ :=
    if ∃ j : Fin n, G.inputs j = e k then 1 else max 1 (preds k).length
  let off (t : ℕ) : ℕ := 1 + ∑ k : Fin m, if k.val < t then blockLen k else 0
  have hoff_succ : ∀ k : Fin m, off (k.val + 1) = off k.val + blockLen k := fun k => by
    dsimp only [off]
    have hsplit : (∑ i : Fin m, if i.val < k.val + 1 then blockLen i else 0) =
        (∑ i : Fin m, if i.val < k.val then blockLen i else 0) + blockLen k := by
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      have hfilt : (Finset.univ.filter fun i : Fin m => i.val < k.val + 1) =
          insert k (Finset.univ.filter fun i : Fin m => i.val < k.val) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hfilt, Finset.sum_insert (by simp), add_comm]
    omega
  have hoff_mono : ∀ {a b}, a ≤ b → off a ≤ off b := fun {a b} hab => by
    dsimp only [off]
    have hle : ∑ i : Fin m, (if i.val < a then blockLen i else 0) ≤
        ∑ i : Fin m, (if i.val < b then blockLen i else 0) :=
      Finset.sum_le_sum fun i _ => by split_ifs <;> omega
    omega
  have hblock_pos : ∀ k : Fin m, 1 ≤ blockLen k := fun k => by
    dsimp only [blockLen]; split_ifs <;> omega
  let outGate (k : Fin m) : ℕ := off (k.val + 1) - 1
  have houtGate_lt : ∀ k : Fin m, outGate k < off m := fun k => by
    have h1 := hoff_succ k; have h2 := hblock_pos k
    have h3 : off (k.val + 1) ≤ off m := hoff_mono (by omega)
    dsimp only [outGate]; omega
  have houtGate_mono : ∀ {k₁ k₂ : Fin m}, k₁ < k₂ → outGate k₁ < off k₂.val := fun {k₁ k₂} hlt => by
    have h1 := hoff_succ k₁; have h2 := hblock_pos k₁
    have h3 : off (k₁.val + 1) ≤ off k₂.val := hoff_mono (by have := Fin.lt_def.mp hlt; omega)
    dsimp only [outGate]; omega
  have hoff_m_le : off m ≤ G.edgeCount + m + 1 := by
    have hsum_bl : ∑ k : Fin m, blockLen k ≤ G.edgeCount + m := by
      have hle : ∑ k : Fin m, blockLen k ≤ ∑ k : Fin m, ((preds k).length + 1) :=
        Finset.sum_le_sum fun k _ => by dsimp [blockLen]; split_ifs <;> omega
      have hpred_sum : ∑ k : Fin m, (preds k).length ≤ G.edgeCount := by
        have hlen : ∀ k : Fin m, (preds k).length ≤ (G.inEdges (e k)).card := fun k => by
          dsimp only [preds]; rw [Finset.length_toList]
          calc (Finset.univ.filter fun k' : Fin m => e k ∈ G.outEdges (e k')).card
              = ((Finset.univ.filter fun k' : Fin m => e k ∈ G.outEdges (e k')).image e).card :=
                (Finset.card_image_of_injective _ e.injective).symm
            _ ≤ (G.inEdges (e k)).card := Finset.card_le_card fun u hu => by
                obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hu
                exact G.mem_inEdges_iff.mpr (Finset.mem_filter.mp hk').2
        have hsum_in : ∑ v : Fin G.numVerts, (G.inEdges v).card = G.edgeCount := by
          rw [G.edgeCount_eq]
          have h1 : ∀ v, (G.inEdges v).card = ∑ u, if v ∈ G.outEdges u then 1 else 0 := fun v => by
            rw [← Finset.card_filter]
            congr 1; ext u; simp [G.mem_inEdges_iff]
          have h2 : ∀ u, (G.outEdges u).card = ∑ v, if v ∈ G.outEdges u then 1 else 0 := fun u => by
            simp [Finset.sum_ite_mem]
          simp_rw [h1, h2]; exact Finset.sum_comm
        calc ∑ k : Fin m, (preds k).length ≤ ∑ k : Fin m, (G.inEdges (e k)).card :=
              Finset.sum_le_sum fun k _ => hlen k
          _ = ∑ v ∈ Finset.univ.image e, (G.inEdges v).card :=
              (Finset.sum_image (f := fun v => (G.inEdges v).card) (s := Finset.univ) (g := e)
                (fun _ _ _ _ h => e.injective h)).symm
          _ ≤ ∑ v : Fin G.numVerts, (G.inEdges v).card :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ = G.edgeCount := hsum_in
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one] at hle
      omega
    have heq : off m = 1 + ∑ k : Fin m, blockLen k := by
      dsimp only [off]; congr 1; refine Finset.sum_congr rfl fun k _ => ite_eq_left k.isLt
    omega
  let base := off m
  let sz := base + 3 * n + 1
  -- Gates:
  -- * `0`: `.const 0`
  -- * `off k .. off (k+1) - 1`: block for `e k`
  -- * `base + i` (`i < n`): `.var (.inr i)` (`y_i`)
  -- * `base + n + i` (`i < n`): `.mul` of `base + i` and `outGate (outV i)`
  -- * `base + 2*n`: `.const 0`
  -- * `base + 2*n + (i + 1)` (`i < n`): `.add` of `base + 2*n + i` and `base + n + i`
  let outV (i : Fin n) : Fin m := idxOf (G.outputs i)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inl ⟨i, rfl⟩)⟩)
  have houtV_e : ∀ i, e (outV i) = G.outputs i := fun i =>
    hidx_spec (G.outputs i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inl ⟨i, rfl⟩)⟩)
  have hfind_block : ∀ x : ℕ, 1 ≤ x → x < base →
      ∃ k : Fin m, off k.val ≤ x ∧ x < off (k.val + 1) := by
    intro x hx1 hxb
    have hex : ∃ t : ℕ, t < m ∧ x < off (t + 1) := by
      have hm0 : 0 < m := by
        by_contra h0; have : m = 0 := by omega
        have : base = 1 := by dsimp [base, off]; simp [this]
        omega
      refine ⟨m - 1, by omega, by rwa [Nat.sub_add_cancel hm0]⟩
    let k0 := Nat.find hex
    have hk0 := Nat.find_spec hex
    refine ⟨⟨k0, hk0.1⟩, ?_, hk0.2⟩
    by_cases h0 : k0 = 0
    · change off k0 ≤ x; rw [h0]; dsimp only [off]; simp; omega
    · have hmin := Nat.find_min hex (m := k0 - 1) (by omega)
      push Not at hmin
      have := hmin (by omega)
      rwa [Nat.sub_add_cancel (by omega)] at this
  have hfind_uniq : ∀ {k₁ k₂ : Fin m} {x : ℕ},
      off k₁.val ≤ x → x < off (k₁.val + 1) →
      off k₂.val ≤ x → x < off (k₂.val + 1) → k₁ = k₂ := by
    intro k₁ k₂ x h1a h1b h2a h2b
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · have := hoff_mono (show k₁.val + 1 ≤ k₂.val by omega); omega
    · have := hoff_mono (show k₂.val + 1 ≤ k₁.val by omega); omega
  let Φ : ArithCircuit F (Fin n ⊕ Fin n) :=
    { size := sz
      gate := fun v =>
        if h0 : v.val = 0 then .const 0
        else if h1 : v.val < base then
          let k := (hfind_block v.val (by omega) h1).choose
          if hi : ∃ j : Fin n, G.inputs j = e k then .var (.inl hi.choose)
          else if (preds k).length = 0 then .const 0
          else .add
        else if h2 : v.val < base + n then .var (.inr ⟨v.val - base, by omega⟩)
        else if v.val < base + 2 * n then .mul
        else if v.val = base + 2 * n then .const 0
        else .add
      inEdges := fun v =>
        if h0 : v.val = 0 then ∅
        else if h1 : v.val < base then
          let k := (hfind_block v.val (by omega) h1).choose
          let hk := (hfind_block v.val (by omega) h1).choose_spec
          if hi : ∃ j : Fin n, G.inputs j = e k then ∅
          else if hp : (preds k).length = 0 then ∅
          else
            let t := v.val - off k.val
            have ht : t < (preds k).length := by
              have hbl := hoff_succ k; dsimp only [blockLen] at hbl
              rw [ite_eq_right hi] at hbl
              have hk1 : off k.val ≤ v.val := hk.1
              have hk2 : v.val < off (k.val + 1) := hk.2
              dsimp only [t]; omega
            let u := outGate ((preds k)[t]'ht)
            have hu_lt : u < sz := (houtGate_lt _).trans (by dsimp [sz, base]; omega)
            if t = 0 then {⟨u, hu_lt⟩}
            else {⟨v.val - 1, by omega⟩, ⟨u, hu_lt⟩}
        else if v.val < base + n then ∅
        else if h2 : v.val < base + 2 * n then
          let i : Fin n := ⟨v.val - (base + n), by omega⟩
          have hu_lt : outGate (outV i) < sz := (houtGate_lt _).trans (by dsimp [sz, base]; omega)
          {⟨base + i.val, by omega⟩, ⟨outGate (outV i), hu_lt⟩}
        else if v.val = base + 2 * n then ∅
        else
          let i := v.val - (base + 2 * n) - 1
          {⟨v.val - 1, by omega⟩, ⟨base + n + i, by have := v.isLt; dsimp [sz] at this; omega⟩}
      wireWeight := fun x v =>
        if h0 : v.val = 0 then 1
        else if h1 : v.val < base then
          let k := (hfind_block v.val (by omega) h1).choose
          let hk := (hfind_block v.val (by omega) h1).choose_spec
          if hi : ∃ j : Fin n, G.inputs j = e k then 1
          else if hp : (preds k).length = 0 then 1
          else
            let t := v.val - off k.val
            have ht : t < (preds k).length := by
              have hbl := hoff_succ k; dsimp only [blockLen] at hbl
              rw [ite_eq_right hi] at hbl
              have hk1 : off k.val ≤ v.val := hk.1
              have hk2 : v.val < off (k.val + 1) := hk.2
              dsimp only [t]; omega
            let k' := (preds k)[t]'ht
            if x.val = outGate k' then w (e k') (e k) else 1
        else 1
      acyclic := fun v x hx => by
        dsimp only at hx
        split_ifs at hx with h0 h1 hi hp ht h2 h3
        · exact (Finset.notMem_empty _ hx).elim
        · exact (Finset.notMem_empty _ hx).elim
        · exact (Finset.notMem_empty _ hx).elim
        · rw [Finset.mem_singleton.mp hx]
          let k := (hfind_block v.val (by omega) h1).choose
          let hk := (hfind_block v.val (by omega) h1).choose_spec
          have ht' : v.val - off k.val < (preds k).length := by
            have hbl := hoff_succ k; dsimp only [blockLen] at hbl
            rw [ite_eq_right hi] at hbl
            have hk1 : off k.val ≤ v.val := hk.1
            have hk2 : v.val < off (k.val + 1) := hk.2
            have hp' : (preds k).length ≠ 0 := hp; omega
          have hmem : (preds k)[v.val - off k.val]'ht' ∈ preds k := List.getElem_mem ht'
          have hlt := e.lt_iff_lt.mp
            (G.acyclic _ _ (Finset.mem_filter.mp (Finset.mem_toList.mp hmem)).2)
          exact Fin.lt_def.mpr (lt_of_lt_of_le (houtGate_mono hlt) hk.1)
        · rcases Finset.mem_insert.mp hx with rfl | h'
          · exact Fin.lt_def.mpr (by dsimp; omega)
          · rw [Finset.mem_singleton.mp h']
            let k := (hfind_block v.val (by omega) h1).choose
            let hk := (hfind_block v.val (by omega) h1).choose_spec
            have ht' : v.val - off k.val < (preds k).length := by
              have hbl := hoff_succ k; dsimp only [blockLen] at hbl
              rw [ite_eq_right hi] at hbl
              have hk1 : off k.val ≤ v.val := hk.1
              have hk2 : v.val < off (k.val + 1) := hk.2
              have hp' : (preds k).length ≠ 0 := hp; omega
            have hmem : (preds k)[v.val - off k.val]'ht' ∈ preds k := List.getElem_mem ht'
            have hlt := e.lt_iff_lt.mp
              (G.acyclic _ _ (Finset.mem_filter.mp (Finset.mem_toList.mp hmem)).2)
            exact Fin.lt_def.mpr (lt_of_lt_of_le (houtGate_mono hlt) hk.1)
        · exact (Finset.notMem_empty _ hx).elim
        · rcases Finset.mem_insert.mp hx with rfl | h'
          · exact Fin.lt_def.mpr (by dsimp; omega)
          · rw [Finset.mem_singleton.mp h']
            have := houtGate_lt (outV ⟨v.val - (base + n), by omega⟩)
            exact Fin.lt_def.mpr (by dsimp [base] at this ⊢; omega)
        · exact (Finset.notMem_empty _ hx).elim
        · rcases Finset.mem_insert.mp hx with rfl | h'
          · exact Fin.lt_def.mpr (by dsimp; omega)
          · rw [Finset.mem_singleton.mp h']; exact Fin.lt_def.mpr (by dsimp; omega)
      input_inEdges_empty := fun v hv => by
        dsimp only at hv ⊢
        by_cases h0 : v.val = 0
        · rw [dite_eq_left h0]
        · rw [dite_eq_right h0] at hv ⊢
          by_cases h1 : v.val < base
          · rw [dite_eq_left h1] at hv ⊢
            by_cases hi : ∃ j : Fin n, G.inputs j = e (hfind_block v.val (by omega) h1).choose
            · rw [dite_eq_left hi]
            · rw [dite_eq_right hi] at hv ⊢
              by_cases hp : (preds (hfind_block v.val (by omega) h1).choose).length = 0
              · rw [dite_eq_left hp]
              · rw [ite_eq_right hp] at hv; rcases hv with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
          · rw [dite_eq_right h1] at hv ⊢
            by_cases h2 : v.val < base + n
            · rw [ite_eq_left h2]
            · rw [dite_eq_right h2] at hv; rw [ite_eq_right h2]
              by_cases h3 : v.val < base + 2 * n
              · rw [ite_eq_left h3] at hv; rcases hv with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
              · rw [dite_eq_right h3]
                rw [ite_eq_right h3] at hv
                by_cases h4 : v.val = base + 2 * n
                · rw [ite_eq_left h4]
                · rw [ite_eq_right h4] at hv; rcases hv with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h }
  have hΦsz : Φ.size = sz := rfl
  have hfi : Φ.IsFanInTwo := (Φ.isFanInTwo_iff).mpr fun v => by
    dsimp only [Φ]
    split_ifs <;> first | simp | exact Finset.card_le_two
  have hsz : Φ.size ≤ 2 * G.edgeCount + 5 * n + 2 := by
    have hm_le := scActive_card_le G
    rw [hΦsz]; dsimp [sz, base, m, Act] at hoff_m_le ⊢; omega
  have hblock_poly : ∀ t (k : Fin m), k.val < t →
      Φ.gatePoly ⟨outGate k, (houtGate_lt k).trans (by rw [hΦsz]; dsimp [sz, base]; omega)⟩ =
        ∑ j : Fin n, C (G.evalLinear w (e k) j) * X (.inl j) := by
    intro t; induction t with
    | zero => intro k hk; omega
    | succ t ih =>
      intro k hk
      have hbl_pos := hblock_pos k
      have hoff_k1 := hoff_succ k
      have hoff_ge1 : 1 ≤ off k.val := by dsimp [off]; omega
      have hfind_eq : ∀ x (hx1 : off k.val ≤ x) (hx2 : x < off (k.val + 1)),
          (hfind_block x (by omega) (lt_of_lt_of_le hx2 (hoff_mono (by omega)))).choose = k :=
        fun x hx1 hx2 =>
          have hspec := (hfind_block x (by omega)
            (lt_of_lt_of_le hx2 (hoff_mono (by omega)))).choose_spec
          hfind_uniq hspec.1 hspec.2 hx1 hx2
      by_cases hi : ∃ j₀ : Fin n, G.inputs j₀ = e k
      · obtain ⟨j₀, hj₀⟩ := hi
        have hbl1 : blockLen k = 1 := by dsimp [blockLen]; rw [ite_eq_left ⟨j₀, hj₀⟩]
        have hout_eq : outGate k = off k.val := by dsimp [outGate]; omega
        have hlt_b : outGate k < base := houtGate_lt k
        have hg : Φ.gate ⟨outGate k, hlt_b.trans (by rw [hΦsz]; dsimp [sz, base]; omega)⟩ =
          .var (.inl j₀) := by
          dsimp only [Φ]
          rw [dite_eq_right (by omega), dite_eq_left hlt_b]
          have hch := hfind_eq (outGate k) (by omega) (by omega)
          simp only [hch]
          have hex : ∃ j : Fin n, G.inputs j = e k := ⟨j₀, hj₀⟩
          rw [dite_eq_left hex]
          have hj : hex.choose = j₀ := G.inputs.injective (hex.choose_spec.trans hj₀.symm)
          rw [hj]
        rw [Φ.gatePoly_var hg, Finset.sum_eq_single j₀]
        · rw [← hj₀, G.evalLinear_input]; simp
        · intro j _ hne; rw [← hj₀, G.evalLinear_input]; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hni : ∀ j, G.inputs j ≠ e k := fun j hj => hi ⟨j, hj⟩
        by_cases hp : (preds k).length = 0
        · have hbl1 : blockLen k = 1 := by dsimp [blockLen]; rw [ite_eq_right hi, hp]; rfl
          have hout_eq : outGate k = off k.val := by dsimp [outGate]; omega
          have hlt_b : outGate k < base := houtGate_lt k
          have hg : Φ.gate ⟨outGate k,
              hlt_b.trans (by rw [hΦsz]; dsimp [sz, base]; omega)⟩ = .const 0 := by
            dsimp only [Φ]
            rw [dite_eq_right (by omega), dite_eq_left hlt_b]
            have hch := hfind_eq (outGate k) (by omega) (by omega)
            simp only [hch, dite_eq_right hi, ite_eq_left hp]
          rw [Φ.gatePoly_const hg, map_zero]
          symm; refine Finset.sum_eq_zero fun j _ => ?_
          rw [G.evalLinear_not_input w hni j]
          have hsum0 : ∑ u ∈ G.inEdges (e k), w u (e k) * G.evalLinear w u j = 0 := by
            refine Finset.sum_eq_zero fun u hu => ?_
            by_cases huA : u ∈ Act
            · exfalso
              have hmem : idxOf u huA ∈ preds k :=
                Finset.mem_toList.mpr (Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, by rw [hidx_spec u huA]; exact G.mem_inEdges_iff.mp hu⟩)
              have := List.length_pos_of_mem hmem; omega
            · rw [evalLinear_eq_zero_of_not_scActive G w huA j, mul_zero]
          rw [hsum0, map_zero, zero_mul]
        · have hbl_eq : blockLen k = (preds k).length := by
            dsimp [blockLen]; rw [ite_eq_right hi]; omega
          have hprefix : ∀ r (hr : r < (preds k).length),
              Φ.gatePoly ⟨off k.val + r, (lt_of_lt_of_le (by omega : off k.val + r < off (k.val +
                1))
                (hoff_mono k.isLt)).trans (by rw [hΦsz]; dsimp [sz, base]; omega)⟩ =
                ∑ i : Fin (r + 1),
                  let k' := (preds k)[i.val]'(by omega)
                  C (w (e k') (e k)) *
                    ∑ j : Fin n, C (G.evalLinear w (e k') j) * X (.inl j) := by
            intro r
            induction r with
            | zero =>
              intro hr
              let v : Fin Φ.size :=
                ⟨off k.val, (lt_of_lt_of_le (by omega : off k.val < off (k.val + 1))
                (hoff_mono k.isLt)).trans (by rw [hΦsz]; dsimp [sz, base]; omega)⟩
              have hv_lt : v.val < base :=
                lt_of_lt_of_le (by dsimp [v]; omega) (hoff_mono k.isLt)
              have hch := hfind_eq v.val (by dsimp [v]; omega) (by dsimp [v]; omega)
              have hg : Φ.gate v = .add := by
                dsimp only [Φ]; rw [dite_eq_right (by dsimp [v]; omega), dite_eq_left hv_lt]
                simp only [hch, dite_eq_right hi, ite_eq_right hp]
              let k0 := (preds k)[0]'hr
              have hk0_lt : k0.val < t := by
                have hmem := List.getElem_mem hr
                have := e.lt_iff_lt.mp
                  (G.acyclic _ _ (Finset.mem_filter.mp (Finset.mem_toList.mp hmem)).2)
                have := Fin.lt_def.mp this; omega
              have hin : Φ.inEdges v =
                  {⟨outGate k0,
                    (houtGate_lt k0).trans (by rw [hΦsz]; dsimp [sz, base]; omega)⟩} := by
                dsimp only [Φ]; rw [dite_eq_right (by dsimp [v]; omega), dite_eq_left hv_lt]
                simp only [hch, dite_eq_right hi, dite_eq_right hp]
                have hsub : v.val - off k.val = 0 := by dsimp [v]; omega
                simp only [hsub, ↓reduceIte]; rfl
              have hw : Φ.wireWeight
                  ⟨outGate k0, (houtGate_lt k0).trans (by rw [hΦsz]; dsimp [sz, base]; omega)⟩ v =
                  w (e k0) (e k) := by
                dsimp only [Φ]; rw [dite_eq_right (by dsimp [v]; omega), dite_eq_left hv_lt]
                simp only [hch, dite_eq_right hi, dite_eq_right hp]
                have hsub : v.val - off k.val = 0 := by dsimp [v]; omega
                simp only [hsub, k0, ↓reduceIte]
              change Φ.gatePoly v = _
              rw [Φ.gatePoly_add hg, hin, Finset.sum_singleton, hw, ih k0 hk0_lt]
              simp [k0]
            | succ r ihr =>
              intro hr
              let v : Fin Φ.size := ⟨off k.val + (r + 1),
                (lt_of_lt_of_le (by omega : off k.val + (r + 1) < off (k.val + 1))
                  (hoff_mono k.isLt)).trans (by rw [hΦsz]; dsimp [sz, base]; omega)⟩
              have hv_lt : v.val < base :=
                lt_of_lt_of_le (by dsimp [v]; omega) (hoff_mono k.isLt)
              have hch := hfind_eq v.val (by dsimp [v]; omega) (by dsimp [v]; omega)
              have hg : Φ.gate v = .add := by
                dsimp only [Φ]; rw [dite_eq_right (by dsimp [v]; omega), dite_eq_left hv_lt]
                simp only [hch, dite_eq_right hi, ite_eq_right hp]
              let kr := (preds k)[r + 1]'hr
              have hkr_lt : kr.val < t := by
                have hmem := List.getElem_mem hr
                have := e.lt_iff_lt.mp
                  (G.acyclic _ _ (Finset.mem_filter.mp (Finset.mem_toList.mp hmem)).2)
                have := Fin.lt_def.mp this; omega
              have hkr_out_lt : outGate kr < off k.val := by
                have hmem := List.getElem_mem hr
                exact houtGate_mono (e.lt_iff_lt.mp
                  (G.acyclic _ _ (Finset.mem_filter.mp (Finset.mem_toList.mp hmem)).2))
              let prev : Fin Φ.size := ⟨off k.val + r,
                (lt_of_lt_of_le (by omega : off k.val + r < off (k.val + 1))
                  (hoff_mono k.isLt)).trans (by rw [hΦsz]; dsimp [sz, base]; omega)⟩
              let cur : Fin Φ.size :=
                ⟨outGate kr, (houtGate_lt kr).trans (by rw [hΦsz]; dsimp [sz, base]; omega)⟩
              have hne : prev ≠ cur := fun h => by
                have := congrArg Fin.val h; dsimp [prev, cur] at this; omega
              have hin : Φ.inEdges v = {prev, cur} := by
                dsimp only [Φ]; rw [dite_eq_right (by dsimp [v]; omega), dite_eq_left hv_lt]
                simp only [hch, dite_eq_right hi, dite_eq_right hp]
                have hsub : v.val - off k.val = r + 1 := by dsimp [v]; omega
                simp only [hsub, ite_eq_right (by omega : r + 1 ≠ 0)]
                ext u; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, prev, cur,
                  v, kr]
                omega
              have hw1 : Φ.wireWeight prev v = 1 := by
                dsimp only [Φ]; rw [dite_eq_right (by dsimp [v]; omega), dite_eq_left hv_lt]
                simp only [hch, dite_eq_right hi, dite_eq_right hp]
                have hsub : v.val - off k.val = r + 1 := by dsimp [v]; omega
                simp only [hsub]
                rw [ite_eq_right (by dsimp only [prev, kr] at hkr_out_lt ⊢; omega)]
              have hw2 : Φ.wireWeight cur v = w (e kr) (e k) := by
                dsimp only [Φ]; rw [dite_eq_right (by dsimp [v]; omega), dite_eq_left hv_lt]
                simp only [hch, dite_eq_right hi, dite_eq_right hp]
                have hsub : v.val - off k.val = r + 1 := by dsimp [v]; omega
                simp only [hsub, cur, kr, ↓reduceIte]
              change Φ.gatePoly v = _
              rw [Φ.gatePoly_add hg, hin, Finset.sum_pair hne, hw1, hw2, map_one, one_mul,
                ihr (by omega), ih kr hkr_lt]
              symm
              rw [Fin.sum_univ_castSucc]
              rfl
          have hp_pos : 0 < (preds k).length := Nat.pos_of_ne_zero hp
          have hout_eq : outGate k = off k.val + ((preds k).length - 1) := by dsimp [outGate]; omega
          have hlast := hprefix ((preds k).length - 1) (by omega)
          have hfin : (⟨outGate k,
              (houtGate_lt k).trans (by rw [hΦsz]; dsimp [sz, base]; omega)⟩ : Fin Φ.size) =
              ⟨off k.val + ((preds k).length - 1),
                (lt_of_lt_of_le (by omega : off k.val + ((preds k).length - 1) < off (k.val + 1))
                  (hoff_mono k.isLt)).trans (by rw [hΦsz]; dsimp [sz, base]; omega)⟩ :=
            Fin.ext hout_eq
          rw [hfin, hlast]
          have hlen_eq : (preds k).length - 1 + 1 = (preds k).length := by omega
          have hsum_list : (∑ i : Fin ((preds k).length - 1 + 1),
                let k' := (preds k)[i.val]'(by omega)
                C (w (e k') (e k)) *
                  ∑ j : Fin n, C (G.evalLinear w (e k') j) * X (Sum.inl j : Fin n ⊕ Fin n)) =
              ∑ k' ∈ Finset.univ.filter (fun k' : Fin m => e k ∈ G.outEdges (e k')),
                C (w (e k') (e k)) *
                  ∑ j : Fin n, C (G.evalLinear w (e k') j) * X (Sum.inl j : Fin n ⊕ Fin n) := by
            have h1 : (((Finset.univ.filter fun k' : Fin m => e k ∈ G.outEdges (e k')).toList).map
                (fun k' => C (w (e k') (e k)) * ∑ j : Fin n,
                  C (G.evalLinear w (e k') j) * X (Sum.inl j : Fin n ⊕ Fin n))).sum =
                ∑ k' ∈ Finset.univ.filter (fun k' : Fin m => e k ∈ G.outEdges (e k')),
                  C (w (e k') (e k)) * ∑ j : Fin n,
                    C (G.evalLinear w (e k') j) * X (Sum.inl j : Fin n ⊕ Fin n) := by
              rw [Finset.sum, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
            rw [← h1]
            change _ = ((preds k).map _).sum
            rw [list_map_sum_eq_fin_sum]
            refine Fintype.sum_equiv (finCongr hlen_eq) _ _ fun i => ?_
            simp
          rw [hsum_list]
          simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_mul, ← map_sum, G.evalLinear_not_input w hni j]
          congr 2
          have hsub_in : (Finset.univ.filter fun k' : Fin m => e k ∈ G.outEdges (e k')).image e ⊆
              G.inEdges (e k) := fun u hu => by
            obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hu
            exact G.mem_inEdges_iff.mpr (Finset.mem_filter.mp hk').2
          rw [← Finset.sum_image (f := fun u => w u (e k) * G.evalLinear w u j)
            (fun _ _ _ _ h => e.injective h)]
          refine Finset.sum_subset hsub_in fun u hu hnot => ?_
          by_cases huA : u ∈ Act
          · exfalso; apply hnot
            refine Finset.mem_image.mpr ⟨idxOf u huA, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by rw [hidx_spec u huA]; exact G.mem_inEdges_iff.mp hu⟩,
              hidx_spec u huA⟩
          · rw [evalLinear_eq_zero_of_not_scActive G w huA j, mul_zero]
  have hy_poly : ∀ i : Fin n,
      Φ.gatePoly ⟨base + i.val, by rw [hΦsz]; dsimp [sz]; omega⟩ = X (.inr i) := by
    intro i
    apply Φ.gatePoly_var
    dsimp only [Φ]
    have hbase_pos : 1 ≤ base := by dsimp [base, off]; omega
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
    have hsub : base + i.val - base = i.val := by omega
    simp only [hsub]
  have hmul_poly : ∀ i : Fin n,
      Φ.gatePoly ⟨base + n + i.val, by rw [hΦsz]; dsimp [sz]; omega⟩ =
        X (.inr i) * ∑ j : Fin n, C (G.transferMatrix w i j) * X (.inl j) := by
    intro i
    let v : Fin Φ.size := ⟨base + n + i.val, by rw [hΦsz]; dsimp [sz]; omega⟩
    have hbase_pos : 1 ≤ base := by dsimp [base, off]; omega
    have hg : Φ.gate v = .mul := by
      dsimp only [Φ]
      rw [dite_eq_right (by dsimp [v]; omega), dite_eq_right (by dsimp [v]; omega),
        dite_eq_right (by dsimp [v]; omega), ite_eq_left (by dsimp [v]; omega)]
    let a : Fin Φ.size := ⟨base + i.val, by rw [hΦsz]; dsimp [sz]; omega⟩
    let b : Fin Φ.size :=
      ⟨outGate (outV i), (houtGate_lt _).trans (by rw [hΦsz]; dsimp [sz, base]; omega)⟩
    have hne : a ≠ b := fun h => by
      have hval := congrArg Fin.val h
      have hlt : outGate (outV i) < base := houtGate_lt (outV i)
      dsimp [a, b] at hval; omega
    have hin : Φ.inEdges v = {a, b} := by
      dsimp only [Φ]
      rw [dite_eq_right (by dsimp [v]; omega), dite_eq_right (by dsimp [v]; omega),
        ite_eq_right (by dsimp [v]; omega), dite_eq_left (by dsimp [v]; omega)]
      have hsub : (⟨v.val - (base + n), by dsimp [v]; omega⟩ : Fin n) = i :=
        Fin.ext (by dsimp [v]; omega)
      simp only [hsub]
      ext u; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, a, b, v]; omega
    have hw : ∀ x, Φ.wireWeight x v = 1 := fun x => by
      dsimp only [Φ]; rw [dite_eq_right (by dsimp [v]; omega), dite_eq_right (by dsimp [v]; omega)]
    change Φ.gatePoly v = _
    rw [Φ.gatePoly_mul hg, hin, Finset.prod_pair hne, hw, hw, map_one, one_mul, one_mul,
      hy_poly i, hblock_poly m (outV i) (outV i).isLt, houtV_e i]
    simp only [G.transferMatrix_apply]
  have hsum_poly : ∀ t (ht : t ≤ n),
      Φ.gatePoly ⟨base + 2 * n + t, by rw [hΦsz]; dsimp [sz]; omega⟩ =
        ∑ i : Fin t, X (.inr ⟨i.val, by omega⟩) *
          ∑ j : Fin n, C (G.transferMatrix w ⟨i.val, by omega⟩ j) * X (.inl j) := by
    intro t
    have hbase_pos : 1 ≤ base := by dsimp [base, off]; omega
    induction t with
    | zero =>
      intro _
      have hg : Φ.gate ⟨base + 2 * n, by rw [hΦsz]; dsimp [sz]; omega⟩ = .const 0 := by
        dsimp only [Φ]
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_left rfl]
      rw [show (⟨base + 2 * n + 0, _⟩ : Fin Φ.size) =
        ⟨base + 2 * n, by rw [hΦsz]; dsimp [sz]; omega⟩ from rfl,
        Φ.gatePoly_const hg, map_zero, Fin.sum_univ_zero]
    | succ t ih =>
      intro ht
      let v : Fin Φ.size := ⟨base + 2 * n + (t + 1), by rw [hΦsz]; dsimp [sz]; omega⟩
      have hg : Φ.gate v = .add := by
        dsimp only [Φ]
        rw [dite_eq_right (by dsimp [v]; omega), dite_eq_right (by dsimp [v]; omega),
          dite_eq_right (by dsimp [v]; omega), ite_eq_right (by dsimp [v]; omega),
          ite_eq_right (by dsimp [v]; omega)]
      let a : Fin Φ.size := ⟨base + 2 * n + t, by rw [hΦsz]; dsimp [sz]; omega⟩
      let b : Fin Φ.size := ⟨base + n + t, by rw [hΦsz]; dsimp [sz]; omega⟩
      have hne : a ≠ b := fun h => by have := congrArg Fin.val h; dsimp [a, b] at this; omega
      have hin : Φ.inEdges v = {a, b} := by
        dsimp only [Φ]
        rw [dite_eq_right (by dsimp [v]; omega), dite_eq_right (by dsimp [v]; omega),
          ite_eq_right (by dsimp [v]; omega), dite_eq_right (by dsimp [v]; omega),
          ite_eq_right (by dsimp [v]; omega)]
        ext u; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, a, b, v]; omega
      have hw : ∀ x, Φ.wireWeight x v = 1 := fun x => by
        dsimp only [Φ]; rw [dite_eq_right (by dsimp [v]; omega),
          dite_eq_right (by dsimp [v]; omega)]
      change Φ.gatePoly v = _
      rw [Φ.gatePoly_add hg, hin, Finset.sum_pair hne, hw, hw, map_one, one_mul, one_mul,
        ih (by omega), hmul_poly ⟨t, by omega⟩]
      symm; rw [Fin.sum_univ_castSucc]; rfl
  refine ⟨Φ, hsz, hfi, (Φ.computes_iff _).mpr
    ⟨⟨base + 2 * n + n, by rw [hΦsz]; dsimp [sz]; omega⟩, ?_⟩⟩
  rw [hsum_poly n le_rfl, bilinearForm_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- **`Corollary cor:separation`** (`planar-circuit.tex:198-200`, `intro.tex:66-68`): over any
infinite field `F`, there exists an infinite family `{M_n}` of totally regular matrices such that
`C(yᵀ M_n x) = O(n)` and `C_p(yᵀ M_n x) = Ω(n log n)`. -/
theorem circuit_vs_planar_circuit_separation [Infinite F] :
    ∃ (C : ℕ) (c : ℝ), 0 < c ∧ ∀ n : ℕ, ∃ M : Matrix (Fin n) (Fin n) F,
      IsTotallyRegular M ∧
      circuitSize (bilinearForm M) ≤ C * n + 2 ∧
      c * (n : ℝ) * Real.log (n : ℝ) ≤ (planarCircuitSize (bilinearForm M) : ℝ) := by
  obtain ⟨C_sc, hsc⟩ := exists_linear_superconcentrator
  obtain ⟨c, hc, hlb⟩ := planar_circuit_lower_bound (F := F)
  refine ⟨2 * C_sc + 5, c, hc, fun n => ?_⟩
  obtain ⟨G, hE, _⟩ := hsc n
  obtain ⟨w, hTR⟩ := exists_totallyRegular_weight_of_superconcentrator (F := F) G
  obtain ⟨Φ, hsz, hfi, hcomp⟩ := exists_circuit_of_superconcentrator G w
  refine ⟨G.transferMatrix w, hTR, ?_, (hlb n _ hTR).1⟩
  have hmem : Φ.size ∈ {s : ℕ | ∃ Ψ : ArithCircuit F (Fin n ⊕ Fin n),
      Ψ.size = s ∧ Ψ.IsFanInTwo ∧ Ψ.Computes (bilinearForm (G.transferMatrix w))} :=
    ⟨Φ, rfl, hfi, hcomp⟩
  exact (Nat.sInf_le hmem).trans (by nlinarith)

/-- **`Corollary cor:separation1`** (`ro-planar-circuits.tex:67-69`): over any infinite field `F`,
there exists an infinite family `{M_n}` of totally regular matrices such that `C(yᵀ M_n x) = O(n)`
and `C_p^r(yᵀ M_n x) = Ω(n²)`. -/
theorem circuit_vs_ro_planar_separation [Infinite F] :
    ∃ (C : ℕ) (c : ℝ), 0 < c ∧ ∀ n : ℕ, ∃ M : Matrix (Fin n) (Fin n) F,
      IsTotallyRegular M ∧
      circuitSize (bilinearForm M) ≤ C * n + 2 ∧
      c * (n : ℝ) ^ 2 ≤ (readOncePlanarCircuitSize (bilinearForm M) : ℝ) := by
  obtain ⟨C_sc, hsc⟩ := exists_linear_superconcentrator
  obtain ⟨c, hc, hlb⟩ := ro_planar_circuit_lower_bound (F := F)
  refine ⟨2 * C_sc + 5, c, hc, fun n => ?_⟩
  obtain ⟨G, hE, _⟩ := hsc n
  obtain ⟨w, hTR⟩ := exists_totallyRegular_weight_of_superconcentrator (F := F) G
  obtain ⟨Φ, hsz, hfi, hcomp⟩ := exists_circuit_of_superconcentrator G w
  refine ⟨G.transferMatrix w, hTR, ?_, hlb n _ hTR⟩
  have hmem : Φ.size ∈ {s : ℕ | ∃ Ψ : ArithCircuit F (Fin n ⊕ Fin n),
      Ψ.size = s ∧ Ψ.IsFanInTwo ∧ Ψ.Computes (bilinearForm (G.transferMatrix w))} :=
    ⟨Φ, rfl, hfi, hcomp⟩
  exact (Nat.sInf_le hmem).trans (by nlinarith)

end LinearSuperconcentratorUpperBounds

/-! ### 4. Observation (`ro-planar-circuits.tex:44-46`): Super-Quadratic `C_p^r` Implies `C` -/

section PlanarizationObservation

variable {F : Type*} [Field F]

/-- Any fan-in-2 arithmetic circuit of size `s` over `Fin n` can be made read-once with size
`s + n` by introducing `n` canonical variable leaves and replacing duplicate variable leaves by
fan-in-1 copy gates. -/
theorem circuit_to_readOnce {n : ℕ} (Φ : ArithCircuit F (Fin n)) (hfi : Φ.IsFanInTwo) :
    ∃ Ψ : ArithCircuit F (Fin n),
      Ψ.size = n + Φ.size ∧ Ψ.IsFanInTwo ∧ Ψ.IsReadOnce ∧
      (∀ (v : Fin Φ.size) (hv : n + v.val < Ψ.size),
        Ψ.gatePoly ⟨n + v.val, hv⟩ = Φ.gatePoly v) := by
  classical
  let sz := n + Φ.size
  let shift (u : Fin Φ.size) : Fin sz := ⟨n + u.val, by omega⟩
  let Ψ : ArithCircuit F (Fin n) :=
    { size := sz
      gate := fun v =>
        if h : v.val < n then .var ⟨v.val, h⟩
        else match Φ.gate ⟨v.val - n, by omega⟩ with
          | .var _ => .add
          | g => g
      inEdges := fun v =>
        if h : v.val < n then ∅
        else match Φ.gate ⟨v.val - n, by omega⟩ with
          | .var i => {⟨i.val, by omega⟩}
          | _ => (Φ.inEdges ⟨v.val - n, by omega⟩).image shift
      wireWeight := fun u v =>
        if h : v.val < n then 1
        else match Φ.gate ⟨v.val - n, by omega⟩ with
          | .var _ => 1
          | _ => if hu : n ≤
            u.val then Φ.wireWeight ⟨u.val - n, by omega⟩ ⟨v.val - n, by omega⟩ else 1
      acyclic := fun v u hu => by
        split_ifs at hu with h1
        · exact (Finset.notMem_empty _ hu).elim
        · cases hg : Φ.gate ⟨v.val - n, by omega⟩ with
          | var i =>
            rw [hg] at hu; rw [Finset.mem_singleton.mp hu]; exact Fin.lt_def.mpr (by dsimp; omega)
          | const _ =>
            rw [hg] at hu; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
            have hlt := Fin.lt_def.mp (Φ.acyclic _ _ ha); dsimp only at hlt
            exact Fin.lt_def.mpr (by dsimp [shift]; omega)
          | add =>
            rw [hg] at hu; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
            have hlt := Fin.lt_def.mp (Φ.acyclic _ _ ha); dsimp only at hlt
            exact Fin.lt_def.mpr (by dsimp [shift]; omega)
          | mul =>
            rw [hg] at hu; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
            have hlt := Fin.lt_def.mp (Φ.acyclic _ _ ha); dsimp only at hlt
            exact Fin.lt_def.mpr (by dsimp [shift]; omega)
      input_inEdges_empty := fun v hv => by
        split_ifs at hv ⊢ with h1
        · rfl
        · cases hg : Φ.gate ⟨v.val - n, by omega⟩ with
          | var i => rw [hg] at hv; rcases hv with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
          | const c =>
            dsimp only
            rw [Φ.input_inEdges_empty _ (Or.inr ⟨c, hg⟩), Finset.image_empty]
          | add => rw [hg] at hv; rcases hv with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
          | mul => rw [hg] at hv; rcases hv with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h }
  have hfi' : Ψ.IsFanInTwo := (Ψ.isFanInTwo_iff).mpr fun v => by
    dsimp only [Ψ]
    split_ifs with h1
    · simp
    · cases Φ.gate ⟨v.val - n, by omega⟩ with
      | var _ => simp
      | const _ => exact Finset.card_image_le.trans ((Φ.isFanInTwo_iff).mp hfi _)
      | add => exact Finset.card_image_le.trans ((Φ.isFanInTwo_iff).mp hfi _)
      | mul => exact Finset.card_image_le.trans ((Φ.isFanInTwo_iff).mp hfi _)
  have hro : Ψ.IsReadOnce := by
    rw [Ψ.isReadOnce_iff]
    intro x u v hu hv
    dsimp only [Ψ] at hu hv
    have hparse : ∀ w : Fin sz,
        (if h : w.val < n then GateLabel.var ⟨w.val, h⟩
         else match Φ.gate ⟨w.val - n, by omega⟩ with | .var _ => .add | g => g) = .var x →
        w.val = x.val := fun w hw => by
      split_ifs at hw with h1
      · cases hw; rfl
      · cases hg : Φ.gate ⟨w.val - n, by omega⟩ <;> rw [hg] at hw <;> cases hw
    exact Fin.ext ((hparse u hu).trans (hparse v hv).symm)
  have hleaf : ∀ i : Fin n, Ψ.gatePoly ⟨i.val, by dsimp [Ψ, sz]; omega⟩ = X i := fun i =>
    Ψ.gatePoly_var (by dsimp only [Ψ]; rw [dite_eq_left i.isLt])
  have hpoly : ∀ k (v : Fin Φ.size), v.val < k → Ψ.gatePoly (shift v) = Φ.gatePoly v := by
    intro k; induction k with
    | zero => intro v hv; omega
    | succ k ih =>
      intro v hv
      have hshift_inj : Function.Injective shift := fun a b h =>
        Fin.ext (by have := congrArg Fin.val h; dsimp [shift] at this; omega)
      have hsub : (⟨(shift v).val - n, by dsimp [shift]; omega⟩ : Fin Φ.size) = v :=
        Fin.ext (by dsimp [shift]; omega)
      cases hgv : Φ.gate v with
      | var i =>
        have hg : Ψ.gate (shift v) = .add := by
          dsimp only [Ψ]; rw [dite_eq_right (by dsimp [shift]; omega), hsub, hgv]
        have hin : Ψ.inEdges (shift v) = {⟨i.val, by dsimp [Ψ, sz]; omega⟩} := by
          dsimp only [Ψ]; rw [dite_eq_right (by dsimp [shift]; omega), hsub, hgv]
        have hw : Ψ.wireWeight ⟨i.val, by dsimp [Ψ, sz]; omega⟩ (shift v) = 1 := by
          dsimp only [Ψ]; rw [dite_eq_right (by dsimp [shift]; omega), hsub, hgv]
        rw [Ψ.gatePoly_add hg, hin, Finset.sum_singleton, hw, map_one, one_mul, hleaf i,
          Φ.gatePoly_var hgv]
      | const c =>
        have hg : Ψ.gate (shift v) = .const c := by
          dsimp only [Ψ]; rw [dite_eq_right (by dsimp [shift]; omega), hsub, hgv]
        rw [Ψ.gatePoly_const hg, Φ.gatePoly_const hgv]
      | add =>
        have hg : Ψ.gate (shift v) = .add := by
          dsimp only [Ψ]; rw [dite_eq_right (by dsimp [shift]; omega), hsub, hgv]
        have hin : Ψ.inEdges (shift v) = (Φ.inEdges v).image shift := by
          dsimp only [Ψ]; rw [dite_eq_right (by dsimp [shift]; omega), hsub, hgv]
        rw [Ψ.gatePoly_add hg, Φ.gatePoly_add hgv, hin,
          Finset.sum_image (fun _ _ _ _ h => hshift_inj h)]
        refine Finset.sum_congr rfl fun a ha => ?_
        have hsuba : (⟨(shift a).val - n, by dsimp [shift]; omega⟩ : Fin Φ.size) = a :=
          Fin.ext (by dsimp [shift]; omega)
        have hw : Ψ.wireWeight (shift a) (shift v) = Φ.wireWeight a v := by
          dsimp only [Ψ]; rw [dite_eq_right (by dsimp [shift]; omega), hsub, hgv,
            dite_eq_left (by dsimp [shift]; omega), hsuba]
        rw [hw, ih a (by have := Fin.lt_def.mp (Φ.acyclic v a ha); omega)]
      | mul =>
        have hg : Ψ.gate (shift v) = .mul := by
          dsimp only [Ψ]; rw [dite_eq_right (by dsimp [shift]; omega), hsub, hgv]
        have hin : Ψ.inEdges (shift v) = (Φ.inEdges v).image shift := by
          dsimp only [Ψ]; rw [dite_eq_right (by dsimp [shift]; omega), hsub, hgv]
        rw [Ψ.gatePoly_mul hg, Φ.gatePoly_mul hgv, hin,
          Finset.prod_image (fun _ _ _ _ h => hshift_inj h)]
        refine Finset.prod_congr rfl fun a ha => ?_
        have hsuba : (⟨(shift a).val - n, by dsimp [shift]; omega⟩ : Fin Φ.size) = a :=
          Fin.ext (by dsimp [shift]; omega)
        have hw : Ψ.wireWeight (shift a) (shift v) = Φ.wireWeight a v := by
          dsimp only [Ψ]; rw [dite_eq_right (by dsimp [shift]; omega), hsub, hgv,
            dite_eq_left (by dsimp [shift]; omega), hsuba]
        rw [hw, ih a (by have := Fin.lt_def.mp (Φ.acyclic v a ha); omega)]
  exact ⟨Ψ, rfl, hfi', hro, fun v _ => hpoly Φ.size v v.isLt⟩

/-- **`Observation` (`ro-planar-circuits.tex:44-46`)**: for any family `{f_n}` of `n`-variate
polynomials and any `ε > 0`, `C_p^r(f_n) = Ω(n^{2+ε})` implies `C(f_n) = Ω(n^{1 + ε/2})`. -/
theorem ro_planar_superquadratic_implies_circuit_superlinear
    (f : ∀ n : ℕ, MvPolynomial (Fin n) F)
    (hcomp : ∀ n : ℕ, ∃ Φ : ArithCircuit F (Fin n), Φ.IsFanInTwo ∧ Φ.Computes (f n))
    {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) {N₀ : ℕ}
    (hro_lb : ∀ n ≥ N₀, c * (n : ℝ) ^ (2 + ε) ≤ (readOncePlanarCircuitSize (f n) : ℝ)) :
    ∃ (c' : ℝ) (N₁ : ℕ), 0 < c' ∧ ∀ n ≥ N₁,
      c' * (n : ℝ) ^ (1 + ε / 2) ≤ (circuitSize (f n) : ℝ) := by
  have hbound : ∀ n : ℕ, 1 ≤ n →
      readOncePlanarCircuitSize (f n) ≤ 18 * (circuitSize (f n) + n) ^ 2 := by
    intro n hn
    let S : Set ℕ := {s : ℕ | ∃ Φ : ArithCircuit F (Fin n),
      Φ.size = s ∧ Φ.IsFanInTwo ∧ Φ.Computes (f n)}
    have hne : S.Nonempty := by obtain ⟨Φ, h1, h2⟩ := hcomp n; exact ⟨Φ.size, Φ, rfl, h1, h2⟩
    obtain ⟨Φ, hΦsz, hΦfi, hΦcomp⟩ := Nat.sInf_mem hne
    obtain ⟨Ψ, hΨsz, hΨfi, hΨro, hΨpoly⟩ := circuit_to_readOnce Φ hΦfi
    obtain ⟨o, ho⟩ := (Φ.computes_iff _).mp hΦcomp
    have hΨcomp : Ψ.Computes (f n) :=
      (Ψ.computes_iff _).mpr ⟨⟨n + o.val, by omega⟩, (hΨpoly o (by omega)).trans ho⟩
    obtain ⟨Φ', hΦ'sz, hΦ'fi, hΦ'P, hΦ'ro, hΦ'comp⟩ := lemma_planarization Ψ hΨfi hΨcomp
    have hmem : Φ'.size ∈ {s : ℕ | ∃ Γ : ArithCircuit F (Fin n),
        Γ.size = s ∧ Γ.IsFanInTwo ∧ Γ.IsReadOncePlanar ∧ Γ.Computes (f n)} :=
      ⟨Φ', rfl, hΦ'fi, (Φ'.isReadOncePlanar_iff).mpr ⟨hΦ'P, hΦ'ro hΨro⟩, hΦ'comp⟩
    have hsInf : readOncePlanarCircuitSize (f n) ≤ Φ'.size := Nat.sInf_le hmem
    have hCeq : circuitSize (f n) = Φ.size := hΦsz.symm
    have hm1 : 1 ≤ Φ.size + n := by omega
    calc readOncePlanarCircuitSize (f n) ≤ (2 * (n + Φ.size) + 1) * (4 * (n + Φ.size) + 1) := by
            rw [← hΨsz, ← hΦ'sz]; exact hsInf
      _ ≤ (3 * (Φ.size + n)) * (6 * (Φ.size + n)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 18 * (circuitSize (f n) + n) ^ 2 := by rw [hCeq]; ring
  -- Pick `N₁ ≥ max N₀ 1` large enough that `72 < c * (N₁ : ℝ) ^ ε`.
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((72 / c) ^ (1 / ε))
  let N₁ := max (max N₀ 1) (N₂ + 1)
  refine ⟨Real.sqrt (c / 72), N₁, Real.sqrt_pos.mpr (by positivity), fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_trans (le_max_right N₀ 1) (le_max_left _ _)) hn
  have hn0 : N₀ ≤ n := le_trans (le_trans (le_max_left N₀ 1) (le_max_left _ _)) hn
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h18 : (readOncePlanarCircuitSize (f n) : ℝ) ≤
      18 * ((circuitSize (f n) : ℝ) + (n : ℝ)) ^ 2 := by
    exact_mod_cast hbound n hn1
  have hlb := hro_lb n hn0
  have hn_eps : (72 / c) < (n : ℝ) ^ ε := by
    have hgt : (72 / c) ^ (1 / ε) < (n : ℝ) := by
      have : (N₂ : ℝ) < (n : ℝ) := by exact_mod_cast (show N₂ < n by omega)
      linarith
    have h72_pos : (0 : ℝ) < 72 / c := by positivity
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg h72_pos.le _) hgt hε
    rwa [← Real.rpow_mul h72_pos.le, one_div_mul_cancel hε.ne', Real.rpow_one] at hpow
  have hC_ge_n : (n : ℝ) ≤ (circuitSize (f n) : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hle72 : (readOncePlanarCircuitSize (f n) : ℝ) ≤ 72 * (n : ℝ) ^ 2 := by
      nlinarith [sq_nonneg ((circuitSize (f n) : ℝ) + (n : ℝ))]
    have hsplit : (n : ℝ) ^ (2 + ε) = (n : ℝ) ^ 2 * (n : ℝ) ^ ε := by
      rw [Real.rpow_add hnR_pos, Real.rpow_two]
    have h72_lt : 72 * (n : ℝ) ^ 2 < c * (n : ℝ) ^ (2 + ε) := by
      rw [hsplit]
      have hmul : 72 < c * (n : ℝ) ^ ε := by
        have := mul_lt_mul_of_pos_left hn_eps hc
        rwa [mul_div_cancel₀ _ hc.ne'] at this
      nlinarith [sq_pos_of_pos hnR_pos]
    linarith
  have h72C : c * (n : ℝ) ^ (2 + ε) ≤ 72 * (circuitSize (f n) : ℝ) ^ 2 := by
    have : 18 * ((circuitSize (f n) : ℝ) + (n : ℝ)) ^ 2 ≤ 72 * (circuitSize (f n) : ℝ) ^ 2 := by
      nlinarith
    linarith
  have hdiv : (c / 72) * (n : ℝ) ^ (2 + ε) ≤ (circuitSize (f n) : ℝ) ^ 2 := by linarith
  have hsq : Real.sqrt ((c / 72) * (n : ℝ) ^ (2 + ε)) ≤ (circuitSize (f n) : ℝ) := by
    calc Real.sqrt ((c / 72) * (n : ℝ) ^ (2 + ε))
        ≤ Real.sqrt ((circuitSize (f n) : ℝ) ^ 2) := Real.sqrt_le_sqrt hdiv
      _ = (circuitSize (f n) : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)
  have hsqrt_eq : Real.sqrt ((c / 72) * (n : ℝ) ^ (2 + ε)) =
      Real.sqrt (c / 72) * (n : ℝ) ^ (1 + ε / 2) := by
    rw [Real.sqrt_mul (by positivity)]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hnR_pos.le]
    congr 1; ring
  rwa [hsqrt_eq] at hsq

end PlanarizationObservation

end Papers.arxiv_2509_11322
