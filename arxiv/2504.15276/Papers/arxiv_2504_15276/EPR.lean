module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Apte, Eunou Lee, Kunal Marwaha, Ojas
   Parekh, James Sud, "Improved Algorithms for Quantum MaxCut via Partially Entangled
   Matchings", arXiv:2504.15276, https://arxiv.org/abs/2504.15276. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_15276.EPRCircuit
public import Papers.arxiv_2504_15276.Monogamy
public import Papers.arxiv_2504_15276.EPRNumerical
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Fractional Matching Algorithm for EPR (Algorithm 1 & Theorem 1)

This module proves King (2023) Lemma 9 (`eq:epr_single_edge_energy`), Theorem 1
(`thm:epr_improved`), exact tightness of Algorithm 1 on a single edge `K_2` (§1), and a
counterexample showing that Eq. (`eq:epr_single_edge_energy`) in §4.1 applies to `h^{EPR}_{ij}`
rather than the literally written `h^{QMC}_{ij}` in `arXiv:2504.15276`.

## Main definitions

* `eprTheta`: the optimal parameter `θ = (ln φ) / 2` (`eq:epr_frac_specialtheta`).
* `eprFracMatchingAngle`: the angle assignment `γ_{uv} = (1 / 2) arccos(exp(-θ m_{uv}))`
  (`eq:epr_frac_match_gamma_assignment`).

## Main results

* `king_lemma9_epr`: **King (2023) Lemma 9** (`eq:epr_single_edge_energy` for `h^{EPR}_{ij}`).
* `counterexample_king_lemma9_qmc_typo`: on `K_2` with `γ = π / 8`, `⟨χ|h^{QMC}_{01}|χ⟩ = 0`
  whereas the right-hand side of Eq. (`eq:epr_single_edge_energy`) is `1 + √2 / 2 > 0`.
* `thm_epr_improved`, `thm_epr_improved_gt_0809`: **Theorem 1 (`thm:epr_improved`)** —
  Algorithm 1 achieves a `(φ / 2)`-approximation (`> 0.809`) to EPR on all weighted graphs.
* `epr_algo1_tight_K2`: exact tightness of Algorithm 1 on `K_2` with ratio `φ / 2`.
-/

public section

open Matrix Finset Complex
open scoped Kronecker

namespace Papers.arxiv_2504_15276

section KingLemma9

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Common-neighbor positive recurrence for `Z_i Z_j` and `Q_i Q_j` over `C` (`i, j ∉ C`). -/
private theorem zeroExp_common_ZZ_QQ {i j : V} (hij : i ≠ j) (C : Finset V)
    (hi : i ∉ C) (hj : j ∉ C) (γ : Sym2 V → ℝ)
    (hcos : ∀ k ∈ C, 0 ≤ Real.cos (2 * γ s(i, k)) ∧ 0 ≤ Real.cos (2 * γ s(j, k)))
    (hsin : ∀ k ∈ C, 0 ≤ Real.sin (2 * γ s(i, k)) ∧ 0 ≤ Real.sin (2 * γ s(j, k))) :
    let WC := eprEdgeProd ((C.image fun k => s(i, k)) ∪ (C.image fun k => s(j, k))) γ
    (∃ a b : ℝ,
      zeroExp (WCᴴ * (embed1 i pauliZ * embed1 j pauliZ) * WC) = (a : ℂ) ∧
      zeroExp (WCᴴ * (embed1 i pauliQ * embed1 j pauliQ) * WC) = (b : ℂ) ∧
      (∏ k ∈ C, Real.cos (2 * γ s(i, k)) * Real.cos (2 * γ s(j, k))) ≤ a ∧
      0 ≤ b) := by
  classical
  induction C using Finset.induction_on with
  | empty =>
    refine ⟨1, 0, ?_, ?_, by simp, le_rfl⟩
    · simp only [Finset.image_empty, Finset.union_empty, eprEdgeProd_empty,
        conjTranspose_one, one_mul, mul_one]
      rw [zeroExp_embed1_pauliZ_mul]
      simp [embed1_entry, pauliZ_eq_tauCeti, TauCeti.pauli_apply]
    · simp only [Finset.image_empty, Finset.union_empty, eprEdgeProd_empty,
        conjTranspose_one, one_mul, mul_one]
      exact zeroExp_embed1_pauliQ_mul_eq_zero (commute_embed1 hij.symm pauliQ pauliZ)
  | @insert k C' hk ih =>
    have hik : i ≠ k := fun h => hi (h ▸ mem_insert_self _ _)
    have hjk : j ≠ k := fun h => hj (h ▸ mem_insert_self _ _)
    have hi' : i ∉ C' := fun h => hi (mem_insert_of_mem h)
    have hj' : j ∉ C' := fun h => hj (mem_insert_of_mem h)
    obtain ⟨a', b', ha'_eq, hb'_eq, ha'_ge, hb'_ge⟩ := ih hi' hj'
      (fun x hx => hcos x (mem_insert_of_mem hx))
      (fun x hx => hsin x (mem_insert_of_mem hx))
    set E' := (C'.image fun x => s(i, x)) ∪ (C'.image fun x => s(j, x))
    set W' := eprEdgeProd E' γ
    have hE_eq : ((insert k C').image fun x => s(i, x)) ∪ ((insert k C').image fun x => s(j, x)) =
        insert s(i, k) (insert s(j, k) E') := by
      ext e; simp only [E', Finset.image_insert, Finset.mem_union, Finset.mem_insert]; tauto
    have hne_edges : s(i, k) ≠ s(j, k) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hij h1
      · exact hik h1
    have hnot_i : s(i, k) ∉ E' := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp h1
        rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, _⟩
        · exact hk (h ▸ hx)
        · exact hik h1
      · obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp h2
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hij h1.symm
        · exact hjk h1
    have hnot_j : s(j, k) ∉ E' := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp h1
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hij h1
        · exact hik h1
      · obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp h2
        rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, _⟩
        · exact hk (h ▸ hx)
        · exact hjk h1
    have hWC_eq : eprEdgeProd (((insert k C').image fun x => s(i, x)) ∪
        ((insert k C').image fun x => s(j, x))) γ =
        (eprEdgeGate i k (γ s(i, k)) * eprEdgeGate j k (γ s(j, k))) * W' := by
      rw [hE_eq, eprEdgeProd_insert (by simp [hne_edges, hnot_i]), eprEdgeProd_insert hnot_j,
        eprEdgeGateSym2_mk hik, eprEdgeGateSym2_mk hjk, Matrix.mul_assoc]
    have hW'_comm_k : ∀ A, Commute W' (embed1 k A) := fun A =>
      commute_eprEdgeProd_embed1 (fun e he => by
        rcases Finset.mem_union.mp he with h1 | h2
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1
          rw [Sym2.mem_iff, not_or]; exact ⟨hik.symm, fun h => hk (h ▸ hx)⟩
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h2
          rw [Sym2.mem_iff, not_or]; exact ⟨hjk.symm, fun h => hk (h ▸ hx)⟩) γ A
    have hW'h_comm_k : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, A.IsHermitian →
        Commute W'ᴴ (embed1 k A) := fun A hA => by
      have := congrArg Matrix.conjTranspose (hW'_comm_k A).eq
      rw [conjTranspose_mul, conjTranspose_mul, embed1_conjTranspose, hA.eq] at this
      exact this.symm
    set Ui := eprEdgeGate i k (γ s(i, k))
    set Uj := eprEdgeGate j k (γ s(j, k))
    have hUi_comm_j : ∀ A, Commute Ui (embed1 j A) := fun A => by
      simpa [Ui, eprEdgeGateSym2_mk hik] using
        commute_eprEdgeGateSym2_embed1 (e := s(i, k)) (v := j)
          (by rw [Sym2.mem_iff, not_or]; exact ⟨hij.symm, hjk⟩) (γ s(i, k)) A
    have hUj_comm_i : ∀ A, Commute Uj (embed1 i A) := fun A => by
      simpa [Uj, eprEdgeGateSym2_mk hjk] using
        commute_eprEdgeGateSym2_embed1 (e := s(j, k)) (v := i)
          (by rw [Sym2.mem_iff, not_or]; exact ⟨hij, hik⟩) (γ s(j, k)) A
    have hUiUj : Commute Ui Uj := by
      simpa [Ui, Uj, eprEdgeGateSym2_mk hik, eprEdgeGateSym2_mk hjk] using
        commute_eprEdgeGateSym2 s(i, k) s(j, k) (γ s(i, k)) (γ s(j, k))
    -- Conjugation of `A_i B_j` by `Ui Uj` factors as `(Uiᴴ A_i Ui) * (Ujᴴ B_j Uj)`
    have hfactor : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ,
        (Ui * Uj)ᴴ * (embed1 i A * embed1 j B) * (Ui * Uj) =
        (Uiᴴ * embed1 i A * Ui) * (Ujᴴ * embed1 j B * Uj) := fun A B => by
      have hUjh_comm_i : Commute Ujᴴ (embed1 i A) := by
        simpa [Uj, eprEdgeGate_conjTranspose hjk, eprEdgeGateSym2_mk hjk] using
          commute_eprEdgeGateSym2_embed1 (e := s(j, k)) (v := i)
            (by rw [Sym2.mem_iff, not_or]; exact ⟨hij, hik⟩) (-γ s(j, k)) A
      have hUi_comm_Ujh : Commute Ui Ujᴴ := by
        simpa [Ui, Uj, eprEdgeGate_conjTranspose hjk, eprEdgeGateSym2_mk hik,
          eprEdgeGateSym2_mk hjk] using
          commute_eprEdgeGateSym2 s(i, k) s(j, k) (γ s(i, k)) (-γ s(j, k))
      calc (Ui * Uj)ᴴ * (embed1 i A * embed1 j B) * (Ui * Uj)
          = Ujᴴ * Uiᴴ * embed1 i A * embed1 j B * Ui * Uj := by
            rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = Ujᴴ * (Uiᴴ * embed1 i A) * (Ui * embed1 j B) * Uj := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (embed1 j B) Ui, (hUi_comm_j B).symm.eq, Matrix.mul_assoc]
        _ = (Uiᴴ * embed1 i A) * Ujᴴ * Ui * embed1 j B * Uj := by
            have hswap_h : Ujᴴ * Uiᴴ = Uiᴴ * Ujᴴ := by
              have := congrArg Matrix.conjTranspose hUiUj.eq
              rw [conjTranspose_mul, conjTranspose_mul] at this; exact this
            calc Ujᴴ * (Uiᴴ * embed1 i A) * (Ui * embed1 j B) * Uj
                = (Ujᴴ * Uiᴴ) * embed1 i A * (Ui * embed1 j B) * Uj := by
                  simp only [Matrix.mul_assoc]
              _ = (Uiᴴ * Ujᴴ) * embed1 i A * (Ui * embed1 j B) * Uj := by rw [hswap_h]
              _ = Uiᴴ * (Ujᴴ * embed1 i A) * (Ui * embed1 j B) * Uj := by
                  simp only [Matrix.mul_assoc]
              _ = Uiᴴ * (embed1 i A * Ujᴴ) * (Ui * embed1 j B) * Uj := by rw [hUjh_comm_i.eq]
              _ = _ := by simp only [Matrix.mul_assoc]
        _ = (Uiᴴ * embed1 i A * Ui) * (Ujᴴ * embed1 j B * Uj) := by
            calc (Uiᴴ * embed1 i A) * Ujᴴ * Ui * embed1 j B * Uj
                = (Uiᴴ * embed1 i A) * (Ujᴴ * Ui) * embed1 j B * Uj := by
                  simp only [Matrix.mul_assoc]
              _ = (Uiᴴ * embed1 i A) * (Ui * Ujᴴ) * embed1 j B * Uj := by
                  rw [hUi_comm_Ujh.symm.eq]
              _ = _ := by simp only [Matrix.mul_assoc]
    have hkill : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ,
        zeroExp (W'ᴴ * ((embed1 i A * embed1 j B) * embed1 k pauliP) * W') = 0 := fun A B => by
      have hpull : W'ᴴ * ((embed1 i A * embed1 j B) * embed1 k pauliP) * W' =
          embed1 k pauliP * (W'ᴴ * (embed1 i A * embed1 j B) * W') := by
        calc W'ᴴ * ((embed1 i A * embed1 j B) * embed1 k pauliP) * W'
            = W'ᴴ * (embed1 k pauliP * (embed1 i A * embed1 j B)) * W' := by
              rw [((commute_embed1 hik A pauliP).mul_left (commute_embed1 hjk B pauliP)).eq]
          _ = (W'ᴴ * embed1 k pauliP) * (embed1 i A * embed1 j B) * W' := by
              simp only [Matrix.mul_assoc]
          _ = (embed1 k pauliP * W'ᴴ) * (embed1 i A * embed1 j B) * W' := by
              rw [(hW'h_comm_k pauliP isHermitian_pauliP).eq]
          _ = _ := by simp only [Matrix.mul_assoc]
      rw [hpull]
      refine zeroExp_embed1_pauliP_mul_eq_zero ?_
      exact ((hW'h_comm_k pauliZ isHermitian_pauliZ).mul_left
        ((commute_embed1 hik A pauliZ).mul_left (commute_embed1 hjk B pauliZ))).mul_left
        (hW'_comm_k pauliZ)
    set ci := Real.cos (2 * γ s(i, k))
    set cj := Real.cos (2 * γ s(j, k))
    set si := Real.sin (2 * γ s(i, k))
    set sj := Real.sin (2 * γ s(j, k))
    have hZZ_step : zeroExp ((Ui * Uj * W')ᴴ * (embed1 i pauliZ * embed1 j pauliZ) *
        (Ui * Uj * W')) = ((ci * cj * a' + si * sj * b' : ℝ) : ℂ) := by
      have h1 : (Ui * Uj * W')ᴴ * (embed1 i pauliZ * embed1 j pauliZ) * (Ui * Uj * W') =
          W'ᴴ * ((Ui * Uj)ᴴ * (embed1 i pauliZ * embed1 j pauliZ) * (Ui * Uj)) * W' := by
        rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      rw [h1, hfactor, conj_embed1_pauliZ_by_gate hik, conj_embed1_pauliZ_by_gate hjk]
      have hexp :
          ((ci : ℂ) • embed1 i pauliZ - (si : ℂ) • (embed1 i pauliQ * embed1 k pauliP)) *
          ((cj : ℂ) • embed1 j pauliZ - (sj : ℂ) • (embed1 j pauliQ * embed1 k pauliP)) =
          ((ci * cj : ℝ) : ℂ) • (embed1 i pauliZ * embed1 j pauliZ) +
          ((si * sj : ℝ) : ℂ) • (embed1 i pauliQ * embed1 j pauliQ) -
          ((ci * sj : ℝ) : ℂ) • ((embed1 i pauliZ * embed1 j pauliQ) * embed1 k pauliP) -
          ((si * cj : ℝ) : ℂ) • ((embed1 i pauliQ * embed1 j pauliZ) * embed1 k pauliP) := by
        have ht4 : (embed1 i pauliQ * embed1 k pauliP) * (embed1 j pauliQ * embed1 k pauliP) =
            embed1 i pauliQ * embed1 j pauliQ := by
          calc (embed1 i pauliQ * embed1 k pauliP) * (embed1 j pauliQ * embed1 k pauliP)
              = embed1 i pauliQ * (embed1 k pauliP * embed1 j pauliQ) * embed1 k pauliP := by
                simp only [Matrix.mul_assoc]
            _ = embed1 i pauliQ * (embed1 j pauliQ * embed1 k pauliP) * embed1 k pauliP := by
                rw [commute_embed1 hjk.symm pauliP pauliQ]
            _ = embed1 i pauliQ * embed1 j pauliQ * (embed1 k pauliP * embed1 k pauliP) := by
                simp only [Matrix.mul_assoc]
            _ = embed1 i pauliQ * embed1 j pauliQ := by
                rw [← embed1_mul, pauliP_mul_self, embed1_one, mul_one]
        have ht3 : (embed1 i pauliQ * embed1 k pauliP) * embed1 j pauliZ =
            (embed1 i pauliQ * embed1 j pauliZ) * embed1 k pauliP := by
          rw [Matrix.mul_assoc, commute_embed1 hjk.symm pauliP pauliZ, ← Matrix.mul_assoc]
        simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, Complex.ofReal_mul,
          ht4, ht3, Matrix.mul_assoc]
        ext σ τ; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [hexp]
      simp only [mul_add, mul_sub, add_mul, sub_mul, mul_smul_comm, smul_mul_assoc]
      have hlin : ∀ X Y Z T : Matrix (V → Fin 2) (V → Fin 2) ℂ,
          zeroExp (X + Y - Z - T) = zeroExp X + zeroExp Y - zeroExp Z - zeroExp T :=
            fun _ _ _ _ => rfl
      rw [hlin]
      simp only [Matrix.smul_apply, smul_eq_mul]
      change ((ci * cj : ℝ) : ℂ) * zeroExp (W'ᴴ * (embed1 i pauliZ * embed1 j pauliZ) * W') +
        ((si * sj : ℝ) : ℂ) * zeroExp (W'ᴴ * (embed1 i pauliQ * embed1 j pauliQ) * W') -
        ((ci * sj : ℝ) : ℂ) *
          zeroExp (W'ᴴ * ((embed1 i pauliZ * embed1 j pauliQ) * embed1 k pauliP) * W') -
        ((si * cj : ℝ) : ℂ) *
          zeroExp (W'ᴴ * ((embed1 i pauliQ * embed1 j pauliZ) * embed1 k pauliP) * W') = _
      rw [ha'_eq, hb'_eq, hkill pauliZ pauliQ, hkill pauliQ pauliZ]
      push_cast; ring
    have hQQ_step : zeroExp ((Ui * Uj * W')ᴴ * (embed1 i pauliQ * embed1 j pauliQ) *
        (Ui * Uj * W')) = ((ci * cj * b' + si * sj * a' : ℝ) : ℂ) := by
      have h1 : (Ui * Uj * W')ᴴ * (embed1 i pauliQ * embed1 j pauliQ) * (Ui * Uj * W') =
          W'ᴴ * ((Ui * Uj)ᴴ * (embed1 i pauliQ * embed1 j pauliQ) * (Ui * Uj)) * W' := by
        rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      rw [h1, hfactor, conj_embed1_pauliQ_by_gate hik, conj_embed1_pauliQ_by_gate hjk]
      have hexp :
          ((ci : ℂ) • embed1 i pauliQ + (si : ℂ) • (embed1 i pauliZ * embed1 k pauliP)) *
          ((cj : ℂ) • embed1 j pauliQ + (sj : ℂ) • (embed1 j pauliZ * embed1 k pauliP)) =
          ((ci * cj : ℝ) : ℂ) • (embed1 i pauliQ * embed1 j pauliQ) +
          ((si * sj : ℝ) : ℂ) • (embed1 i pauliZ * embed1 j pauliZ) +
          ((ci * sj : ℝ) : ℂ) • ((embed1 i pauliQ * embed1 j pauliZ) * embed1 k pauliP) +
          ((si * cj : ℝ) : ℂ) • ((embed1 i pauliZ * embed1 j pauliQ) * embed1 k pauliP) := by
        have ht4 : (embed1 i pauliZ * embed1 k pauliP) * (embed1 j pauliZ * embed1 k pauliP) =
            embed1 i pauliZ * embed1 j pauliZ := by
          calc (embed1 i pauliZ * embed1 k pauliP) * (embed1 j pauliZ * embed1 k pauliP)
              = embed1 i pauliZ * (embed1 k pauliP * embed1 j pauliZ) * embed1 k pauliP := by
                simp only [Matrix.mul_assoc]
            _ = embed1 i pauliZ * (embed1 j pauliZ * embed1 k pauliP) * embed1 k pauliP := by
                rw [commute_embed1 hjk.symm pauliP pauliZ]
            _ = embed1 i pauliZ * embed1 j pauliZ * (embed1 k pauliP * embed1 k pauliP) := by
                simp only [Matrix.mul_assoc]
            _ = embed1 i pauliZ * embed1 j pauliZ := by
                rw [← embed1_mul, pauliP_mul_self, embed1_one, mul_one]
        have ht3 : (embed1 i pauliZ * embed1 k pauliP) * embed1 j pauliQ =
            (embed1 i pauliZ * embed1 j pauliQ) * embed1 k pauliP := by
          rw [Matrix.mul_assoc, commute_embed1 hjk.symm pauliP pauliQ, ← Matrix.mul_assoc]
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, Complex.ofReal_mul,
          ht4, ht3, Matrix.mul_assoc]
        ext σ τ; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [hexp]
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
      have hlin : ∀ X Y Z T : Matrix (V → Fin 2) (V → Fin 2) ℂ,
          zeroExp (X + Y + Z + T) = zeroExp X + zeroExp Y + zeroExp Z + zeroExp T :=
            fun _ _ _ _ => rfl
      rw [hlin]
      simp only [Matrix.smul_apply, smul_eq_mul]
      change ((ci * cj : ℝ) : ℂ) * zeroExp (W'ᴴ * (embed1 i pauliQ * embed1 j pauliQ) * W') +
        ((si * sj : ℝ) : ℂ) * zeroExp (W'ᴴ * (embed1 i pauliZ * embed1 j pauliZ) * W') +
        ((ci * sj : ℝ) : ℂ) *
          zeroExp (W'ᴴ * ((embed1 i pauliQ * embed1 j pauliZ) * embed1 k pauliP) * W') +
        ((si * cj : ℝ) : ℂ) *
          zeroExp (W'ᴴ * ((embed1 i pauliZ * embed1 j pauliQ) * embed1 k pauliP) * W') = _
      rw [ha'_eq, hb'_eq, hkill pauliQ pauliZ, hkill pauliZ pauliQ]
      push_cast; ring
    have hci0 : 0 ≤ ci := (hcos k (mem_insert_self _ _)).1
    have hcj0 : 0 ≤ cj := (hcos k (mem_insert_self _ _)).2
    have hsi0 : 0 ≤ si := (hsin k (mem_insert_self _ _)).1
    have hsj0 : 0 ≤ sj := (hsin k (mem_insert_self _ _)).2
    have hprod_nonneg : 0 ≤ ∏ x ∈ C', Real.cos (2 * γ s(i, x)) * Real.cos (2 * γ s(j, x)) :=
      Finset.prod_nonneg fun x hx =>
        mul_nonneg (hcos x (mem_insert_of_mem hx)).1 (hcos x (mem_insert_of_mem hx)).2
    have ha'0 : 0 ≤ a' := hprod_nonneg.trans ha'_ge
    refine ⟨ci * cj * a' + si * sj * b', ci * cj * b' + si * sj * a', ?_, ?_, ?_, ?_⟩
    · simpa only [hWC_eq] using hZZ_step
    · simpa only [hWC_eq] using hQQ_step
    · rw [Finset.prod_insert hk]
      have h1 : ci * cj * (∏ x ∈ C', Real.cos (2 * γ s(i, x)) * Real.cos (2 * γ s(j, x))) ≤
          ci * cj * a' := mul_le_mul_of_nonneg_left ha'_ge (mul_nonneg hci0 hcj0)
      have h2 : 0 ≤ si * sj * b' := mul_nonneg (mul_nonneg hsi0 hsj0) hb'_ge
      linarith
    · exact add_nonneg (mul_nonneg (mul_nonneg hci0 hcj0) hb'_ge)
        (mul_nonneg (mul_nonneg hsi0 hsj0) ha'0)

/-- Peeling off edges incident to `i` (outside `j` and `C`) scales `⟨0| Wᴴ Z_i O W |0⟩` by
`∏_{k ∈ T} cos(2 γ_{ik})` whenever `W` and `O` do not touch `T`. -/
private theorem zeroExp_peel_star_Z {i : V} (T : Finset V) (hi : i ∉ T)
    (γ : Sym2 V → ℝ) (W O : Matrix (V → Fin 2) (V → Fin 2) ℂ)
    (hW_comm_T : ∀ k ∈ T, ∀ A, Commute W (embed1 k A))
    (hO_comm_T : ∀ k ∈ T, ∀ A, Commute O (embed1 k A))
    (hO_comm_i : ∀ A, Commute O (embed1 i A))
    (hW_comm_gate : ∀ k ∈ T, Commute W (eprEdgeGate i k (γ s(i, k)))) :
    zeroExp ((eprEdgeProd (T.image fun k => s(i, k)) γ * W)ᴴ * (embed1 i pauliZ * O) *
        (eprEdgeProd (T.image fun k => s(i, k)) γ * W)) =
      ((∏ k ∈ T, Real.cos (2 * γ s(i, k)) : ℝ) : ℂ) *
        zeroExp (Wᴴ * (embed1 i pauliZ * O) * W) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [eprEdgeProd_empty]
  | @insert k T' hk ih =>
    have hik : i ≠ k := fun h => hi (h ▸ mem_insert_self _ _)
    have hiT' : i ∉ T' := fun h => hi (mem_insert_of_mem h)
    have hnotimg : s(i, k) ∉ T'.image (fun x => s(i, x)) := by
      intro hmem
      obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp hmem
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, _⟩
      · exact hk (h ▸ hx)
      · exact hik h1
    have hprod : eprEdgeProd ((insert k T').image fun x => s(i, x)) γ =
        eprEdgeGate i k (γ s(i, k)) * eprEdgeProd (T'.image fun x => s(i, x)) γ := by
      rw [Finset.image_insert, eprEdgeProd_insert hnotimg, eprEdgeGateSym2_mk hik]
    set U_T' := eprEdgeProd (T'.image fun x => s(i, x)) γ
    set U_rest := U_T' * W
    set G_k := eprEdgeGate i k (γ s(i, k))
    have hU_rest_comm_k : ∀ A, Commute U_rest (embed1 k A) := fun A =>
      (commute_eprEdgeProd_embed1 (fun e he => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
        rw [Sym2.mem_iff, not_or]; exact ⟨hik.symm, fun h => hk (h ▸ hx)⟩) γ A).mul_left
        (hW_comm_T k (mem_insert_self _ _) A)
    have hU_rest_h_comm_k : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, A.IsHermitian →
        Commute U_restᴴ (embed1 k A) := fun A hA => by
      have := congrArg Matrix.conjTranspose (hU_rest_comm_k A).eq
      rw [conjTranspose_mul U_rest (embed1 k A), conjTranspose_mul (embed1 k A) U_rest,
        embed1_conjTranspose, hA.eq] at this
      exact this.symm
    have hGk_comm_O : Commute G_k O := by
      dsimp only [G_k]
      rw [eprEdgeGate_eq_cos_sin]
      exact ((Commute.one_left _).smul_left _).add_left
        ((((hO_comm_i pauliP).symm.mul_left
          (hO_comm_T k (mem_insert_self _ _) pauliP).symm)).smul_left _)
    have hGkh_comm_O : Commute G_kᴴ O := by
      rw [show G_kᴴ = eprEdgeGate i k (-γ s(i, k)) from eprEdgeGate_conjTranspose hik _,
        eprEdgeGate_eq_cos_sin]
      exact ((Commute.one_left _).smul_left _).add_left
        ((((hO_comm_i pauliP).symm.mul_left
          (hO_comm_T k (mem_insert_self _ _) pauliP).symm)).smul_left _)
    have hconj_Gk : G_kᴴ * (embed1 i pauliZ * O) * G_k =
        (Real.cos (2 * γ s(i, k)) : ℂ) • (embed1 i pauliZ * O) -
          (Real.sin (2 * γ s(i, k)) : ℂ) • (embed1 k pauliP * (embed1 i pauliQ * O)) := by
      calc G_kᴴ * (embed1 i pauliZ * O) * G_k
          = (G_kᴴ * embed1 i pauliZ * G_k) * O := by
            simp only [Matrix.mul_assoc]; rw [hGk_comm_O.symm.eq]
        _ = ((Real.cos (2 * γ s(i, k)) : ℂ) • embed1 i pauliZ -
              (Real.sin (2 * γ s(i, k)) : ℂ) • (embed1 i pauliQ * embed1 k pauliP)) * O := by
            rw [conj_embed1_pauliZ_by_gate hik]
        _ = (Real.cos (2 * γ s(i, k)) : ℂ) • (embed1 i pauliZ * O) -
              (Real.sin (2 * γ s(i, k)) : ℂ) • (embed1 k pauliP * (embed1 i pauliQ * O)) := by
            rw [sub_mul, smul_mul_assoc, smul_mul_assoc]
            congr 2
            rw [commute_embed1 hik pauliQ pauliP, Matrix.mul_assoc]
    have hstep : (G_k * U_rest)ᴴ * (embed1 i pauliZ * O) * (G_k * U_rest) =
        (Real.cos (2 * γ s(i, k)) : ℂ) • (U_restᴴ * (embed1 i pauliZ * O) * U_rest) -
        (Real.sin (2 * γ s(i,
          k)) : ℂ) • (embed1 k pauliP * (U_restᴴ * (embed1 i pauliQ * O) * U_rest)) := by
      calc (G_k * U_rest)ᴴ * (embed1 i pauliZ * O) * (G_k * U_rest)
          = U_restᴴ * (G_kᴴ * (embed1 i pauliZ * O) * G_k) * U_rest := by
            rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = (Real.cos (2 * γ s(i, k)) : ℂ) • (U_restᴴ * (embed1 i pauliZ * O) * U_rest) -
            (Real.sin (2 * γ s(i,
              k)) : ℂ) • (U_restᴴ * (embed1 k pauliP * (embed1 i pauliQ * O)) * U_rest) := by
            rw [hconj_Gk, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
              smul_mul_assoc]
        _ = _ := by
            congr 2
            rw [← Matrix.mul_assoc U_restᴴ (embed1 k pauliP),
              (hU_rest_h_comm_k pauliP isHermitian_pauliP).eq, Matrix.mul_assoc,
              Matrix.mul_assoc, ← Matrix.mul_assoc U_restᴴ]
    have hzero : zeroExp (embed1 k pauliP * (U_restᴴ * (embed1 i pauliQ * O) * U_rest)) = 0 := by
      refine zeroExp_embed1_pauliP_mul_eq_zero ?_
      exact ((hU_rest_h_comm_k pauliZ isHermitian_pauliZ).mul_left
        ((commute_embed1 hik pauliQ pauliZ).mul_left
          (hO_comm_T k (mem_insert_self _ _) pauliZ))).mul_left (hU_rest_comm_k pauliZ)
    have hprod' : eprEdgeProd ((insert k T').image fun x => s(i, x)) γ * W = G_k * U_rest := by
      rw [hprod, Matrix.mul_assoc]
    rw [hprod', hstep]
    have hsub :
        zeroExp ((Real.cos (2 * γ s(i, k)) : ℂ) • (U_restᴴ * (embed1 i pauliZ * O) * U_rest) -
          (Real.sin (2 * γ s(i, k)) : ℂ) •
            (embed1 k pauliP * (U_restᴴ * (embed1 i pauliQ * O) * U_rest))) =
        (Real.cos (2 * γ s(i, k)) : ℂ) * zeroExp (U_restᴴ * (embed1 i pauliZ * O) * U_rest) -
        (Real.sin (2 * γ s(i, k)) : ℂ) *
          zeroExp (embed1 k pauliP * (U_restᴴ * (embed1 i pauliQ * O) * U_rest)) := rfl
    rw [hsub, hzero, mul_zero, sub_zero]
    rw [ih hiT' (fun x hx => hW_comm_T x (mem_insert_of_mem hx))
      (fun x hx => hO_comm_T x (mem_insert_of_mem hx))
      (fun x hx => hW_comm_gate x (mem_insert_of_mem hx)),
      Finset.prod_insert hk, Complex.ofReal_mul]
    ring

/-- Exact expectation `⟨χ| P_i Q_j |χ⟩ = sin(2 γ_{ij}) B_{ij}` (`B_{ij} = eprFactorA G γ j i`). -/
private theorem epr_exp_PQ (G : SimpleGraph V) [DecidableRel G.Adj] (γ : Sym2 V → ℝ)
    {i j : V} (hij_adj : G.Adj i j) :
    ((embed1 i pauliP * embed1 j pauliQ) * Cslib.Quantum.pureState (eprCircuitKet G γ)).trace =
      ((Real.sin (2 * γ s(i, j)) * eprFactorA G γ j i : ℝ) : ℂ) := by
  classical
  have hij : i ≠ j := hij_adj.ne
  rw [trace_mul_pureState_eprCircuitKet]
  -- Split `G.edgeFinset` into `{s(i, j)}`, `E_j = {s(j, k) | k ∈ N(j)\{i}}`, and `E_far`
  let Tj : Finset V := (G.neighborFinset j).erase i
  let Ej : Finset (Sym2 V) := Tj.image fun k => s(j, k)
  let Efar : Finset (Sym2 V) := (G.edgeFinset.erase s(i, j)) \ Ej
  have he_mem : s(i, j) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hij_adj
  have hEj_sub : Ej ⊆ G.edgeFinset.erase s(i, j) := by
    intro e he
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hki, hk_adj⟩ := Finset.mem_erase.mp hk
    refine Finset.mem_erase.mpr
      ⟨?_, G.mem_edgeFinset.mpr ((G.mem_neighborFinset j k).mp hk_adj)⟩
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hij h1.symm
    · exact hki h2
  have hpart : G.edgeFinset = insert s(i, j) (Ej ∪ Efar) := by
    ext e
    by_cases h1 : e = s(i, j)
    · subst h1; simp [he_mem]
    · simp only [Finset.mem_insert, h1, false_or, Finset.mem_union, Efar, Finset.mem_sdiff,
        Finset.mem_erase]
      constructor
      · intro he; by_cases h2 : e ∈ Ej
        · exact Or.inl h2
        · exact Or.inr ⟨⟨h1, he⟩, h2⟩
      · rintro (h2 | ⟨⟨_, he⟩, _⟩)
        · exact (Finset.mem_erase.mp (hEj_sub h2)).2
        · exact he
  have hnot_ij : s(i, j) ∉ Ej ∪ Efar := by
    simp only [Finset.mem_union, Efar, Finset.mem_sdiff, Finset.mem_erase, not_or, not_and]
    exact ⟨fun h => (Finset.mem_erase.mp (hEj_sub h)).1 rfl, fun h _ => h.1 rfl⟩
  have hdisj : Disjoint Ej Efar := Finset.disjoint_sdiff
  have hU_eq : eprCircuitUnitary G γ =
      eprEdgeGate i j (γ s(i, j)) * (eprEdgeProd Ej γ * eprEdgeProd Efar γ) := by
    rw [eprCircuitUnitary_eq_edgeProd, hpart, eprEdgeProd_insert hnot_ij, eprEdgeGateSym2_mk hij,
      eprEdgeProd_union hdisj]
  set Uj := eprEdgeProd Ej γ
  set Ufar := eprEdgeProd Efar γ
  have hUfar_comm_j : ∀ A, Commute Ufar (embed1 j A) := fun A =>
    commute_eprEdgeProd_embed1 (fun e he => by
      obtain ⟨he1, he2⟩ := Finset.mem_sdiff.mp he
      obtain ⟨hne, heG⟩ := Finset.mem_erase.mp he1
      intro hj_mem
      obtain ⟨k, rfl⟩ := Sym2.mem_iff_exists.mp hj_mem
      have hadj : G.Adj j k := G.mem_edgeFinset.mp heG
      have hki : k ≠ i := fun h => hne (by rw [h, Sym2.eq_swap])
      exact he2 (Finset.mem_image.mpr ⟨k, Finset.mem_erase.mpr ⟨hki,
        (G.mem_neighborFinset j k).mpr hadj⟩, rfl⟩)) γ A
  have hUfar_comm_Pi : Commute Ufar (embed1 i pauliP) := by
    refine commute_eprEdgeProd_of_forall fun e _ => ?_
    induction e using Sym2.ind with
    | _ a b =>
      by_cases hab : a ≠ b
      · rw [eprEdgeGateSym2_mk hab, eprEdgeGate_eq_cos_sin]
        have h1 := (commute_embed1_pauliP a i).mul_left (commute_embed1_pauliP b i)
        exact ((Commute.one_left _).smul_left _).add_left (h1.smul_left _)
      · have heq : a = b := not_not.mp hab
        subst heq
        rw [eprEdgeGateSym2_diag]
        exact Commute.one_left _
  have hUj_comm_i : ∀ A, Commute Uj (embed1 i A) := fun A =>
    commute_eprEdgeProd_embed1 (fun e he => by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hki, _⟩ := Finset.mem_erase.mp hk
      rw [Sym2.mem_iff, not_or]; exact ⟨hij, hki.symm⟩) γ A
  have hUfar_unit : Ufar ∈ unitaryGroup (V → Fin 2) ℂ := eprEdgeProd_mem_unitaryGroup Efar γ
  have hconj1 :
      (eprCircuitUnitary G γ)ᴴ * (embed1 i pauliP * embed1 j pauliQ) * eprCircuitUnitary G γ =
      (Real.cos (2 * γ s(i, j)) : ℂ) • (embed1 i pauliP * (Ujᴴ * embed1 j pauliQ * Uj)) +
      (Real.sin (2 * γ s(i, j)) : ℂ) • (Ujᴴ * embed1 j pauliZ * Uj) := by
    rw [hU_eq, conjTranspose_mul, conjTranspose_mul]
    calc Ufarᴴ * Ujᴴ * (eprEdgeGate i j (γ s(i, j)))ᴴ * (embed1 i pauliP * embed1 j pauliQ) *
          (eprEdgeGate i j (γ s(i, j)) * (Uj * Ufar))
        = Ufarᴴ * (Ujᴴ * ((eprEdgeGate i j (γ s(i, j)))ᴴ *
            (embed1 i pauliP * embed1 j pauliQ) *
            eprEdgeGate i j (γ s(i, j))) * Uj) * Ufar := by simp only [Matrix.mul_assoc]
      _ = Ufarᴴ * (Ujᴴ * ((Real.cos (2 * γ s(i, j)) : ℂ) •
            (embed1 i pauliP * embed1 j pauliQ) +
            (Real.sin (2 * γ s(i, j)) : ℂ) • embed1 j pauliZ) * Uj) * Ufar := by
          rw [conj_PQ_by_gate hij]
      _ = (Real.cos (2 * γ s(i, j)) : ℂ) •
            (Ufarᴴ * (Ujᴴ * (embed1 i pauliP * embed1 j pauliQ) * Uj) * Ufar) +
          (Real.sin (2 * γ s(i, j)) : ℂ) •
            (Ufarᴴ * (Ujᴴ * embed1 j pauliZ * Uj) * Ufar) := by
          simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
      _ = _ := by
          have hUj_h_comm_Pi : Commute Ujᴴ (embed1 i pauliP) := by
            have := congrArg Matrix.conjTranspose (hUj_comm_i pauliP).eq
            rw [conjTranspose_mul, conjTranspose_mul, embed1_conjTranspose,
              isHermitian_pauliP.eq] at this
            exact this.symm
          have hcomm_Ufar_Uj : Commute Ufar Uj := commute_eprEdgeProd Efar Ej γ
          have hcomm_Ufar_Ujh : Commute Ufar Ujᴴ := by
            have h1 := (commute_eprEdgeProd Ej Efar γ).eq
            have h2 := congrArg Matrix.conjTranspose h1
            -- Use that `Ufar` and `Uj` are commuting unitaries: `Ufar * Ujᴴ = Ujᴴ * Ufar`
            have hUj_u := Matrix.mem_unitaryGroup_iff.mp (eprEdgeProd_mem_unitaryGroup Ej γ)
            have hUj_u' := Matrix.mem_unitaryGroup_iff'.mp (eprEdgeProd_mem_unitaryGroup Ej γ)
            simp only [star_eq_conjTranspose] at hUj_u hUj_u'
            calc Ufar * Ujᴴ = (Ujᴴ * Uj) * Ufar * Ujᴴ := by rw [hUj_u', one_mul]
              _ = Ujᴴ * (Uj * Ufar) * Ujᴴ := by simp only [Matrix.mul_assoc]
              _ = Ujᴴ * (Ufar * Uj) * Ujᴴ := by rw [h1]
              _ = Ujᴴ * Ufar * (Uj * Ujᴴ) := by simp only [Matrix.mul_assoc]
              _ = Ujᴴ * Ufar := by rw [hUj_u, mul_one]
          have hterm1 : Ufarᴴ * (Ujᴴ * (embed1 i pauliP * embed1 j pauliQ) * Uj) * Ufar =
              embed1 i pauliP * (Ujᴴ * embed1 j pauliQ * Uj) := by
            have hpull : Ujᴴ * (embed1 i pauliP * embed1 j pauliQ) * Uj =
                embed1 i pauliP * (Ujᴴ * embed1 j pauliQ * Uj) := by
              rw [← Matrix.mul_assoc Ujᴴ (embed1 i pauliP), hUj_h_comm_Pi.eq,
                Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Ujᴴ]
            rw [hpull]
            exact conj_of_commute hUfar_unit
              (hUfar_comm_Pi.mul_right
                ((hcomm_Ufar_Ujh.mul_right (hUfar_comm_j pauliQ)).mul_right hcomm_Ufar_Uj))
          have hterm2 :
              Ufarᴴ * (Ujᴴ * embed1 j pauliZ * Uj) * Ufar = Ujᴴ * embed1 j pauliZ * Uj :=
            conj_of_commute hUfar_unit
              ((hcomm_Ufar_Ujh.mul_right (hUfar_comm_j pauliZ)).mul_right hcomm_Ufar_Uj)
          rw [hterm1, hterm2]
  change zeroExp ((eprCircuitUnitary G γ)ᴴ * (embed1 i pauliP * embed1 j pauliQ) *
    eprCircuitUnitary G γ) = _
  rw [hconj1]
  have hadd :
      zeroExp ((Real.cos (2 * γ s(i, j)) : ℂ) •
        (embed1 i pauliP * (Ujᴴ * embed1 j pauliQ * Uj)) +
        (Real.sin (2 * γ s(i, j)) : ℂ) • (Ujᴴ * embed1 j pauliZ * Uj)) =
      (Real.cos (2 * γ s(i, j)) : ℂ) *
        zeroExp (embed1 i pauliP * (Ujᴴ * embed1 j pauliQ * Uj)) +
      (Real.sin (2 * γ s(i, j)) : ℂ) * zeroExp (Ujᴴ * embed1 j pauliZ * Uj) := rfl
  rw [hadd]
  have hzero1 : zeroExp (embed1 i pauliP * (Ujᴴ * embed1 j pauliQ * Uj)) = 0 := by
    refine zeroExp_embed1_pauliP_mul_eq_zero ?_
    have hUj_h_Z : Commute Ujᴴ (embed1 i pauliZ) := by
      have := congrArg Matrix.conjTranspose (hUj_comm_i pauliZ).eq
      rw [conjTranspose_mul, conjTranspose_mul, embed1_conjTranspose,
        isHermitian_pauliZ.eq] at this
      exact this.symm
    exact (hUj_h_Z.mul_left (commute_embed1 hij.symm pauliQ pauliZ)).mul_left (hUj_comm_i pauliZ)
  have hj_not_Tj : j ∉ Tj :=
    fun h => G.loopless.irrefl j ((G.mem_neighborFinset j j).mp (Finset.mem_erase.mp h).2)
  have hZ := zeroExp_star_Z j Tj hj_not_Tj γ
  rw [hzero1, mul_zero, zero_add]
  change (Real.sin (2 * γ s(i, j)) : ℂ) * zeroExp (Ujᴴ * embed1 j pauliZ * Uj) = _
  rw [hZ]
  simp only [eprFactorA_eq_prod, Tj, Complex.ofReal_mul]

/-- Lower bound `Re ⟨χ| Z_i Z_j |χ⟩ ≥ A_{ij} B_{ij}` when `cos(2 γ_e), sin(2 γ_e) ≥ 0`. -/
private theorem epr_exp_ZZ_ge (G : SimpleGraph V) [DecidableRel G.Adj] (γ : Sym2 V → ℝ)
    (hγ : ∀ e ∈ G.edgeFinset, 0 ≤ Real.cos (2 * γ e) ∧ 0 ≤ Real.sin (2 * γ e))
    {i j : V} (hij_adj : G.Adj i j) :
    eprFactorA G γ i j * eprFactorA G γ j i ≤
      (((embed1 i pauliZ * embed1 j pauliZ) *
        Cslib.Quantum.pureState (eprCircuitKet G γ)).trace).re := by
  classical
  have hij : i ≠ j := hij_adj.ne
  rw [trace_mul_pureState_eprCircuitKet]
  -- Partition `N(i)\{j}` and `N(j)\{i}` into `C = N(i) ∩ N(j)`, `Ti = (N(i)\{j}) \ C`, `Tj =
  -- (N(j)\{i}) \ C`
  let C : Finset V := G.neighborFinset i ∩ G.neighborFinset j
  let Ti : Finset V := ((G.neighborFinset i).erase j) \ C
  let Tj : Finset V := ((G.neighborFinset j).erase i) \ C
  have hiC : i ∉ C :=
    fun h => G.loopless.irrefl i ((G.mem_neighborFinset i i).mp (Finset.mem_inter.mp h).1)
  have hjC : j ∉ C :=
    fun h => G.loopless.irrefl j ((G.mem_neighborFinset j j).mp (Finset.mem_inter.mp h).2)
  have hiTi : i ∉ Ti := fun h =>
    G.loopless.irrefl i
      ((G.mem_neighborFinset i i).mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).2)
  have hjTi : j ∉ Ti := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
  have hiTj : i ∉ Tj := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
  have hjTj : j ∉ Tj := fun h =>
    G.loopless.irrefl j
      ((G.mem_neighborFinset j j).mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).2)
  let Ei : Finset (Sym2 V) := Ti.image fun k => s(i, k)
  let Ej : Finset (Sym2 V) := Tj.image fun k => s(j, k)
  let EC : Finset (Sym2 V) := (C.image fun k => s(i, k)) ∪ (C.image fun k => s(j, k))
  let Efar : Finset (Sym2 V) := G.edgeFinset \ (Ei ∪ Ej ∪ EC)
  have hEi_sub : Ei ⊆ G.edgeFinset := fun e he => by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp he
    exact G.mem_edgeFinset.mpr
      ((G.mem_neighborFinset i k).mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp hk).1).2)
  have hEj_sub : Ej ⊆ G.edgeFinset := fun e he => by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp he
    exact G.mem_edgeFinset.mpr
      ((G.mem_neighborFinset j k).mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp hk).1).2)
  have hEC_sub : EC ⊆ G.edgeFinset := fun e he => by
    rcases Finset.mem_union.mp he with h1 | h2
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h1
      exact G.mem_edgeFinset.mpr ((G.mem_neighborFinset i k).mp (Finset.mem_inter.mp hk).1)
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h2
      exact G.mem_edgeFinset.mpr ((G.mem_neighborFinset j k).mp (Finset.mem_inter.mp hk).2)
  have hdisj_ij : Disjoint Ei Ej := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨k1, hk1, rfl⟩ := Finset.mem_image.mp he1
    obtain ⟨k2, hk2, heq⟩ := Finset.mem_image.mp he2
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hij h1.symm
    · exact hjTi (h1 ▸ hk1)
  have hdisj_iC : Disjoint Ei EC := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨k1, hk1, rfl⟩ := Finset.mem_image.mp he1
    rcases Finset.mem_union.mp he2 with h1 | h2
    · obtain ⟨k2, hk2, heq⟩ := Finset.mem_image.mp h1
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h2⟩
      · exact (Finset.mem_sdiff.mp hk1).2 (h ▸ hk2)
      · exact hiC (h2 ▸ hk2)
    · obtain ⟨k2, hk2, heq⟩ := Finset.mem_image.mp h2
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hij h1.symm
      · exact hjTi (h1 ▸ hk1)
  have hdisj_jC : Disjoint Ej EC := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨k1, hk1, rfl⟩ := Finset.mem_image.mp he1
    rcases Finset.mem_union.mp he2 with h1 | h2
    · obtain ⟨k2, hk2, heq⟩ := Finset.mem_image.mp h1
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hij h1
      · exact hiTj (h1 ▸ hk1)
    · obtain ⟨k2, hk2, heq⟩ := Finset.mem_image.mp h2
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h2⟩
      · exact (Finset.mem_sdiff.mp hk1).2 (h ▸ hk2)
      · exact hjC (h2 ▸ hk2)
  have hG_eq : G.edgeFinset = Ei ∪ (Ej ∪ (EC ∪ Efar)) := by
    ext e
    simp only [Efar, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · intro he
      by_cases h1 : e ∈ Ei ∪ Ej ∪ EC
      · simp only [Finset.mem_union] at h1; tauto
      · exact Or.inr (Or.inr (Or.inr ⟨he, by simpa only [Finset.mem_union] using h1⟩))
    · rintro (h | h | h | ⟨h, _⟩)
      · exact hEi_sub h
      · exact hEj_sub h
      · exact hEC_sub h
      · exact h
  have hU_eq : eprCircuitUnitary G γ =
      eprEdgeProd Ei γ * (eprEdgeProd Ej γ * (eprEdgeProd EC γ * eprEdgeProd Efar γ)) := by
    rw [eprCircuitUnitary_eq_edgeProd, hG_eq, eprEdgeProd_union (Finset.disjoint_union_right.mpr
        ⟨hdisj_ij, Finset.disjoint_union_right.mpr ⟨hdisj_iC,
          Finset.disjoint_left.mpr fun e he1 he2 =>
            (Finset.mem_sdiff.mp he2).2 (by simp [he1])⟩⟩),
      eprEdgeProd_union (Finset.disjoint_union_right.mpr
        ⟨hdisj_jC, Finset.disjoint_left.mpr fun e he1 he2 =>
          (Finset.mem_sdiff.mp he2).2 (by simp [he1])⟩),
      eprEdgeProd_union (Finset.disjoint_left.mpr fun e he1 he2 =>
        (Finset.mem_sdiff.mp he2).2 (by simp [he1]))]
  -- Every edge in `Efar` is either `s(i, j)` or disjoint from `{i, j}`, so commutes with `Z_i Z_j`
  have hEfar_comm : Commute (eprEdgeProd Efar γ) (embed1 i pauliZ * embed1 j pauliZ) := by
    refine commute_eprEdgeProd_of_forall fun e he => ?_
    obtain ⟨heG, henot⟩ := Finset.mem_sdiff.mp he
    by_cases hij_e : e = s(i, j)
    · subst hij_e
      rw [eprEdgeGateSym2_mk hij]
      exact commute_gate_ZZ hij (γ s(i, j))
    · have hi_not : i ∉ e := by
        intro him
        obtain ⟨k, rfl⟩ := Sym2.mem_iff_exists.mp him
        have hki : k ∈ G.neighborFinset i :=
          (G.mem_neighborFinset i k).mpr (G.mem_edgeFinset.mp heG)
        have hkj : k ≠ j := fun h => hij_e (by rw [h])
        by_cases hkC : k ∈ C
        · exact henot (by simp [EC, Finset.mem_image.mpr ⟨k, hkC, rfl⟩])
        · exact henot (by simp [Ei, Ti, Finset.mem_image.mpr ⟨k,
          Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hkj, hki⟩, hkC⟩, rfl⟩])
      have hj_not : j ∉ e := by
        intro hjm
        obtain ⟨k, rfl⟩ := Sym2.mem_iff_exists.mp hjm
        have hkj : k ∈ G.neighborFinset j :=
          (G.mem_neighborFinset j k).mpr (G.mem_edgeFinset.mp heG)
        have hki : k ≠ i := fun h => hij_e (by rw [h, Sym2.eq_swap])
        by_cases hkC : k ∈ C
        · exact henot (by simp [EC, Finset.mem_image.mpr ⟨k, hkC, rfl⟩])
        · exact henot (by simp [Ej, Tj, Finset.mem_image.mpr ⟨k,
          Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hki, hkj⟩, hkC⟩, rfl⟩])
      exact (commute_eprEdgeGateSym2_embed1 hi_not (γ e) pauliZ).mul_right
        (commute_eprEdgeGateSym2_embed1 hj_not (γ e) pauliZ)
  -- Eliminate `Ufar` first (since `Ufar` commutes with `Ui, Uj, UC` and with `Z_i Z_j`)
  set U3 := eprEdgeProd Ei γ * (eprEdgeProd Ej γ * eprEdgeProd EC γ)
  have hU_comm_far : Commute U3 (eprEdgeProd Efar γ) :=
    (commute_eprEdgeProd Ei Efar γ).mul_left
      ((commute_eprEdgeProd Ej Efar γ).mul_left (commute_eprEdgeProd EC Efar γ))
  have helim_far : (eprCircuitUnitary G γ)ᴴ * (embed1 i pauliZ * embed1 j pauliZ) *
      eprCircuitUnitary G γ = U3ᴴ * (embed1 i pauliZ * embed1 j pauliZ) * U3 := by
    rw [hU_eq]
    have hassoc :
        eprEdgeProd Ei γ * (eprEdgeProd Ej γ * (eprEdgeProd EC γ * eprEdgeProd Efar γ)) =
        eprEdgeProd Efar γ * U3 := by
      rw [← hU_comm_far.eq]; simp only [U3, Matrix.mul_assoc]
    rw [hassoc, conjTranspose_mul]
    calc U3ᴴ * (eprEdgeProd Efar γ)ᴴ * (embed1 i pauliZ * embed1 j pauliZ) *
          (eprEdgeProd Efar γ * U3)
        = U3ᴴ * ((eprEdgeProd Efar γ)ᴴ * (embed1 i pauliZ * embed1 j pauliZ) *
            eprEdgeProd Efar γ) * U3 := by simp only [Matrix.mul_assoc]
      _ = U3ᴴ * (embed1 i pauliZ * embed1 j pauliZ) * U3 := by
          rw [conj_of_commute (eprEdgeProd_mem_unitaryGroup Efar γ) hEfar_comm]
  change eprFactorA G γ i j * eprFactorA G γ j i ≤
    (zeroExp ((eprCircuitUnitary G γ)ᴴ * (embed1 i pauliZ * embed1 j pauliZ) *
      eprCircuitUnitary G γ)).re
  rw [helim_far]
  -- Peel `Ti` then `Tj`
  have hpeel_i : zeroExp (U3ᴴ * (embed1 i pauliZ * embed1 j pauliZ) * U3) =
      ((∏ k ∈ Ti, Real.cos (2 * γ s(i, k)) : ℝ) : ℂ) *
        zeroExp ((eprEdgeProd Ej γ * eprEdgeProd EC γ)ᴴ * (embed1 i pauliZ * embed1 j pauliZ) *
          (eprEdgeProd Ej γ * eprEdgeProd EC γ)) := by
    refine zeroExp_peel_star_Z Ti hiTi γ (eprEdgeProd Ej γ * eprEdgeProd EC γ) (embed1 j pauliZ)
      (fun k hk A => ?_) (fun k hk A => ?_) (fun A => commute_embed1 hij.symm pauliZ A)
      (fun k hk => ?_)
    · have hk_not_Ej : ∀ e ∈ Ej, k ∉ e := fun e he => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
        rw [Sym2.mem_iff, not_or]
        exact ⟨fun h => hjTi (h ▸ hk), fun h => by
          have hkNj : k ∈ G.neighborFinset j :=
            h ▸ (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx).1).2
          have hkNi : k ∈ G.neighborFinset i := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hk).1).2
          exact (Finset.mem_sdiff.mp hk).2 (Finset.mem_inter.mpr ⟨hkNi, hkNj⟩)⟩
      have hk_not_EC : ∀ e ∈ EC, k ∉ e := fun e he => by
        rcases Finset.mem_union.mp he with h1 | h2
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1
          rw [Sym2.mem_iff, not_or]; exact ⟨fun h => hiTi (h ▸ hk),
            fun h => (Finset.mem_sdiff.mp hk).2 (h ▸ hx)⟩
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h2
          rw [Sym2.mem_iff, not_or]; exact ⟨fun h => hjTi (h ▸ hk),
            fun h => (Finset.mem_sdiff.mp hk).2 (h ▸ hx)⟩
      exact (commute_eprEdgeProd_embed1 hk_not_Ej γ A).mul_left
        (commute_eprEdgeProd_embed1 hk_not_EC γ A)
    · exact commute_embed1 (fun h : j = k => hjTi (h ▸ hk)) pauliZ A
    · have hik : i ≠ k := fun h => hiTi (h ▸ hk)
      have hc1 : Commute (eprEdgeProd Ej γ) (eprEdgeGate i k (γ s(i, k))) := by
        refine commute_eprEdgeProd_of_forall fun e _ => ?_
        simpa [eprEdgeGateSym2_mk hik] using commute_eprEdgeGateSym2 e s(i, k) (γ e) (γ s(i, k))
      have hc2 : Commute (eprEdgeProd EC γ) (eprEdgeGate i k (γ s(i, k))) := by
        refine commute_eprEdgeProd_of_forall fun e _ => ?_
        simpa [eprEdgeGateSym2_mk hik] using commute_eprEdgeGateSym2 e s(i, k) (γ e) (γ s(i, k))
      exact hc1.mul_left hc2
  have hpeel_j : zeroExp ((eprEdgeProd Ej γ * eprEdgeProd EC γ)ᴴ *
        (embed1 i pauliZ * embed1 j pauliZ) * (eprEdgeProd Ej γ * eprEdgeProd EC γ)) =
      ((∏ k ∈ Tj, Real.cos (2 * γ s(j, k)) : ℝ) : ℂ) *
        zeroExp ((eprEdgeProd EC γ)ᴴ * (embed1 i pauliZ * embed1 j pauliZ) *
          eprEdgeProd EC γ) := by
    rw [commute_embed1 hij pauliZ pauliZ]
    refine zeroExp_peel_star_Z Tj hjTj γ (eprEdgeProd EC γ) (embed1 i pauliZ)
      (fun k hk A => commute_eprEdgeProd_embed1 (fun e he => by
        rcases Finset.mem_union.mp he with h1 | h2
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1
          rw [Sym2.mem_iff, not_or]; exact ⟨fun h => hiTj (h ▸ hk),
            fun h => (Finset.mem_sdiff.mp hk).2 (h ▸ hx)⟩
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h2
          rw [Sym2.mem_iff, not_or]; exact ⟨fun h => hjTj (h ▸ hk),
            fun h => (Finset.mem_sdiff.mp hk).2 (h ▸ hx)⟩) γ A)
      (fun k hk A => commute_embed1 (fun h : i = k => hiTj (h ▸ hk)) pauliZ A)
      (fun A => commute_embed1 hij pauliZ A)
      (fun k hk => by
        have hjk : j ≠ k := fun h => hjTj (h ▸ hk)
        refine commute_eprEdgeProd_of_forall fun e _ => ?_
        simpa [eprEdgeGateSym2_mk hjk] using commute_eprEdgeGateSym2 e s(j, k) (γ e) (γ s(j, k)))
  obtain ⟨a, _, ha_eq, _, ha_ge, _⟩ := zeroExp_common_ZZ_QQ hij C hiC hjC γ
    (fun k hk =>
      ⟨(hγ _ (G.mem_edgeFinset.mpr
        ((G.mem_neighborFinset i k).mp (Finset.mem_inter.mp hk).1))).1,
       (hγ _ (G.mem_edgeFinset.mpr
        ((G.mem_neighborFinset j k).mp (Finset.mem_inter.mp hk).2))).1⟩)
    (fun k hk =>
      ⟨(hγ _ (G.mem_edgeFinset.mpr
        ((G.mem_neighborFinset i k).mp (Finset.mem_inter.mp hk).1))).2,
       (hγ _ (G.mem_edgeFinset.mpr
        ((G.mem_neighborFinset j k).mp (Finset.mem_inter.mp hk).2))).2⟩)
  rw [hpeel_i, hpeel_j, ha_eq]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hTi_nn : 0 ≤ ∏ k ∈ Ti, Real.cos (2 * γ s(i, k)) := Finset.prod_nonneg fun k hk =>
    (hγ _ (G.mem_edgeFinset.mpr
      ((G.mem_neighborFinset i k).mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp hk).1).2))).1
  have hTj_nn : 0 ≤ ∏ k ∈ Tj, Real.cos (2 * γ s(j, k)) := Finset.prod_nonneg fun k hk =>
    (hγ _ (G.mem_edgeFinset.mpr
      ((G.mem_neighborFinset j k).mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp hk).1).2))).1
  have hprod_A : eprFactorA G γ i j =
      (∏ k ∈ Ti, Real.cos (2 * γ s(i, k))) * (∏ k ∈ C, Real.cos (2 * γ s(i, k))) := by
    rw [eprFactorA_eq_prod]
    have hsub : C ⊆ (G.neighborFinset i).erase j := fun k hk =>
      Finset.mem_erase.mpr ⟨fun h => hjC (h ▸ hk), (Finset.mem_inter.mp hk).1⟩
    rw [← Finset.prod_sdiff hsub]
  have hprod_B : eprFactorA G γ j i =
      (∏ k ∈ Tj, Real.cos (2 * γ s(j, k))) * (∏ k ∈ C, Real.cos (2 * γ s(j, k))) := by
    rw [eprFactorA_eq_prod]
    have hsub : C ⊆ (G.neighborFinset j).erase i := fun k hk =>
      Finset.mem_erase.mpr ⟨fun h => hiC (h ▸ hk), (Finset.mem_inter.mp hk).2⟩
    rw [← Finset.prod_sdiff hsub]
  rw [hprod_A, hprod_B]
  calc ((∏ k ∈ Ti, Real.cos (2 * γ s(i, k))) * (∏ k ∈ C, Real.cos (2 * γ s(i, k)))) *
        ((∏ k ∈ Tj, Real.cos (2 * γ s(j, k))) * (∏ k ∈ C, Real.cos (2 * γ s(j, k))))
      = (∏ k ∈ Ti, Real.cos (2 * γ s(i, k))) * ((∏ k ∈ Tj, Real.cos (2 * γ s(j, k))) *
          (∏ k ∈ C, Real.cos (2 * γ s(i, k)) * Real.cos (2 * γ s(j, k)))) := by
        rw [Finset.prod_mul_distrib]; ring
    _ ≤ (∏ k ∈ Ti, Real.cos (2 * γ s(i, k))) * ((∏ k ∈ Tj, Real.cos (2 * γ s(j, k))) * a) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha_ge hTj_nn) hTi_nn

/-- **King (2023) Lemma 9** (`eq:epr_single_edge_energy`, for `h^{EPR}_{ij}`):
for any graph `G`, angle assignment `γ` with `cos(2 γ_e), sin(2 γ_e) ≥ 0` on edges, and edge
`G.Adj i j`, the energy of `|χ⟩ = ∏_e exp(i γ_e P_u P_v) |0⟩^{⊗ n}` on `h^{EPR}_{ij}` satisfies
`Re ⟨χ| h^{EPR}_{ij} |χ⟩ ≥ (1 / 2) (1 + A_{ij} B_{ij} + sin(2 γ_{ij}) (A_{ij} + B_{ij}))`. -/
theorem king_lemma9_epr (G : SimpleGraph V) [DecidableRel G.Adj] (γ : Sym2 V → ℝ)
    (hγ : ∀ e ∈ G.edgeFinset, 0 ≤ Real.cos (2 * γ e) ∧ 0 ≤ Real.sin (2 * γ e))
    {i j : V} (hij_adj : G.Adj i j) :
    (1 / 2 : ℝ) * (1 + eprFactorA G γ i j * eprFactorA G γ j i +
        Real.sin (2 * γ s(i, j)) * (eprFactorA G γ i j + eprFactorA G γ j i)) ≤
      ((embedEPR s(i, j) (Sym2.mk_isDiag_iff.not.mpr hij_adj.ne) *
        Cslib.Quantum.pureState (eprCircuitKet G γ)).trace).re := by
  have hij : i ≠ j := hij_adj.ne
  rw [embedEPR_mk hij, embed2_hEPR_eq_PQ hij]
  set ρ := Cslib.Quantum.pureState (eprCircuitKet G γ)
  have hρ_tr : ρ.trace = 1 :=
    (Cslib.Quantum.isDensityMatrix_pureState (norm_eprCircuitKet G γ)).trace_eq_one
  have hPQ : ((embed1 i pauliP * embed1 j pauliQ) * ρ).trace =
      ((Real.sin (2 * γ s(i, j)) * eprFactorA G γ j i : ℝ) : ℂ) := epr_exp_PQ G γ hij_adj
  have hQP : ((embed1 i pauliQ * embed1 j pauliP) * ρ).trace =
      ((Real.sin (2 * γ s(i, j)) * eprFactorA G γ i j : ℝ) : ℂ) := by
    rw [commute_embed1 hij pauliQ pauliP]
    simpa only [Sym2.eq_swap] using epr_exp_PQ G γ hij_adj.symm
  have hZZ := epr_exp_ZZ_ge G γ hγ hij_adj
  have hexp : ((((2 : ℂ)⁻¹ • ((1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) +
      embed1 i pauliZ * embed1 j pauliZ +
      embed1 i pauliP * embed1 j pauliQ +
      embed1 i pauliQ * embed1 j pauliP)) * ρ).trace).re =
      (1 / 2 : ℝ) * (1 + (((embed1 i pauliZ * embed1 j pauliZ) * ρ).trace).re +
        Real.sin (2 * γ s(i, j)) * (eprFactorA G γ i j + eprFactorA G γ j i)) := by
    rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
    simp only [add_mul, one_mul, Matrix.trace_add, hρ_tr, hPQ, hQP]
    rw [Complex.mul_re]
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.inv_re,
      Complex.re_ofNat, Complex.normSq_ofNat]
    norm_num
    ring
  rw [hexp]
  linarith

/-- **Counterexample to the literal `h^{QMC}_{ij}` typo in §4.1 (`eq:epr_single_edge_energy`)**:
on `K_2` (`⊤ : SimpleGraph (Fin 2)`) with `γ = π / 8` (`cos(2γ) = sin(2γ) = √2 / 2 ≥ 0`),
`⟨χ| h^{QMC}_{01} |χ⟩ = 0`, strictly violating the lower bound `1 + √2 / 2 > 0`. -/
theorem counterexample_king_lemma9_qmc_typo :
    let G : SimpleGraph (Fin 2) := ⊤
    let γ : Sym2 (Fin 2) → ℝ := fun _ => Real.pi / 8
    (∀ e ∈ G.edgeFinset, 0 ≤ Real.cos (2 * γ e) ∧ 0 ≤ Real.sin (2 * γ e)) ∧
    ((embedQMC s((0 : Fin 2), 1) (Sym2.mk_isDiag_iff.not.mpr (by decide)) *
      Cslib.Quantum.pureState (eprCircuitKet G γ)).trace).re = 0 ∧
    (0 : ℝ) < (1 / 2 : ℝ) * (1 + eprFactorA G γ 0 1 * eprFactorA G γ 1 0 +
      Real.sin (2 * γ s(0, 1)) * (eprFactorA G γ 0 1 + eprFactorA G γ 1 0)) := by
  intro G γ
  have h2γ : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
  refine ⟨fun e _ => ?_, ?_, ?_⟩
  · simp only [γ, h2γ, Real.cos_pi_div_four, Real.sin_pi_div_four]
    exact ⟨by positivity, by positivity⟩
  · rw [embedQMC_mk (by decide : (0 : Fin 2) ≠ 1), trace_mul_pureState_eprCircuitKet]
    have hE : G.edgeFinset = {s((0 : Fin 2), 1)} := by decide
    have hU : eprCircuitUnitary G γ = eprEdgeGate (0 : Fin 2) 1 (Real.pi / 8) := by
      simp [eprCircuitUnitary_eq_edgeProd, eprEdgeProd_eq_noncommProd, hE, γ,
        eprEdgeGateSym2_mk (by decide : (0 : Fin 2) ≠ 1)]
    have hcomm_QMC : Commute (eprEdgeGate (0 : Fin 2) 1 (Real.pi / 8))
        (embed2 (by decide : (0 : Fin 2) ≠ 1) hQMC) := by
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      rw [embed2_hQMC_eq_PQ h01]
      have hZZ := commute_gate_ZZ h01 (Real.pi / 8)
      have hPP : Commute (eprEdgeGate (0 : Fin 2) 1 (Real.pi / 8))
          (embed1 0 pauliP * embed1 1 pauliP) := by
        rw [eprEdgeGate_eq_cos_sin]
        exact ((Commute.one_left _).smul_left _).add_left ((Commute.refl _).smul_left _)
      have hQQ : Commute (eprEdgeGate (0 : Fin 2) 1 (Real.pi / 8))
          (embed1 (0 : Fin 2) pauliQ * embed1 1 pauliQ) := by
        rw [eprEdgeGate_eq_cos_sin]
        let v0 : Fin 2 := 0
        let v1 : Fin 2 := 1
        have h1 : Commute (embed1 v0 pauliP * embed1 v1 pauliP)
            (embed1 v0 pauliQ * embed1 v1 pauliQ) := by
          rw [Commute, SemiconjBy]
          calc (embed1 v0 pauliP * embed1 v1 pauliP) * (embed1 v0 pauliQ * embed1 v1 pauliQ)
              = (embed1 v0 pauliP * embed1 v0 pauliQ) * (embed1 v1 pauliP * embed1 v1 pauliQ) := by
                rw [Matrix.mul_assoc, ← Matrix.mul_assoc (embed1 v1 pauliP),
                  commute_embed1 h01.symm pauliP pauliQ, Matrix.mul_assoc, ← Matrix.mul_assoc]
            _ = (embed1 v0 pauliQ * embed1 v0 pauliP) * (embed1 v1 pauliQ * embed1 v1 pauliP) := by
                rw [← embed1_mul, ← embed1_mul, ← embed1_mul, ← embed1_mul,
                  pauliP_mul_pauliQ, pauliQ_mul_pauliP]
                simp only [embed1_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
                congr 1; ring
            _ = (embed1 v0 pauliQ * embed1 v1 pauliQ) * (embed1 v0 pauliP * embed1 v1 pauliP) := by
                rw [Matrix.mul_assoc, ← Matrix.mul_assoc (embed1 v0 pauliP),
                  commute_embed1 h01 pauliP pauliQ, Matrix.mul_assoc, ← Matrix.mul_assoc]
        exact ((Commute.one_left _).smul_left _).add_left (h1.smul_left _)
      exact ((((Commute.one_right _).sub_right hZZ).sub_right hPP).sub_right hQQ).smul_right _
    rw [hU, conj_of_commute (eprEdgeGate_mem_unitaryGroup (by decide) _) hcomm_QMC]
    simp [embed2_entry, hQMC_eq_pauli_kronecker, pauliX_eq_tauCeti, pauliY_eq_tauCeti,
      pauliZ_eq_tauCeti, TauCeti.pauli_apply]
  · have hA01 : eprFactorA G γ 0 1 = 1 := by
      have hempty : (G.neighborFinset (0 : Fin 2)).erase 1 = ∅ := by decide
      simp [eprFactorA_eq_prod, hempty]
    have hA10 : eprFactorA G γ 1 0 = 1 := by
      have hempty : (G.neighborFinset (1 : Fin 2)).erase 0 = ∅ := by decide
      simp [eprFactorA_eq_prod, hempty]
    rw [hA01, hA10]
    simp only [γ, h2γ, Real.sin_pi_div_four]
    positivity

end KingLemma9

/-! ### Section 4: Algorithm 1 (`alg:matching_algo_epr`), Theorem 1, and `K_2` Tightness -/

section Algorithm1

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The optimal angle parameter `θ = (ln φ) / 2` in Algorithm 1 (`eq:epr_frac_specialtheta`). -/
noncomputable def eprTheta : ℝ := Real.log Real.goldenRatio / 2

/-- The angle assignment `γ_{uv} = (1 / 2) arccos(exp(-θ m_{uv}))` in Algorithm 1
(`eq:epr_frac_match_gamma_assignment`). -/
noncomputable def eprFracMatchingAngle (m : Sym2 V → ℝ) (e : Sym2 V) : ℝ :=
  Real.arccos (Real.exp (-eprTheta * m e)) / 2

/-- `eprTheta > 0`. -/
theorem eprTheta_pos : 0 < eprTheta := by
  unfold eprTheta
  have h1 : (1 : ℝ) < Real.goldenRatio := by
    have : (1 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    rw [Real.goldenRatio]; linarith
  exact div_pos (Real.log_pos h1) (by norm_num)

omit [Fintype V] [DecidableEq V] in
/-- For `m e ≥ 0`, `cos(2 γ_e) = exp(-θ m_e)` and `sin(2 γ_e) = √(1 - exp(-2 θ m_e))`. -/
theorem cos_sin_two_eprFracMatchingAngle {m : Sym2 V → ℝ} {e : Sym2 V} (hm : 0 ≤ m e) :
    Real.cos (2 * eprFracMatchingAngle m e) = Real.exp (-eprTheta * m e) ∧
    Real.sin (2 * eprFracMatchingAngle m e) = Real.sqrt (1 - Real.exp (-2 * eprTheta * m e)) := by
  have hle1 : Real.exp (-eprTheta * m e) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [eprTheta_pos]
  have hge0 : 0 ≤ Real.exp (-eprTheta * m e) := (Real.exp_pos _).le
  have h2g : 2 * eprFracMatchingAngle m e = Real.arccos (Real.exp (-eprTheta * m e)) := by
    unfold eprFracMatchingAngle; ring
  rw [h2g, Real.cos_arccos (by linarith) hle1, Real.sin_arccos]
  refine ⟨rfl, ?_⟩
  congr 2
  rw [← Real.exp_nat_mul]
  congr 1; push_cast; ring

/-- Single-edge energy lower bound (`eq:epr_fm_algo_energy`) for Algorithm 1 on any fractional
matching `m`. -/
theorem epr_algo1_edge_energy (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : Sym2 V → ℝ} (hm : IsFractionalMatching G m) {i j : V} (hij : G.Adj i j) :
    eprEdgeEnergy eprTheta (m s(i, j)) ≤
      ((embedEPR s(i, j) (Sym2.mk_isDiag_iff.not.mpr hij.ne) *
        Cslib.Quantum.pureState (eprCircuitKet G (eprFracMatchingAngle m))).trace).re := by
  have hγ : ∀ e ∈ G.edgeFinset, 0 ≤ Real.cos (2 * eprFracMatchingAngle m e) ∧
      0 ≤ Real.sin (2 * eprFracMatchingAngle m e) := fun e he => by
    obtain ⟨hcos, hsin⟩ := cos_sin_two_eprFracMatchingAngle (hm.1 e he).1
    rw [hcos, hsin]
    exact ⟨(Real.exp_pos _).le, Real.sqrt_nonneg _⟩
  have hking := king_lemma9_epr G (eprFracMatchingAngle m) hγ hij
  -- Bound `A_{ij} ≥ exp(-θ (1 - m_{ij}))` and `B_{ij} ≥ exp(-θ (1 - m_{ij}))` (`eq:epr_a_b_ineq`)
  have hA_ge : ∀ u v : V, G.Adj u v →
      Real.exp (-eprTheta * (1 - m s(u, v))) ≤ eprFactorA G (eprFracMatchingAngle m) u v := by
    intro u v huv
    rw [eprFactorA_eq_prod]
    have hprod : ∏ k ∈ (G.neighborFinset u).erase v,
          Real.cos (2 * eprFracMatchingAngle m s(u, k)) =
        Real.exp (-eprTheta * ∑ k ∈ (G.neighborFinset u).erase v, m s(u, k)) := by
      rw [Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun k hk => ?_
      have hadj : G.Adj u k := (G.mem_neighborFinset u k).mp (Finset.mem_erase.mp hk).2
      exact (cos_sin_two_eprFracMatchingAngle (hm.1 _ (G.mem_edgeFinset.mpr hadj)).1).1
    rw [hprod]
    apply Real.exp_le_exp.mpr
    have hv_mem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr huv
    have hdeg := hm.2.2 u
    rw [← Finset.add_sum_erase (G.neighborFinset u) (fun k => m s(u, k)) hv_mem] at hdeg
    nlinarith [eprTheta_pos]
  have hA := hA_ge i j hij
  have hB : Real.exp (-eprTheta * (1 - m s(i, j))) ≤ eprFactorA G (eprFracMatchingAngle m) j i := by
    simpa only [Sym2.eq_swap] using hA_ge j i hij.symm
  have hsin :=
    (cos_sin_two_eprFracMatchingAngle (hm.1 s(i, j) (G.mem_edgeFinset.mpr hij)).1).2
  have hE0 : 0 ≤ Real.exp (-eprTheta * (1 - m s(i, j))) := (Real.exp_pos _).le
  have hS0 : 0 ≤ Real.sin (2 * eprFracMatchingAngle m s(i, j)) := by
    rw [hsin]; exact Real.sqrt_nonneg _
  have hAB : Real.exp (-2 * eprTheta * (1 - m s(i, j))) ≤
      eprFactorA G (eprFracMatchingAngle m) i j * eprFactorA G (eprFracMatchingAngle m) j i := by
    have hmul : Real.exp (-eprTheta * (1 - m s(i, j))) * Real.exp (-eprTheta * (1 - m s(i, j))) =
        Real.exp (-2 * eprTheta * (1 - m s(i, j))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← hmul]
    exact mul_le_mul hA hB hE0 (hE0.trans hA)
  have hlin : 2 * Real.sqrt (1 - Real.exp (-2 * eprTheta * m s(i, j))) *
        Real.exp (-eprTheta * (1 - m s(i, j))) ≤
      Real.sin (2 * eprFracMatchingAngle m s(i, j)) *
        (eprFactorA G (eprFracMatchingAngle m) i j +
          eprFactorA G (eprFracMatchingAngle m) j i) := by
    rw [hsin]
    nlinarith [Real.sqrt_nonneg (1 - Real.exp (-2 * eprTheta * m s(i, j)))]
  rw [eprEdgeEnergy_eq_exp]
  linarith

/-- **Theorem 1 (`thm:epr_improved`)**: for every finite weighted graph `G(V, E, w)` with
nonnegative edge weights, Algorithm 1 (`alg:matching_algo_epr`) produces a unit `n`-qubit quantum
state `|χ⟩` (obtained from an optimal fractional matching `m`) whose EPR energy is at least
`(φ / 2) * λ_max(H_G^{EPR})`, where `φ = (1 + √5) / 2` is the golden ratio. -/
theorem thm_epr_improved (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) :
    ∃ m : Sym2 V → ℝ, IsFractionalMatching G m ∧
      matchingWeight G w m = maxFractionalMatching G w ∧
      (Real.goldenRatio / 2) * maxEigenvalue (eprHamiltonian G w) (eprHamiltonian_isHermitian G w) ≤
        ((eprHamiltonian G w *
          Cslib.Quantum.pureState (eprCircuitKet G (eprFracMatchingAngle m))).trace).re := by
  obtain ⟨m, hm, hm_max⟩ := exists_maxFractionalMatching G w
  refine ⟨m, hm, hm_max, ?_⟩
  have hmono := fractional_monogamy_epr G hw
  have htr : ((eprHamiltonian G w *
        Cslib.Quantum.pureState (eprCircuitKet G (eprFracMatchingAngle m))).trace).re =
      ∑ e ∈ G.edgeFinset.attach, w e.1 *
        ((embedEPR e.1 (G.not_isDiag_of_mem_edgeFinset e.2) *
          Cslib.Quantum.pureState (eprCircuitKet G (eprFracMatchingAngle m))).trace).re := by
    rw [eprHamiltonian_eq_sum, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  have hsum_ge : (Real.goldenRatio / 2) * (totalWeight G w + maxFractionalMatching G w) ≤
      ((eprHamiltonian G w *
        Cslib.Quantum.pureState (eprCircuitKet G (eprFracMatchingAngle m))).trace).re := by
    rw [htr, ← hm_max, totalWeight_eq_sum, matchingWeight_eq_sum, ← Finset.sum_add_distrib,
      Finset.mul_sum, ← Finset.sum_attach G.edgeFinset]
    refine Finset.sum_le_sum fun e _ => ?_
    rcases e with ⟨ex, hex⟩
    induction ex using Sym2.ind with
    | _ i j =>
      have hadj : G.Adj i j := G.mem_edgeFinset.mp hex
      have hwe : 0 ≤ w s(i, j) := hw _ hex
      have hm_icc : m s(i, j) ∈ Set.Icc (0 : ℝ) 1 := hm.1 _ hex
      have hratio := epr_ratio_ge_half_goldenRatio hm_icc
      rw [← eprEdgeEnergy_div_eq_eprRatioFun] at hratio
      have hpos : 0 < 1 + m s(i, j) := by linarith [hm_icc.1]
      have hT : (Real.goldenRatio / 2) * (1 + m s(i, j)) ≤ eprEdgeEnergy eprTheta (m s(i, j)) := by
        exact (le_div_iff₀ hpos).mp hratio
      have hedge := epr_algo1_edge_energy G hm hadj
      calc (Real.goldenRatio / 2) * (w s(i, j) + w s(i, j) * m s(i, j))
          = w s(i, j) * ((Real.goldenRatio / 2) * (1 + m s(i, j))) := by ring
        _ ≤ w s(i, j) * eprEdgeEnergy eprTheta (m s(i, j)) :=
            mul_le_mul_of_nonneg_left hT hwe
        _ ≤ w s(i, j) * ((embedEPR s(i, j) (G.not_isDiag_of_mem_edgeFinset hex) *
              Cslib.Quantum.pureState (eprCircuitKet G (eprFracMatchingAngle m))).trace).re :=
            mul_le_mul_of_nonneg_left hedge hwe
  have hphi_pos : 0 ≤ Real.goldenRatio / 2 := by linarith [Real.goldenRatio_pos]
  exact (mul_le_mul_of_nonneg_left hmono hphi_pos).trans hsum_ge

/-- Strict `0.809`-approximation corollary of **Theorem 1 (`thm:epr_improved`)** whenever
`λ_max(H_G^{EPR}) > 0`. -/
theorem thm_epr_improved_gt_0809 (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e)
    (hpos : 0 < maxEigenvalue (eprHamiltonian G w) (eprHamiltonian_isHermitian G w)) :
    ∃ m : Sym2 V → ℝ, IsFractionalMatching G m ∧
      (0.809 : ℝ) * maxEigenvalue (eprHamiltonian G w) (eprHamiltonian_isHermitian G w) <
        ((eprHamiltonian G w *
          Cslib.Quantum.pureState (eprCircuitKet G (eprFracMatchingAngle m))).trace).re := by
  obtain ⟨m, hm, _, hge⟩ := thm_epr_improved G hw
  exact ⟨m, hm, lt_of_lt_of_le (mul_lt_mul_of_pos_right half_goldenRatio_gt hpos) hge⟩

/-- **Exact tightness of Algorithm 1 on `K_2`** (`main.tex` lines 129–132): on a single unit-weight
edge `K_2`, `λ_max(H_{K_2}^{EPR}) = 2`, the unique maximum fractional matching has `m_{01} = 1`,
and Algorithm 1 outputs a state with exact energy `φ`, giving approximation ratio `φ / 2`. -/
theorem epr_algo1_tight_K2 :
    let G : SimpleGraph (Fin 2) := ⊤
    let w : Sym2 (Fin 2) → ℝ := fun _ => 1
    let m : Sym2 (Fin 2) → ℝ := fun e => if e = s((0 : Fin 2), 1) then 1 else 0
    IsFractionalMatching G m ∧
    matchingWeight G w m = maxFractionalMatching G w ∧
    maxEigenvalue (eprHamiltonian G w) (eprHamiltonian_isHermitian G w) = 2 ∧
    ((eprHamiltonian G w *
      Cslib.Quantum.pureState (eprCircuitKet G (eprFracMatchingAngle m))).trace).re =
      Real.goldenRatio := by
  intro G w m
  have hE : G.edgeFinset = {s((0 : Fin 2), 1)} := by decide
  have hm : IsFractionalMatching G m := by
    refine ⟨fun e he => ?_, fun e he => ?_, fun v => ?_⟩
    · rw [hE, Finset.mem_singleton] at he; subst he; simp [m]
    · rw [hE, Finset.mem_singleton] at he; simp [m, he]
    · fin_cases v
      · dsimp only
        have hN : G.neighborFinset (0 : Fin 2) = {1} := by decide
        rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, hN]; simp [m]
      · dsimp only
        have hN : G.neighborFinset (1 : Fin 2) = {0} := by decide
        rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, hN]; simp [m, Sym2.eq_swap]
  have hm_wt : matchingWeight G w m = 1 := by
    simp [matchingWeight_eq_sum, hE, w, m]
  have hFM_eq : maxFractionalMatching G w = 1 := by
    refine le_antisymm ?_ (hm_wt ▸ matchingWeight_le_maxFractionalMatching w hm)
    obtain ⟨m', hm', hm'_eq⟩ := exists_maxFractionalMatching G w
    rw [← hm'_eq]
    have h1 := (hm'.1 s((0 : Fin 2), 1) (by rw [hE]; exact Finset.mem_singleton_self _)).2
    simpa [matchingWeight_eq_sum, hE, w] using h1
  have hH_eq : eprHamiltonian G w = embed2 (by decide : (0 : Fin 2) ≠ 1) hEPR := by
    rw [eprHamiltonian_eq_sum]
    have hA : G.edgeFinset.attach =
        {⟨s((0 : Fin 2), 1), by rw [hE]; exact Finset.mem_singleton_self _⟩} := by
      ext ⟨e, he⟩
      simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      exact Finset.mem_singleton.mp (hE ▸ he)
    rw [hA, Finset.sum_singleton]
    simp [w, embedEPR_mk (by decide : (0 : Fin 2) ≠ 1)]
  have hlam : maxEigenvalue (eprHamiltonian G w) (eprHamiltonian_isHermitian G w) = 2 := by
    refine le_antisymm ?_ ?_
    · have hmono := fractional_monogamy_epr G (w := w) (fun _ _ => zero_le_one)
      have hW : totalWeight G w = 1 := by simp [totalWeight_eq_sum, hE, w]
      linarith
    · -- Lower bound by `|φ₊⟩` on `Fin 2 → Fin 2`
      let e2 : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 :=
        { toFun := fun σ => (σ 0, σ 1)
          invFun := fun p k => if k = 0 then p.1 else p.2
          left_inv := fun σ => funext fun k => by fin_cases k <;> rfl
          right_inv := fun ⟨a, b⟩ => rfl }
      let ψ : EuclideanSpace ℂ (Fin 2 → Fin 2) := WithLp.toLp 2 (fun σ => eprKet.ofLp (e2 σ))
      have hψ_norm : ‖ψ‖ = 1 := by
        have hsq : ‖ψ‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq,
            show (1 : ℝ) = ‖eprKet‖ ^ 2 by rw [norm_eprKet]; norm_num,
            EuclideanSpace.norm_sq_eq]
          exact Equiv.sum_comp e2 (fun p => ‖eprKet.ofLp p‖ ^ 2)
        nlinarith [norm_nonneg ψ]
      have htr2 : ((eprHamiltonian G w * Cslib.Quantum.pureState ψ).trace).re = 2 := by
        rw [hH_eq]
        have hmat : embed2 (by decide : (0 : Fin 2) ≠ 1) hEPR = hEPR.submatrix e2 e2 := by
          ext σ τ
          simp only [embed2_entry, Matrix.submatrix_apply, e2, Equiv.coe_fn_mk]
          have hall : ∀ v : Fin 2, v ≠ 0 → v ≠ 1 → σ v = τ v := fun v h0 h1 => by
            fin_cases v <;> contradiction
          rw [ite_eq_left hall]
        have hps : Cslib.Quantum.pureState ψ =
          (Cslib.Quantum.pureState eprKet).submatrix e2 e2 := by
          ext σ τ; simp [Cslib.Quantum.pureState_apply, ψ]
        rw [hmat, hps, hEPR_eq_two_smul_pureState_epr]
        have hmul : (((2 : ℂ) • Cslib.Quantum.pureState eprKet).submatrix e2 e2 *
            (Cslib.Quantum.pureState eprKet).submatrix e2 e2).trace =
            ((2 : ℂ) •
              (Cslib.Quantum.pureState eprKet * Cslib.Quantum.pureState eprKet)).trace := by
          have h1 : (((2 : ℂ) • Cslib.Quantum.pureState eprKet).submatrix e2 e2 *
              (Cslib.Quantum.pureState eprKet).submatrix e2 e2) =
              ((2 : ℂ) • (Cslib.Quantum.pureState eprKet *
                Cslib.Quantum.pureState eprKet)).submatrix e2 e2 := by
            ext σ τ
            simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul,
              Finset.mul_sum]
            rw [Equiv.sum_comp e2 (fun x => 2 * Cslib.Quantum.pureState eprKet (e2 σ) x *
              Cslib.Quantum.pureState eprKet x (e2 τ))]
            refine Finset.sum_congr rfl fun x _ => by ring
          rw [h1]
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
          exact Equiv.sum_comp e2 (fun x => ((2 : ℂ) • (Cslib.Quantum.pureState eprKet *
            Cslib.Quantum.pureState eprKet)) x x)
        have hproj : Cslib.Quantum.pureState eprKet * Cslib.Quantum.pureState eprKet =
            Cslib.Quantum.pureState eprKet := by
          ext a b
          simp only [Matrix.mul_apply, Cslib.Quantum.pureState_apply]
          have hnorm : ∑ x : Fin 2 × Fin 2, star (eprKet.ofLp x) * eprKet.ofLp x = 1 := by
            have h1 : (‖eprKet‖ ^ 2 : ℝ) = 1 := by rw [norm_eprKet]; norm_num
            rw [EuclideanSpace.norm_sq_eq] at h1
            have h2 : ∑ x : Fin 2 × Fin 2, star (eprKet.ofLp x) * eprKet.ofLp x =
                ((∑ x : Fin 2 × Fin 2, ‖eprKet.ofLp x‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.ofReal_sum]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
            rw [h2, h1, Complex.ofReal_one]
          calc ∑ x, (eprKet.ofLp a * star (eprKet.ofLp x)) *
                (eprKet.ofLp x * star (eprKet.ofLp b))
              = eprKet.ofLp a * (∑ x, star (eprKet.ofLp x) * eprKet.ofLp x) *
                star (eprKet.ofLp b) := by
                  rw [Finset.mul_sum, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun x _ => by ring
            _ = eprKet.ofLp a * star (eprKet.ofLp b) := by rw [hnorm, mul_one]
        rw [hmul, Matrix.trace_smul, smul_eq_mul, hproj,
          (Cslib.Quantum.isDensityMatrix_pureState norm_eprKet).trace_eq_one, mul_one]
        norm_num
      have hle := re_trace_mul_le_maxEigenvalue (eprHamiltonian_isHermitian G w)
        (Cslib.Quantum.isDensityMatrix_pureState hψ_norm)
      linarith
  have henergy : ((eprHamiltonian G w *
      Cslib.Quantum.pureState (eprCircuitKet G (eprFracMatchingAngle m))).trace).re =
      Real.goldenRatio := by
    rw [hH_eq, embed2_hEPR_eq_PQ (by decide : (0 : Fin 2) ≠ 1)]
    set γ := eprFracMatchingAngle m
    set ρ := Cslib.Quantum.pureState (eprCircuitKet G γ)
    have hρ_tr : ρ.trace = 1 :=
      (Cslib.Quantum.isDensityMatrix_pureState (norm_eprCircuitKet G γ)).trace_eq_one
    have h01 : G.Adj (0 : Fin 2) 1 := by decide
    have hA01 : eprFactorA G γ 0 1 = 1 := by
      have hempty : (G.neighborFinset (0 : Fin 2)).erase 1 = ∅ := by decide
      simp [eprFactorA_eq_prod, hempty]
    have hA10 : eprFactorA G γ 1 0 = 1 := by
      have hempty : (G.neighborFinset (1 : Fin 2)).erase 0 = ∅ := by decide
      simp [eprFactorA_eq_prod, hempty]
    have hPQ : ((embed1 (0 : Fin 2) pauliP * embed1 1 pauliQ) * ρ).trace =
        ((Real.sin (2 * γ s(0, 1)) : ℝ) : ℂ) := by
      simpa [hA10] using epr_exp_PQ G γ h01
    have hQP : ((embed1 (0 : Fin 2) pauliQ * embed1 1 pauliP) * ρ).trace =
        ((Real.sin (2 * γ s(0, 1)) : ℝ) : ℂ) := by
      rw [commute_embed1 (by decide : (0 : Fin 2) ≠ 1) pauliQ pauliP]
      simpa [hA01, Sym2.eq_swap] using epr_exp_PQ G γ h01.symm
    have hZZ : ((embed1 (0 : Fin 2) pauliZ * embed1 1 pauliZ) * ρ).trace = 1 := by
      rw [trace_mul_pureState_eprCircuitKet]
      have hU : eprCircuitUnitary G γ = eprEdgeGate (0 : Fin 2) 1 (γ s(0, 1)) := by
        simp [eprCircuitUnitary_eq_edgeProd, eprEdgeProd_eq_noncommProd, hE,
          eprEdgeGateSym2_mk (by decide : (0 : Fin 2) ≠ 1)]
      rw [hU, conj_of_commute (eprEdgeGate_mem_unitaryGroup (by decide) _)
        (commute_gate_ZZ (by decide) _)]
      change zeroExp (embed1 (0 : Fin 2) pauliZ * embed1 1 pauliZ) = 1
      rw [zeroExp_embed1_pauliZ_mul]
      simp [embed1_entry, pauliZ_eq_tauCeti, TauCeti.pauli_apply]
    have hsin_val : Real.sin (2 * γ s((0 : Fin 2), 1)) = Real.goldenRatio - 1 := by
      have hm1 : m s((0 : Fin 2), 1) = 1 := by simp [m]
      have hs := (cos_sin_two_eprFracMatchingAngle (m := m) (e := s((0 : Fin 2), 1))
        (by rw [hm1]; exact zero_le_one)).2
      rw [hs, hm1, mul_one]
      have hexp : Real.exp (-2 * eprTheta) = Real.goldenRatio⁻¹ := by
        unfold eprTheta
        have : -2 * (Real.log Real.goldenRatio / 2) = -Real.log Real.goldenRatio := by ring
        rw [this, Real.exp_neg, Real.exp_log Real.goldenRatio_pos]
      rw [hexp]
      have hphi_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
      have hphi_ge : 1 ≤ Real.goldenRatio := by
        have : (1 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
        rw [Real.goldenRatio]; linarith
      have hid : 1 - Real.goldenRatio⁻¹ = (Real.goldenRatio - 1) ^ 2 := by
        have hsq := Real.goldenRatio_sq
        have h1 : Real.goldenRatio * (1 - Real.goldenRatio⁻¹) = Real.goldenRatio - 1 := by
          rw [mul_sub, mul_one, mul_inv_cancel₀ hphi_pos.ne']
        have h2 : Real.goldenRatio * (Real.goldenRatio - 1) ^ 2 = Real.goldenRatio - 1 := by
          linear_combination (Real.goldenRatio - 1) * hsq
        exact mul_left_cancel₀ hphi_pos.ne' (h1.trans h2.symm)
      rw [hid, Real.sqrt_sq (sub_nonneg.mpr hphi_ge)]
    rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
    simp only [add_mul, one_mul, Matrix.trace_add, hρ_tr, hZZ, hPQ, hQP, hsin_val]
    rw [Complex.mul_re]
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.inv_re,
      Complex.re_ofNat, Complex.normSq_ofNat]
    norm_num
    ring
  exact ⟨hm, hm_wt.trans hFM_eq.symm, hlam, henergy⟩

end Algorithm1

end Papers.arxiv_2504_15276
