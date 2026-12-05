module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zach Hunter, Matthew Kwan, Lisa Sauermann,
   Mehtaab Sawhney, "On random matrices with large corank", arXiv:2510.12933,
   https://arxiv.org/abs/2510.12933. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12933.Defs

import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Errata Counterexamples for Torus Compression and Thin-Subspace Exponent

Compiling counterexamples under standard Lean axioms showing why the repaired definitions and
exponent choice in `Papers.arxiv_2510_12933.Defs`, `Compression`, and `MainTheorem` are
necessary:

- `literalTorusCompress`: literal coordinate compression on $\mathbb{T}^k$ omitting the
  nonempty-slice condition (`draft.tex:393-395`).
- `errata_compression_literal_counterexample`: failure of sumset contraction
  (`lem:compression`, `draft.tex:401-404`) for `literalTorusCompress` on a nonempty closed
  positive-measure subset of $\mathbb{T}^2$.
- `errata_container_literal_counterexample`: failure of iterated `literalTorusCompress` on a
  product of closed nonempty positive-measure subsets of `UnitAddCircle` to match the product of
  initial closed arcs (`lem:container`, `draft.tex:414-416`).
- `errata_thin_exponent_gap`: failure of $e^{-4c} > \max(1 - 2p, \gamma)$ (`draft.tex:232`) and
  the $(1 - 2p)^{nk/2}$ typo (`draft.tex:252`) to bound the $(1 - p)^{nk/2}$ thin-subspace bound
  from Claim 2.2 (`clm:thin`).
-/

public section

namespace Papers.arxiv_2510_12933

open MeasureTheory Set
open scoped Pointwise

private lemma isClosed_coe_Icc (a b : ℝ) :
    IsClosed (((↑) : ℝ → UnitAddCircle) '' Set.Icc a b) :=
  (isCompact_Icc.image (AddCircle.continuous_mk' 1)).isClosed

private lemma volume_coe_Icc {a b : ℝ} (ha : 0 ≤ a) (hb : b < 1) :
    volume (((↑) : ℝ → UnitAddCircle) '' Set.Icc a b) = ENNReal.ofReal (b - a) := by
  have hclosed : IsClosed (((↑) : ℝ → UnitAddCircle) '' Set.Icc a b) := isClosed_coe_Icc a b
  rw [AddCircle.add_projection_respects_measure 1 0 hclosed.measurableSet]
  have hpre :
      (((↑) : ℝ → UnitAddCircle) ⁻¹' (((↑) : ℝ → UnitAddCircle) '' Set.Icc a b) ∩
        Set.Ioc 0 (0 + 1) : Set ℝ) =ᵐ[volume] Set.Ioc a b := by
    have hae : ∀ᵐ x : ℝ ∂volume, x ≠ 1 ∧ x ≠ a := by
      rw [ae_iff]
      have hfin : ({(1 : ℝ), a} : Set ℝ).Finite := by simp
      convert hfin.measure_zero volume using 2
      ext x
      simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
      tauto
    filter_upwards [hae] with x ⟨hx1, hxa⟩
    simp only [mem_inter_iff, mem_preimage, mem_image, mem_Icc, mem_Ioc, zero_add]
    constructor
    · rintro ⟨⟨y, hy, hyx⟩, hx0, hx_le1⟩
      have hx_lt1 : x < 0 + 1 := by linarith [lt_of_le_of_ne hx_le1 hx1]
      have hx0' : x ∈ Set.Ico 0 (0 + (1 : ℝ)) := ⟨hx0.le, hx_lt1⟩
      have hy0 : y ∈ Set.Ico 0 (0 + (1 : ℝ)) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have heq : y = x := (AddCircle.coe_eq_coe_iff_of_mem_Ico hy0 hx0').mp hyx
      subst heq
      exact ⟨lt_of_le_of_ne hy.1 (Ne.symm hxa), hy.2⟩
    · rintro ⟨hx_gt, hx_le⟩
      exact ⟨⟨x, ⟨hx_gt.le, hx_le⟩, rfl⟩, by linarith, by linarith⟩
  rw [measure_congr hpre, Real.volume_Ioc]

private lemma volumeReal_coe_Icc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    volume.real (((↑) : ℝ → UnitAddCircle) '' Set.Icc a b) = b - a := by
  rw [Measure.real, volume_coe_Icc ha hb, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma equivIco_coe_eq_self {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    (AddCircle.equivIco (1 : ℝ) 0 (x : UnitAddCircle) : ℝ) = x := by
  have hx : x ∈ Set.Ico (0 : ℝ) (0 + (1 : ℝ)) := ⟨hx0, by linarith⟩
  simpa using congrArg Subtype.val (AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (a := (0 : ℝ)) hx)

/-- Literal coordinate compression on $\mathbb{T}^k$ defined by $\theta_i \le \mu(S_\theta)$
without requiring the slice $S_\theta$ to be nonempty (`draft.tex:393-395`). -/
noncomputable def literalTorusCompress {k : ℕ} (i : Fin k)
    (S : Set (UnitAddTorus (Fin k))) : Set (UnitAddTorus (Fin k)) :=
  {θ | (AddCircle.equivIco (1 : ℝ) 0 (θ i) : ℝ) ≤ volume.real (torusSlice i θ S)}

lemma literalTorusCompress_def {k : ℕ} (i : Fin k) (S : Set (UnitAddTorus (Fin k))) :
    literalTorusCompress i S =
      {θ | (AddCircle.equivIco (1 : ℝ) 0 (θ i) : ℝ) ≤ volume.real (torusSlice i θ S)} := by
  rfl

@[simp]
lemma mem_literalTorusCompress_iff {k : ℕ} {i : Fin k} {S : Set (UnitAddTorus (Fin k))}
    {θ : UnitAddTorus (Fin k)} :
    θ ∈ literalTorusCompress i S ↔
      (AddCircle.equivIco (1 : ℝ) 0 (θ i) : ℝ) ≤ volume.real (torusSlice i θ S) := by
  exact Iff.rfl

/-- Without the nonempty-slice condition, coordinate compression can strictly increase sumset
measure on a nonempty closed positive-measure subset of $\mathbb{T}^2$ (`lem:compression`,
`draft.tex:401-404`). -/
theorem errata_compression_literal_counterexample :
    ∃ S : Set (UnitAddTorus (Fin 2)),
      IsClosed S ∧ S.Nonempty ∧
        volume (S + S) < volume (literalTorusCompress 1 S + literalTorusCompress 1 S) := by
  let a0 : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' Set.Icc (0 : ℝ) (1 / 8)
  let a1 : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' Set.Icc (0 : ℝ) (1 / 4)
  let b0 : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' Set.Icc (0 : ℝ) (1 / 4)
  let b1 : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' Set.Icc (0 : ℝ) (1 / 2)
  let S : Set (UnitAddTorus (Fin 2)) := Set.pi Set.univ ![a0, a1]
  refine ⟨S, ?_, ?_, ?_⟩
  · refine isClosed_set_pi fun i _ ↦ ?_
    fin_cases i
    · exact isClosed_coe_Icc 0 (1 / 8)
    · exact isClosed_coe_Icc 0 (1 / 4)
  · refine ⟨0, ?_⟩
    rw [mem_univ_pi]
    intro i
    fin_cases i
    · exact ⟨0, ⟨le_rfl, by norm_num⟩, by simp⟩
    · exact ⟨0, ⟨le_rfl, by norm_num⟩, by simp⟩
  · have hSS_sub : S + S ⊆ Set.pi Set.univ ![b0, b1] := by
      rintro _ ⟨θ, hθ, ψ, hψ, rfl⟩
      rw [mem_univ_pi] at hθ hψ ⊢
      intro i
      fin_cases i
      · obtain ⟨x, hx, hx0⟩ := hθ 0
        obtain ⟨y, hy, hy0⟩ := hψ 0
        refine ⟨x + y, ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩, ?_⟩
        change ((x + y : ℝ) : UnitAddCircle) = (θ 0 + ψ 0)
        rw [AddCircle.coe_add, hx0, hy0]
      · obtain ⟨x, hx, hx1⟩ := hθ 1
        obtain ⟨y, hy, hy1⟩ := hψ 1
        refine ⟨x + y, ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩, ?_⟩
        change ((x + y : ℝ) : UnitAddCircle) = (θ 1 + ψ 1)
        rw [AddCircle.coe_add, hx1, hy1]
    have hSS_vol : volume (S + S) ≤ ENNReal.ofReal (1 / 8) := by
      calc volume (S + S) ≤ volume (Set.pi Set.univ ![b0, b1]) := measure_mono hSS_sub
        _ = volume b0 * volume b1 := by
          rw [volume_pi_pi, Fin.prod_univ_two]
          rfl
        _ = ENNReal.ofReal (1 / 4) * ENNReal.ofReal (1 / 2) := by
          rw [volume_coe_Icc le_rfl (by norm_num), volume_coe_Icc le_rfl (by norm_num)]
          norm_num
        _ = ENNReal.ofReal (1 / 8) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]
          norm_num
    have hcomp_sup :
        Set.pi Set.univ ![Set.univ, a1] ⊆
          literalTorusCompress 1 S + literalTorusCompress 1 S := by
      intro φ hφ
      rw [mem_univ_pi] at hφ
      let θ₁ : UnitAddTorus (Fin 2) := ![φ 0, (0 : UnitAddCircle)]
      let θ₂ : UnitAddTorus (Fin 2) := ![(0 : UnitAddCircle), φ 1]
      have hadd : θ₁ + θ₂ = φ := by
        ext i
        fin_cases i <;> simp [θ₁, θ₂]
      have hθ₁ : θ₁ ∈ literalTorusCompress 1 S := by
        rw [mem_literalTorusCompress_iff]
        have hzero : (AddCircle.equivIco (1 : ℝ) 0 (θ₁ 1) : ℝ) = 0 := by
          change (AddCircle.equivIco (1 : ℝ) 0 ((0 : ℝ) : UnitAddCircle) : ℝ) = 0
          exact equivIco_coe_eq_self le_rfl one_pos
        rw [hzero]
        exact measureReal_nonneg
      have hθ₂ : θ₂ ∈ literalTorusCompress 1 S := by
        rw [mem_literalTorusCompress_iff]
        have hslice : torusSlice 1 θ₂ S = a1 := by
          refine torusSlice_pi_of_forall_mem 1 θ₂ ![a0, a1] fun j hj ↦ ?_
          fin_cases j
          · exact ⟨0, ⟨le_rfl, by norm_num⟩, by simp [θ₂]⟩
          · exact absurd rfl hj
        rw [hslice, volumeReal_coe_Icc le_rfl (by norm_num) (by norm_num), sub_zero]
        obtain ⟨y, hy, hy1⟩ := hφ 1
        have hcoord : (AddCircle.equivIco (1 : ℝ) 0 (θ₂ 1) : ℝ) = y := by
          have hyeq : θ₂ 1 = (y : UnitAddCircle) := hy1.symm
          rw [hyeq]
          exact equivIco_coe_eq_self hy.1 (by linarith [hy.2])
        rw [hcoord]
        exact hy.2
      exact ⟨θ₁, hθ₁, θ₂, hθ₂, hadd⟩
    have hrhs_vol :
        ENNReal.ofReal (1 / 4) ≤
          volume (literalTorusCompress 1 S + literalTorusCompress 1 S) := by
      calc ENNReal.ofReal (1 / 4)
          = volume (Set.univ : Set UnitAddCircle) * volume a1 := by
            rw [measure_univ, one_mul, volume_coe_Icc le_rfl (by norm_num), sub_zero]
        _ = volume (Set.pi Set.univ ![Set.univ, a1]) := by
            rw [volume_pi_pi, Fin.prod_univ_two]
            rfl
        _ ≤ volume (literalTorusCompress 1 S + literalTorusCompress 1 S) :=
            measure_mono hcomp_sup
    have hlt : ENNReal.ofReal (1 / 8 : ℝ) < ENNReal.ofReal (1 / 4 : ℝ) :=
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    exact lt_of_le_of_lt hSS_vol (lt_of_lt_of_le hlt hrhs_vol)

/-- Without the nonempty-slice condition, iterated compression of a product of nonempty closed
positive-measure sets need not equal the product of initial closed arcs `[0, μ(Aᵢ)]`
(`lem:container`, `draft.tex:414-416`). -/
theorem errata_container_literal_counterexample :
    ∃ A : Fin 2 → Set UnitAddCircle,
      (∀ i, IsClosed (A i) ∧ (A i).Nonempty ∧ 0 < volume (A i)) ∧
        literalTorusCompress 0 (literalTorusCompress 1 (Set.univ.pi A)) ≠
          Set.univ.pi (fun i ↦ ((↑) : ℝ → UnitAddCircle) '' Set.Icc 0 (volume.real (A i))) := by
  let A : Fin 2 → Set UnitAddCircle :=
    ![((↑) : ℝ → UnitAddCircle) '' Set.Icc (1 / 4 : ℝ) (3 / 4),
      ((↑) : ℝ → UnitAddCircle) '' Set.Icc (0 : ℝ) (1 / 2)]
  refine ⟨A, fun i ↦ ?_, ?_⟩
  · fin_cases i
    · refine ⟨isClosed_coe_Icc (1 / 4) (3 / 4), ⟨((1 / 4 : ℝ) : UnitAddCircle),
        ⟨1 / 4, ⟨le_rfl, by norm_num⟩, rfl⟩⟩, ?_⟩
      dsimp [A]
      rw [volume_coe_Icc (by norm_num) (by norm_num)]
      exact ENNReal.ofReal_pos.mpr (by norm_num)
    · refine ⟨isClosed_coe_Icc 0 (1 / 2), ⟨(0 : UnitAddCircle),
        ⟨0, ⟨le_rfl, by norm_num⟩, by simp⟩⟩, ?_⟩
      dsimp [A]
      rw [volume_coe_Icc le_rfl (by norm_num)]
      exact ENNReal.ofReal_pos.mpr (by norm_num)
  · let θ : UnitAddTorus (Fin 2) := ![((3 / 4 : ℝ) : UnitAddCircle), (0 : UnitAddCircle)]
    have hmem : θ ∈ literalTorusCompress 0 (literalTorusCompress 1 (Set.univ.pi A)) := by
      rw [mem_literalTorusCompress_iff]
      have hcoord : (AddCircle.equivIco (1 : ℝ) 0 (θ 0) : ℝ) = 3 / 4 :=
        equivIco_coe_eq_self (by norm_num) (by norm_num)
      have hslice : torusSlice 0 θ (literalTorusCompress 1 (Set.univ.pi A)) = Set.univ := by
        ext z
        simp only [mem_torusSlice_iff, mem_literalTorusCompress_iff, mem_univ, iff_true]
        have hzero :
            (AddCircle.equivIco (1 : ℝ) 0 ((Function.update θ 0 z) 1) : ℝ) = 0 := by
          change (AddCircle.equivIco (1 : ℝ) 0 ((0 : ℝ) : UnitAddCircle) : ℝ) = 0
          exact equivIco_coe_eq_self le_rfl one_pos
        rw [hzero]
        exact measureReal_nonneg
      rw [hcoord, hslice]
      simp only [Measure.real, measure_univ, ENNReal.toReal_one]
      norm_num
    have hnot :
        θ ∉ Set.univ.pi
          (fun i ↦ ((↑) : ℝ → UnitAddCircle) '' Set.Icc 0 (volume.real (A i))) := by
      intro hmemR
      rw [mem_univ_pi] at hmemR
      have h0 := hmemR 0
      have hvol0 : volume.real (A 0) = 1 / 2 := by
        change volume.real (((↑) : ℝ → UnitAddCircle) '' Set.Icc (1 / 4 : ℝ) (3 / 4)) = 1 / 2
        rw [volumeReal_coe_Icc (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      rw [hvol0] at h0
      obtain ⟨x, hx, hx0⟩ := h0
      have hx_eq : x = 3 / 4 := by
        have hx' : x ∈ Set.Ico (0 : ℝ) (0 + (1 : ℝ)) := ⟨hx.1, by linarith [hx.2]⟩
        have h34 : (3 / 4 : ℝ) ∈ Set.Ico (0 : ℝ) (0 + (1 : ℝ)) := ⟨by norm_num, by norm_num⟩
        exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hx' h34).mp hx0
      linarith [hx.2]
    intro heq
    exact hnot (heq ▸ hmem)

/-- In `draft.tex:232, 252`, fixing $p = 1/32$ and choosing $c > 0$ only so that
$e^{-4c} > \max(1 - 2p, \gamma)$ does not yield $(1 - p)^{nk/2} \le \exp(-2cnk)$ when
$\gamma \le 1 - 2p$, and $(1 - 2p)^{nk/2}$ is strictly smaller than the $(1 - p)^{nk/2}$ bound
from Claim 2.2 (`clm:thin`). -/
theorem errata_thin_exponent_gap :
    let p : ℝ := 1 / 32
    ∀ {γ : ℝ}, γ ≤ 1 - 2 * p →
      ∃ c : ℝ, 0 < c ∧ max (1 - 2 * p) γ < Real.exp (-4 * c) ∧
        ∀ {n k : ℕ}, 1 ≤ n → 1 ≤ k →
          (2 : ℝ) ^ n * (1 - 2 * p) ^ ((n * k : ℝ) / 2) <
              (2 : ℝ) ^ n * (1 - p) ^ ((n * k : ℝ) / 2) ∧
            Real.exp (-2 * c * (n : ℝ) * (k : ℝ)) < (1 - p) ^ ((n * k : ℝ) / 2) := by
  intro p γ hγ
  let c : ℝ := -Real.log (61 / 64) / 4
  have hc_pos : 0 < c := by
    have hneg : Real.log (61 / 64) < 0 := Real.log_neg (by norm_num) (by norm_num)
    dsimp [c]; linarith
  have hexp4 : Real.exp (-4 * c) = 61 / 64 := by
    dsimp [c]
    rw [show -4 * (-Real.log (61 / 64) / 4) = Real.log (61 / 64) by ring,
      Real.exp_log (by norm_num)]
  refine ⟨c, hc_pos, ?_, ?_⟩
  · rw [hexp4, max_eq_left hγ]
    norm_num [p]
  · intro n k hn hk
    have hnk_pos : (0 : ℝ) < (n * k : ℝ) / 2 := by
      have : (1 : ℝ) ≤ (n : ℝ) * (k : ℝ) := by exact_mod_cast Nat.mul_pos hn hk
      linarith
    have hpow_lt1 : (1 - 2 * p) ^ ((n * k : ℝ) / 2) < (1 - p) ^ ((n * k : ℝ) / 2) :=
      Real.rpow_lt_rpow (by norm_num [p]) (by norm_num [p]) hnk_pos
    refine ⟨mul_lt_mul_of_pos_left hpow_lt1 (by positivity), ?_⟩
    have hexp_eq :
        Real.exp (-2 * c * (n : ℝ) * (k : ℝ)) =
          (Real.exp (-4 * c)) ^ ((n * k : ℝ) / 2) := by
      rw [← Real.exp_mul]
      congr 1; ring
    rw [hexp_eq, hexp4]
    exact Real.rpow_lt_rpow (by norm_num) (by norm_num [p]) hnk_pos

end Papers.arxiv_2510_12933
