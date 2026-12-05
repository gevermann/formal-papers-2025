module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Fischer, Marvin Künnemann, Mirza
   Redžić, Julian Stieß, "The Role of Regularity in (Hyper-)Clique Detection and Implications
   for Optimizing Boolean CSPs", arXiv:2505.17314, https://arxiv.org/abs/2505.17314, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2025.78. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17314.ParitySwitch
public import Papers.arxiv_2505_17314.RegularizeProg

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hyperclique Regularization Main Theorems (Theorem 1.1, Theorem 3.1, Theorem 3.2, Theorem 3.15)

Proves the main regularization theorems of Section 1.1 and Section 3 of `arXiv:2505.17314` under
standard Lean axioms:

- `fits_const_mul_pow_of_logWidth`, `logWidth_const_mul_le`, `logWidth_pow_le`: reusable Word-RAM
  word-width scaling combinators.
- `regularize_hypergraph_main` (**Theorem 3.1**, `article.tex:248–256`): full 4-part regularization
  theorem including deterministic `O(|V(G')| + |E(G')|)` Word-RAM computation.
- `partiteHypercliqueAtRate_iff_regular`, `generalHypercliqueAtRate_iff_regular` (**Theorem 3.2** &
  **Theorem 1.1**, `article.tex:124–126, 258–260`), and `partiteHypercliqueConjecture_iff_regular`,
  `generalHypercliqueConjecture_iff_partite`.
- `generalHypercliqueCountAtRate_iff_regular` (**Theorem 3.15**, `article.tex:424–426`):
  rate-preserving equivalence for counting `k`-cliques in `h`-uniform hypergraphs.
- `regularize_witness_h2_k3`, `regularize_witness_h3_k4`: non-degenerate concrete witnesses.
-/

public section

namespace Papers.arxiv_2505_17314

open Cslib Cslib.WordRAM Finset PaperLib

/-! ### 1. Word-Width Scaling Lemmas -/

/-- For `2 ≤ M`, any `C * M ^ d` fits in `logWidth (Nat.log 2 (C + 1) + 1 + d) M` (and every wider
word size `w`). -/
theorem fits_const_mul_pow_of_logWidth {C d M w : ℕ} (hM : 2 ≤ M)
    (hw : logWidth (Nat.log 2 (C + 1) + 1 + d) M ≤ w) :
    Fits w (C * M ^ d) := by
  let L := Nat.log 2 (C + 1) + 1
  have hC_lt : C < (M + 1) ^ L := by
    calc C < C + 1 := Nat.lt_succ_self C
      _ < 2 ^ L := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (C + 1)
      _ ≤ (M + 1) ^ L := Nat.pow_le_pow_left (by omega) L
  have hMd_le : M ^ d ≤ (M + 1) ^ d := Nat.pow_le_pow_left (by omega) d
  have hprod_lt : C * M ^ d < (M + 1) ^ (L + d) := by
    calc C * M ^ d ≤ C * (M + 1) ^ d := Nat.mul_le_mul_left C hMd_le
      _ < (M + 1) ^ L * (M + 1) ^ d :=
          Nat.mul_lt_mul_of_pos_right hC_lt (Nat.pow_pos (by omega))
      _ = (M + 1) ^ (L + d) := (Nat.pow_add (M + 1) L d).symm
  exact (fits_of_lt_pow (k := L + d) (n := M) hprod_lt).mono hw

/-- Scaling the argument of `logWidth` by a constant factor `A` is absorbed by multiplying `k₁` by
`Nat.log 2 A + 2`. -/
theorem logWidth_const_mul_le (k₁ A M : ℕ) :
    logWidth k₁ (A * M) ≤ logWidth (k₁ * (Nat.log 2 A + 2)) M := by
  simp only [logWidth]
  suffices h : Nat.log 2 (A * M) + 1 ≤ (Nat.log 2 A + 2) * (Nat.log 2 M + 1) by nlinarith
  by_cases hAM : A * M = 0
  · rw [hAM, Nat.log_zero_right]; nlinarith
  · have hA_lt : A < 2 ^ (Nat.log 2 A + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) A
    have hM_lt : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) M
    have hprod : A * M < 2 ^ ((Nat.log 2 A + 1) + (Nat.log 2 M + 1)) := by
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_lt_of_lt hA_lt hM_lt
    have hlog : Nat.log 2 (A * M) < (Nat.log 2 A + 1) + (Nat.log 2 M + 1) :=
      (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hAM).mpr hprod
    nlinarith

/-- Raising the argument of `logWidth` to power `d ≥ 1` is absorbed by multiplying `k₁` by `d`. -/
theorem logWidth_pow_le (k₁ M d : ℕ) (hd : 1 ≤ d) :
    logWidth k₁ (M ^ d) ≤ logWidth (k₁ * d) M := by
  simp only [logWidth]
  suffices h : Nat.log 2 (M ^ d) + 1 ≤ d * (Nat.log 2 M + 1) by nlinarith
  by_cases hM0 : M = 0
  · subst hM0; rw [zero_pow (by omega), Nat.log_zero_right]; nlinarith
  · have hMd0 : M ^ d ≠ 0 := pow_ne_zero d hM0
    have hM_lt : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) M
    have hpow : M ^ d < 2 ^ (d * (Nat.log 2 M + 1)) := by
      calc M ^ d < (2 ^ (Nat.log 2 M + 1)) ^ d := Nat.pow_lt_pow_left hM_lt (by omega)
        _ = 2 ^ (d * (Nat.log 2 M + 1)) := by rw [← Nat.pow_mul, Nat.mul_comm]
    have hlog : Nat.log 2 (M ^ d) < d * (Nat.log 2 M + 1) :=
      (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hMd0).mpr hpow
    omega

/-! ### 2. Theorem 3.1: Main Hypergraph Regularization Theorem -/

private lemma fits_regularize_bound {w Cv N h : ℕ}
    (hfit : Fits w (4 * (Cv + 4) ^ (h + 2) * (N + 3) ^ (h + 2))) :
    Fits w (4 * (Cv * N + 4) ^ (h + 2)) := by
  refine hfit.of_le ?_
  have h1 : Cv * N + 4 ≤ (Cv + 4) * (N + 3) := by nlinarith
  calc 4 * (Cv * N + 4) ^ (h + 2) ≤ 4 * ((Cv + 4) * (N + 3)) ^ (h + 2) :=
        Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h1 (h + 2))
    _ = 4 * (Cv + 4) ^ (h + 2) * (N + 3) ^ (h + 2) := by rw [Nat.mul_pow]; ring

/-- Theorem 3.1 (`article.tex:248–256`): for any fixed `2 ≤ h < k` and any `h`-uniform hypergraph
`G` on `Fin N`, `G' = regularizeHypergraph hh G` satisfies:
1. for every `1 ≤ s < h`, there exists `lam` such that `G'` is `(s, lam)`-regular;
2. `G'` contains a `k`-clique (`HasPartiteClique`) if and only if `G` contains a `k`-clique;
3. `|V(G')| = f(h, k) * N` for the computable function `f(h, k) = k * h ^ (k.choose h)`;
4. `G'` is deterministically computable in time `O(|V(G')| + |E(G')|)` on `Cslib.WordRAM`. -/
theorem regularize_hypergraph_main {h k : ℕ} (hh : 2 ≤ h) (hhk : h < k) :
    (∀ (N : ℕ) (G : TauCeti.UniformHypergraph h (Fin N)) (s : ℕ), 1 ≤ s → s < h →
      ∃ lam : ℕ, (regularizeHypergraph (k := k) hh G).IsPartiteRegular s lam) ∧
    (∀ (N : ℕ) (G : TauCeti.UniformHypergraph h (Fin N)),
      (regularizeHypergraph (k := k) hh G).HasPartiteClique ↔ UniformHypergraph.HasClique G k) ∧
    (∀ N : ℕ, Fintype.card (Fin k × Fin (N * templateSize h k)) =
      (k * templateSize h k) * N) ∧
    (∃ (kW R : ℕ) (p : Program .standard R)
      (time : (Σ N : ℕ, TauCeti.UniformHypergraph h (Fin N)) → ℕ → ℕ) (C : ℕ),
      0 < kW ∧ 0 < C ∧
      p.ComputesListInTime (fun _ x ↦ encodeUniformHypergraph x.1 x.2) time
        (fun x w ↦ logWidth kW (x.1 + 3) ≤ w)
        (fun x ↦ encodePartiteHypergraph (x.1 * templateSize h k)
          (regularizeHypergraph (k := k) hh x.2)) ∧
      ∀ (x : Σ N : ℕ, TauCeti.UniformHypergraph h (Fin N)) (w : ℕ),
        logWidth kW (x.1 + 3) ≤ w →
        time x w ≤ C * (k * (x.1 * templateSize h k) +
          (regularizeHypergraph (k := k) hh x.2).edges.card + 1)) := by
  refine ⟨fun N G s _ hs ↦ (regularizeHypergraph_properties hh hhk G).2.1 s hs,
    fun N G ↦ (regularizeHypergraph_properties hh hhk G).2.2.1,
    fun N ↦ by simp [Fintype.card_prod, Fintype.card_fin]; ring, ?_⟩
  let B := templateSize h k
  let Cv := k * B
  let C_mult := 4 * (Cv + 4) ^ (h + 2)
  let kW := Nat.log 2 (C_mult + 1) + 1 + (h + 2)
  let C_step := 250 + 30 * h + (2 * h + 5) * Nat.factorial h + 4 * Cv ^ h
  let time (x : Σ N : ℕ, TauCeti.UniformHypergraph h (Fin N)) (_ : ℕ) : ℕ :=
    C_step * (Cv ^ h * x.1 ^ h + 1)
  refine ⟨kW, 20 + 2 * h, (regularizeCode h k hh).program ⟨6, by omega⟩,
    fun x w ↦ time x w + 1, C_step * Cv ^ h + 1, by dsimp [kW]; omega, by positivity, ?_, ?_⟩
  · refine Code.computesListInTime_program (regularizeCode h k hh) ⟨6, by omega⟩
      fun x w hw _ ↦ ?_
    have hfit_mult : Fits w (C_mult * (x.1 + 3) ^ (h + 2)) :=
      fits_const_mul_pow_of_logWidth (by omega : 2 ≤ x.1 + 3) hw
    have hfit_reg : Fits w (4 * (Cv * x.1 + 4) ^ (h + 2)) := fits_regularize_bound hfit_mult
    obtain ⟨y, hy_exec, hy_out, hy_len, _, hy_bnd, _⟩ := exec_regularizeCode hh hhk x.2 hfit_reg
    exact ⟨y, hy_exec, hy_out, (hfit_reg.of_le hy_bnd).of_le (by omega)⟩
  · intro x _ _
    have hpow_le := pow_le_card_edges_regularizeHypergraph hh hhk x.2
    have hCv1 : 1 ≤ Cv ^ h :=
      Nat.one_le_pow h Cv (Nat.mul_pos (by omega) (templateSize_pos (by omega) k))
    have hm1 := Nat.mul_le_mul_left (C_step * Cv ^ h) hpow_le
    have hm2 := Nat.mul_le_mul_left C_step hCv1
    dsimp only [time]
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
    have hmul_rhs : (C_step * Cv ^ h + 1) * (#(regularizeHypergraph (k := k) hh x.2).edges + 1) ≤
        (C_step * Cv ^ h + 1) * (k * (x.1 * templateSize h k) +
          #(regularizeHypergraph (k := k) hh x.2).edges + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one] at hmul_rhs
    omega

/-! ### 3. Theorem 3.2, Theorem 1.1, and Theorem 3.15: Fine-Grained Equivalences -/

/-- Monotonicity of `PartiteHypercliqueAtRate` in `γ`. -/
theorem PartiteHypercliqueAtRate.mono {h k : ℕ} {γ₁ γ₂ : ℝ}
    (H : PartiteHypercliqueAtRate h k γ₁) (hle : γ₁ ≤ γ₂) :
    PartiteHypercliqueAtRate h k γ₂ := by
  obtain ⟨kW, R, p, time, K, hkW, hK, hp, hb⟩ := H
  refine ⟨kW, R, p, time, K, hkW, hK, hp, fun x w hn hw ↦ (hb x w hn hw).trans ?_⟩
  gcongr; exact_mod_cast hn

/-- Monotonicity of `RegularPartiteHypercliqueAtRate` in `γ`. -/
theorem RegularPartiteHypercliqueAtRate.mono {h k : ℕ} {γ₁ γ₂ : ℝ}
    (H : RegularPartiteHypercliqueAtRate h k γ₁) (hle : γ₁ ≤ γ₂) :
    RegularPartiteHypercliqueAtRate h k γ₂ := by
  obtain ⟨kW, R, p, time, K, hkW, hK, hp, hb⟩ := H
  refine ⟨kW, R, p, time, K, hkW, hK, hp, fun x w hn hw ↦ (hb x w hn hw).trans ?_⟩
  gcongr; exact_mod_cast hn

/-- Monotonicity of `GeneralHypercliqueAtRate` in `γ`. -/
theorem GeneralHypercliqueAtRate.mono {h k : ℕ} {γ₁ γ₂ : ℝ}
    (H : GeneralHypercliqueAtRate h k γ₁) (hle : γ₁ ≤ γ₂) :
    GeneralHypercliqueAtRate h k γ₂ := by
  obtain ⟨kW, R, p, time, K, hkW, hK, hp, hb⟩ := H
  refine ⟨kW, R, p, time, K, hkW, hK, hp, fun x w hn hw ↦ (hb x w hn hw).trans ?_⟩
  gcongr; exact_mod_cast hn

/-- Every `k`-partite `h`-uniform `k`-clique solver at rate `γ` restricts directly to regular
`k`-partite `h`-uniform instances at rate `γ`. -/
theorem PartiteHypercliqueAtRate.toRegular {h k : ℕ} {γ : ℝ}
    (H : PartiteHypercliqueAtRate h k γ) :
    RegularPartiteHypercliqueAtRate h k γ := by
  obtain ⟨kW, R, p, time, K, hkW, hK, hp, hb⟩ := H
  refine ⟨kW, R, p, fun x w ↦ time ⟨x.n, x.graph⟩ w, K, hkW, hK,
    fun x w hw hfit ↦ hp ⟨x.n, x.graph⟩ w hw hfit,
    fun x w hn hw ↦ hb ⟨x.n, x.graph⟩ w hn hw⟩

/-- Every general `h`-uniform `k`-clique solver at rate `γ ≥ 0` solves `k`-partite `h`-uniform
`k`-clique at rate `γ` (`2 ≤ h ≤ k`). -/
theorem GeneralHypercliqueAtRate.toPartite {h k : ℕ} {γ : ℝ} (hh : 2 ≤ h) (hhk : h ≤ k)
    (_hγ : 0 ≤ γ) (H : GeneralHypercliqueAtRate h k γ) :
    PartiteHypercliqueAtRate h k γ := by
  obtain ⟨kW, R, p, time, K, hkW, hK, hp, hb⟩ := H
  obtain ⟨C_k, hCk⟩ := exists_nat_gt ((k : ℝ) ^ γ)
  have hCk_pos : 0 < max C_k 1 := by omega
  refine ⟨kW, R, p, fun x w ↦ time ⟨k * x.1, (toFinUniform x.2)⟩ w, K * max C_k 1,
    hkW, Nat.mul_pos hK hCk_pos, fun x w hw hfit ↦ ?_,
    fun x w hn hw ↦ ?_⟩
  · exact (hp ⟨k * x.1, (toFinUniform x.2)⟩ w hw hfit).congr
      (((hasClique_toFinUniform_iff x.2) k).trans (x.2.hasClique_iff_hasPartiteClique hh hhk))
  · have hk_pos : 1 ≤ k := by omega
    have h1 := hb ⟨k * x.1, (toFinUniform x.2)⟩ w (Nat.mul_le_mul hk_pos hn) hw
    refine h1.trans ?_
    dsimp only
    rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg k) (Nat.cast_nonneg x.1)]
    have hk_le : (k : ℝ) ^ γ ≤ (max C_k 1 : ℕ) :=
      hCk.le.trans (by exact_mod_cast le_max_left C_k 1)
    have hxn_pos : 0 ≤ (x.1 : ℝ) ^ γ := Real.rpow_nonneg (Nat.cast_nonneg x.1) γ
    push_cast
    calc (K : ℝ) * ((k : ℝ) ^ γ * (x.1 : ℝ) ^ γ)
        = (K : ℝ) * (k : ℝ) ^ γ * (x.1 : ℝ) ^ γ := by ring
      _ ≤ (K : ℝ) * ((max C_k 1 : ℕ) : ℝ) * (x.1 : ℝ) ^ γ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_le (Nat.cast_nonneg K)) hxn_pos
      _ = (K : ℝ) * (max (C_k : ℝ) 1) * (x.1 : ℝ) ^ γ := by push_cast; rfl

/-- Core regularization reduction: for `2 ≤ h < k` and `(h : ℝ) ≤ γ`, any regular `k`-partite
`h`-uniform `k`-clique solver at rate `γ` yields a general `h`-uniform `k`-clique solver at rate
`γ` via `composeCleanProg` + `regularizeCode`. -/
theorem RegularPartiteHypercliqueAtRate.toGeneral {h k : ℕ} {γ : ℝ} (hh : 2 ≤ h) (hhk : h < k)
    (hγ : (h : ℝ) ≤ γ) (H : RegularPartiteHypercliqueAtRate h k γ) :
    GeneralHypercliqueAtRate h k γ := by
  obtain ⟨kW_sub, r_sub, p_sub, time_sub, K_sub, hkW_sub, hK_sub, hp_sub, hb_sub⟩ := H
  let B := templateSize h k
  have hB : 0 < B := templateSize_pos (by omega) k
  let Cv := k * B
  let R := max (20 + 2 * h) r_sub
  have hR7 : 7 ≤ R := by dsimp [R]; omega
  have hr_le : r_sub ≤ R := le_max_right _ _
  have h20_le : 20 + 2 * h ≤ R := le_max_left _ _
  let red : Code .standard R := (regularizeCode h k hh).rename (Fin.castLE h20_le)
  let fullProg := composeCleanProg hR7 hr_le red ⟨6, by omega⟩ ⟨19, by omega⟩ p_sub
  let C_mult := 4 * (Cv + 4) ^ (h + 2)
  let kW_red := Nat.log 2 (C_mult + 1) + 1 + (h + 2)
  let kW_out := (h + 2) * (Nat.log 2 (Cv + 3) + 2)
  let kW_scale := kW_sub * (Nat.log 2 (Cv + 3) + 2)
  let kW := max (max kW_red kW_out) kW_scale
  let C_step := 250 + 30 * h + (2 * h + 5) * Nat.factorial h + 4 * Cv ^ h
  let C_bnd := 2 * h * Cv ^ h + 20
  let regInst (x : Σ N : ℕ, TauCeti.UniformHypergraph h (Fin N)) :
      RegularPartiteHypercliqueInstance h k :=
    { n := x.1 * B
      lam := (k - h + 1) * x.1
      graph := regularizeHypergraph (k := k) hh x.2
      isRegular := (regularizeHypergraph_properties hh hhk x.2).1 }
  let totalTime (x : Σ N : ℕ, TauCeti.UniformHypergraph h (Fin N)) (w : ℕ) : ℕ :=
    C_step * (Cv ^ h * x.1 ^ h + 1) + 6 * (C_bnd * (x.1 ^ h + 1)) + R + 12 +
      time_sub (regInst x) w
  have hexec_pipe : ∀ (x : Σ N : ℕ, TauCeti.UniformHypergraph h (Fin N)) (w v : ℕ),
      logWidth kW (x.1 + 3) ≤ w →
      (∃ n_s, Executes w p_sub (.init (encodePartiteHypergraph (x.1 * B) (regInst x).graph)) v n_s ∧
        n_s ≤ time_sub (regInst x) w) →
      ∃ n_tot, Executes w fullProg (.init (encodeUniformHypergraph x.1 x.2)) v n_tot ∧
        n_tot ≤ totalTime x w := by
    intro x w v hw ⟨n_s, hexec_s, hns_le⟩
    have hw_red : logWidth kW_red (x.1 + 3) ≤ w :=
      (logWidth_mono (le_trans (le_max_left _ _) (le_max_left _ _)) le_rfl).trans hw
    have hfit_mult : Fits w (C_mult * (x.1 + 3) ^ (h + 2)) :=
      fits_const_mul_pow_of_logWidth (by omega : 2 ≤ x.1 + 3) hw_red
    have hfit_reg : Fits w (4 * (Cv * x.1 + 4) ^ (h + 2)) := fits_regularize_bound hfit_mult
    obtain ⟨y0, ⟨n0, hn0, ey0⟩, hy0_out, hy0_len, hy0_bnd_nh, hy0_bnd_fit, hy0_zero⟩ :=
      exec_regularizeCode hh hhk x.2 hfit_reg
    have hinj := Fin.castLE_injective h20_le
    let inp0 := encodeUniformHypergraph x.1 x.2
    have ey_wide : Exec w red (.init inp0)
        (y0.extend (Fin.castLE h20_le) (.init inp0)) n0 :=
      (ey0 : Exec w (regularizeCode h k hh)
        ((Data.init inp0 : Data R).comap (Fin.castLE h20_le)) y0 n0).rename hinj
    let yR := y0.extend (Fin.castLE h20_le) (.init inp0)
    have hyR_mem : yR.mem = y0.mem := rfl
    have hyR_6 : yR.regs ⟨6, by omega⟩ = y0.regs ⟨6, by omega⟩ :=
      congrFun (congrArg Data.regs (Data.comap_extend hinj y0 _)) ⟨6, by omega⟩
    have hyR_19 : yR.regs ⟨19, by omega⟩ = y0.regs ⟨19, by omega⟩ :=
      congrFun (congrArg Data.regs (Data.comap_extend hinj y0 _)) ⟨19, by omega⟩
    let bndVal := min (C_bnd * (x.1 ^ h + 1)) (4 * (Cv * x.1 + 4) ^ (h + 2))
    obtain ⟨n_tot, hexec_tot, htot_le⟩ :=
      executes_cleanReduction (bnd := bndVal) hR7 hr_le red ⟨6, by omega⟩ ⟨19, by omega⟩ p_sub
        inp0
        (encodePartiteHypergraph (x.1 * B) (regInst x).graph)
        ⟨yR, ⟨n0, hn0, ey_wide⟩, by rw [hyR_mem, hyR_6]; exact hy0_out,
         by rw [hyR_6, hyR_19]; exact hy0_len,
         by rw [hyR_19]; exact le_min hy0_bnd_nh hy0_bnd_fit,
         by intro a ha; rw [hyR_19] at ha; rw [hyR_mem]; exact hy0_zero a ha⟩
        (hfit_reg.of_le (min_le_right _ _)) hexec_s
    have hbnd_le1 : bndVal ≤ C_bnd * (x.1 ^ h + 1) := min_le_left _ _
    exact ⟨n_tot, hexec_tot, htot_le.trans (by
      dsimp only [totalTime, C_step, C_bnd, Cv, B] at hn0 hbnd_le1 ⊢; omega)⟩
  have hw_sub_ok : ∀ (x : Σ N : ℕ, TauCeti.UniformHypergraph h (Fin N)) (w : ℕ),
      logWidth kW (x.1 + 3) ≤ w →
      logWidth kW_sub (k * (x.1 * B) + 3) ≤ w ∧
      InputFits w (encodePartiteHypergraph (x.1 * B) (regInst x).graph) := by
    intro x w hw
    have hmul_le : k * (x.1 * B) + 3 ≤ (Cv + 3) * (x.1 + 3) := by dsimp [Cv]; nlinarith
    have hw1 : logWidth kW_sub (k * (x.1 * B) + 3) ≤ w := by
      calc logWidth kW_sub (k * (x.1 * B) + 3)
          ≤ logWidth kW_sub ((Cv + 3) * (x.1 + 3)) := by simp only [logWidth]; gcongr
        _ ≤ logWidth kW_scale (x.1 + 3) := logWidth_const_mul_le kW_sub (Cv + 3) (x.1 + 3)
        _ ≤ logWidth kW (x.1 + 3) := logWidth_mono (le_max_right _ _) le_rfl
        _ ≤ w := hw
    have hw2 : logWidth (h + 2) (k * (x.1 * B) + 2) ≤ w := by
      calc logWidth (h + 2) (k * (x.1 * B) + 2)
          ≤ logWidth (h + 2) ((Cv + 3) * (x.1 + 3)) := by simp only [logWidth]; gcongr; omega
        _ ≤ logWidth kW_out (x.1 + 3) := logWidth_const_mul_le (h + 2) (Cv + 3) (x.1 + 3)
        _ ≤ logWidth kW (x.1 + 3) :=
            logWidth_mono (le_trans (le_max_right _ _) (le_max_left _ _)) le_rfl
        _ ≤ w := hw
    exact ⟨hw1, (inputFits_encodeUniformHypergraph (by omega) (k * (x.1 * B))
      (toFinUniform (regInst x).graph)).mono hw2⟩
  obtain ⟨C_Bγ, hCBγ⟩ := exists_nat_gt ((B : ℝ) ^ γ)
  let K_tot := C_step * (Cv ^ h + 1) + 12 * C_bnd + R + 13 + K_sub * max C_Bγ 1
  refine ⟨kW, R, fullProg, totalTime, K_tot,
    by dsimp [kW, kW_red]; omega,
    by dsimp [K_tot]; positivity,
    fun x w hw _ ↦ ?_,
    fun x w hn hw ↦ ?_⟩
  · obtain ⟨hw1, hf1⟩ := hw_sub_ok x w hw
    obtain ⟨v, n_s, hexec_s, hns_le, hv_le, hv_iff⟩ := hp_sub (regInst x) w hw1 hf1
    obtain ⟨n_tot, hexec_tot, htot_le⟩ := hexec_pipe x w v hw ⟨n_s, hexec_s, hns_le⟩
    exact ⟨v, n_tot, hexec_tot, htot_le, hv_le,
      hv_iff.trans (regularizeHypergraph_properties hh hhk x.2).2.2.1⟩
  · obtain ⟨hw1, _⟩ := hw_sub_ok x w hw
    have hsub_t := hb_sub (regInst x) w (Nat.mul_le_mul hn hB) hw1
    have hx_ge1 : (1 : ℝ) ≤ (x.1 : ℝ) := by exact_mod_cast hn
    have hxh_le_γ : ((x.1 ^ h : ℕ) : ℝ) ≤ (x.1 : ℝ) ^ γ := by
      rw [Nat.cast_pow, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hx_ge1 hγ
    have h1_le_γ : (1 : ℝ) ≤ (x.1 : ℝ) ^ γ := by
      have : (1 : ℝ) = (x.1 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero _).symm
      rw [this]
      exact Real.rpow_le_rpow_of_exponent_le hx_ge1 (le_trans (Nat.cast_nonneg h) hγ)
    have hsub_scale : (time_sub (regInst x) w : ℝ) ≤
        ((K_sub * max C_Bγ 1 : ℕ) : ℝ) * (x.1 : ℝ) ^ γ := by
      refine hsub_t.trans ?_
      dsimp only [regInst]
      rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg x.1) (Nat.cast_nonneg B)]
      have hB_le : (B : ℝ) ^ γ ≤ ((max C_Bγ 1 : ℕ) : ℝ) :=
        hCBγ.le.trans (by exact_mod_cast le_max_left C_Bγ 1)
      have hxγ_nn : 0 ≤ (x.1 : ℝ) ^ γ := Real.rpow_nonneg (Nat.cast_nonneg x.1) γ
      push_cast
      calc (K_sub : ℝ) * ((x.1 : ℝ) ^ γ * (B : ℝ) ^ γ)
          = (K_sub : ℝ) * (B : ℝ) ^ γ * (x.1 : ℝ) ^ γ := by ring
        _ ≤ (K_sub : ℝ) * max (C_Bγ : ℝ) 1 * (x.1 : ℝ) ^ γ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by simpa using hB_le) (Nat.cast_nonneg K_sub)) hxγ_nn
    have hpre_nat : C_step * (Cv ^ h * x.1 ^ h + 1) + 6 * (C_bnd * (x.1 ^ h + 1)) + R + 12 ≤
        (C_step * (Cv ^ h + 1) + 12 * C_bnd + R + 13) * x.1 ^ h := by
      have : 1 ≤ x.1 ^ h := Nat.one_le_pow h x.1 hn
      nlinarith
    have hpre_real : ((C_step * (Cv ^ h * x.1 ^ h + 1) +
        6 * (C_bnd * (x.1 ^ h + 1)) + R + 12 : ℕ) : ℝ) ≤
        ((C_step * (Cv ^ h + 1) + 12 * C_bnd + R + 13 : ℕ) : ℝ) * (x.1 : ℝ) ^ γ := by
      have hcast : ((C_step * (Cv ^ h * x.1 ^ h + 1) +
          6 * (C_bnd * (x.1 ^ h + 1)) + R + 12 : ℕ) : ℝ) ≤
          ((C_step * (Cv ^ h + 1) + 12 * C_bnd + R + 13 : ℕ) : ℝ) * ((x.1 ^ h : ℕ) : ℝ) := by
        exact_mod_cast hpre_nat
      exact hcast.trans (mul_le_mul_of_nonneg_left hxh_le_γ (Nat.cast_nonneg _))
    dsimp only [totalTime, K_tot]
    push_cast at hpre_real hsub_scale ⊢
    linarith

/-- Theorem 3.2 & Theorem 1.1 (`article.tex:124–126, 258–260`): for `2 ≤ h < k` and `(h : ℝ) ≤ γ`,
`k`-partite `h`-uniform `k`-clique detection is solvable at rate `γ` if and only if regular
`k`-partite `h`-uniform `k`-clique detection is solvable at rate `γ`. -/
theorem partiteHypercliqueAtRate_iff_regular {h k : ℕ} {γ : ℝ} (hh : 2 ≤ h) (hhk : h < k)
    (hγ : (h : ℝ) ≤ γ) :
    PartiteHypercliqueAtRate h k γ ↔ RegularPartiteHypercliqueAtRate h k γ :=
  ⟨fun H ↦ H.toRegular,
   fun H ↦ (H.toGeneral hh hhk hγ).toPartite hh hhk.le (le_trans (Nat.cast_nonneg h) hγ)⟩

/-- General vs. regular `k`-partite equivalence (`Theorem 3.2` / `Section 3`): for `2 ≤ h < k` and
`(h : ℝ) ≤ γ`, `GeneralHypercliqueAtRate h k γ ↔ RegularPartiteHypercliqueAtRate h k γ`. -/
theorem generalHypercliqueAtRate_iff_regular {h k : ℕ} {γ : ℝ} (hh : 2 ≤ h) (hhk : h < k)
    (hγ : (h : ℝ) ≤ γ) :
    GeneralHypercliqueAtRate h k γ ↔ RegularPartiteHypercliqueAtRate h k γ :=
  ⟨fun H ↦ (H.toPartite hh hhk.le (le_trans (Nat.cast_nonneg h) hγ)).toRegular,
   fun H ↦ H.toGeneral hh hhk hγ⟩

/-- Fine-grained hypothesis equivalence (`Theorem 1.1` & `Theorem 3.2`): for all `2 ≤ h < k`,
`PartiteHypercliqueConjecture h k ↔ RegularPartiteHypercliqueConjecture h k`. -/
theorem partiteHypercliqueConjecture_iff_regular {h k : ℕ} (hh : 2 ≤ h) (hhk : h < k) :
    PartiteHypercliqueConjecture h k ↔ RegularPartiteHypercliqueConjecture h k := by
  constructor
  · intro hPart ε hε hReg
    by_cases hh2 : h = 2
    · subst hh2
      by_cases hlt2 : hypercliqueTargetExp 2 k - ε < 2
      · exact not_regularPartiteHypercliqueAtRate_two_of_lt_two hhk hlt2 hReg
      · have hge2 : (2 : ℝ) ≤ hypercliqueTargetExp 2 k - ε := le_of_not_gt hlt2
        exact hPart ε hε ((partiteHypercliqueAtRate_iff_regular (by decide) hhk hge2).mpr hReg)
    · have hh3 : 3 ≤ h := by omega
      have htarget : hypercliqueTargetExp h k = (k : ℝ) := ite_eq_right hh2
      let ε' := min ε (1 / 2 : ℝ)
      have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
      have hge_h : (h : ℝ) ≤ hypercliqueTargetExp h k - ε' := by
        rw [htarget]
        have hkh : (h : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hhk
        have hε'_le : ε' ≤ 1 / 2 := min_le_right _ _
        linarith
      have hReg' : RegularPartiteHypercliqueAtRate h k (hypercliqueTargetExp h k - ε') :=
        hReg.mono (by have := min_le_left ε (1 / 2); linarith)
      exact hPart ε' hε'_pos ((partiteHypercliqueAtRate_iff_regular hh hhk hge_h).mpr hReg')
  · intro hReg ε hε hPart
    exact hReg ε hε hPart.toRegular

/-- Equivalence between the general (unpartite) and `k`-partite `$h$-Uniform $k$-Hyperclique
Hypotheses` for all `2 ≤ h < k`. -/
theorem generalHypercliqueConjecture_iff_partite {h k : ℕ} (hh : 2 ≤ h) (hhk : h < k) :
    GeneralHypercliqueConjecture h k ↔ PartiteHypercliqueConjecture h k := by
  rw [partiteHypercliqueConjecture_iff_regular hh hhk]
  constructor
  · intro hGen ε hε hReg
    by_cases hh2 : h = 2
    · subst hh2
      by_cases hlt2 : hypercliqueTargetExp 2 k - ε < 2
      · exact not_regularPartiteHypercliqueAtRate_two_of_lt_two hhk hlt2 hReg
      · exact hGen ε hε (hReg.toGeneral (by decide) hhk (le_of_not_gt hlt2))
    · have htarget : hypercliqueTargetExp h k = (k : ℝ) := ite_eq_right hh2
      let ε' := min ε (1 / 2 : ℝ)
      have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
      have hge_h : (h : ℝ) ≤ hypercliqueTargetExp h k - ε' := by
        rw [htarget]
        have hkh : (h : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hhk
        have hε'_le : ε' ≤ 1 / 2 := min_le_right _ _
        linarith
      have hReg' := hReg.mono (by have := min_le_left ε (1 / 2); linarith :
        hypercliqueTargetExp h k - ε ≤ hypercliqueTargetExp h k - ε')
      exact hGen ε' hε'_pos (hReg'.toGeneral hh hhk hge_h)
  · intro hReg ε hε hGen
    by_cases hγ0 : 0 ≤ hypercliqueTargetExp h k - ε
    · exact hReg ε hε (hGen.toPartite hh hhk.le hγ0).toRegular
    · have hge_h : (h : ℝ) ≤ hypercliqueTargetExp h k := by
        by_cases hh2 : h = 2
        · subst hh2
          rw [hypercliqueTargetExp_two]
          have hω := two_le_matMulOmega_and_le_three.1
          have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hhk
          nlinarith
        · rw [hypercliqueTargetExp_of_ne_two hh2]
          exact_mod_cast hhk.le
      have hGen0 : GeneralHypercliqueAtRate h k (h : ℝ) := by
        obtain ⟨kW, R, p, time, K, hkW, hK, hp, hb⟩ := hGen
        refine ⟨kW, R, p, time, K, hkW, hK, hp, fun x w hn hw ↦ (hb x w hn hw).trans ?_⟩
        gcongr
        · exact_mod_cast hn
        · have : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
          linarith
      exact hReg 1 (by norm_num)
        (by
          by_cases hh2 : h = 2
          · subst hh2
            have hω := two_le_matMulOmega_and_le_three.1
            have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hhk
            by_cases hlt : hypercliqueTargetExp 2 k - 1 < 2
            · exfalso
              exact not_regularPartiteHypercliqueAtRate_two_of_lt_two hhk
                (by norm_num : (1 : ℝ) < 2)
                ((hGen.mono (by linarith : hypercliqueTargetExp 2 k - ε ≤ 1)).toPartite
                  (by decide) hhk.le (by norm_num)).toRegular
            · exact ((hGen0.toPartite (by decide) hhk.le (by norm_num)).toRegular).mono
                (le_of_not_gt hlt)
          · have htarget : hypercliqueTargetExp h k = (k : ℝ) := ite_eq_right hh2
            have hkh : (h : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hhk
            exact ((hGen0.toPartite hh hhk.le (by positivity)).toRegular).mono
              (by rw [htarget]; linarith))

private lemma choose_le_succ_pow : ∀ n k : ℕ, n.choose k ≤ (n + 1) ^ k
  | 0, 0 => by simp
  | 0, _ + 1 => by simp
  | _ + 1, 0 => by simp
  | n + 1, k + 1 => by
    rw [Nat.choose_succ_succ, pow_succ]
    have h1 := choose_le_succ_pow n k
    have h2 := choose_le_succ_pow n (k + 1)
    have h3 : (n + 1) ^ k ≤ (n + 1 + 1) ^ k := Nat.pow_le_pow_left (by omega) k
    have h4 : (n + 1) ^ (k + 1) ≤ (n + 1 + 1) ^ k * (n + 1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul_right (n + 1) h3
    calc n.choose k + n.choose (k + 1)
        ≤ (n + 1) ^ k + (n + 1) ^ (k + 1) := Nat.add_le_add h1 h2
      _ ≤ (n + 1 + 1) ^ k + (n + 1 + 1) ^ k * (n + 1) := Nat.add_le_add h3 h4
      _ = (n + 1 + 1) ^ k * (n + 1 + 1) := by ring

private lemma cliqueCount_le_choose {h N k : ℕ} (G : TauCeti.UniformHypergraph h (Fin N)) :
    UniformHypergraph.cliqueCount G k ≤ N.choose k := by
  classical
  rw [UniformHypergraph.cliqueCount_eq_card_filter]
  have hsub : @Finset.filter (Finset (Fin N)) (UniformHypergraph.IsNClique G k)
      (Classical.decPred _) Finset.univ ⊆ (Finset.univ : Finset (Fin N)).powersetCard k := by
    intro S hS
    have hclq := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hS).2
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hclq.1⟩
  exact (Finset.card_le_card hsub).trans_eq (by simp [Finset.card_powersetCard])

/-- Theorem 3.15 (`article.tex:424–426`): for `2 ≤ h < k` and `(h : ℝ) ≤ γ`, counting `k`-cliques
in general `h`-uniform hypergraphs is solvable at rate `γ` if and only if counting `k`-cliques in
regular `k`-partite `h`-uniform hypergraphs is solvable at rate `γ`. -/
theorem generalHypercliqueCountAtRate_iff_regular {h k : ℕ} {γ : ℝ} (hh : 2 ≤ h) (hhk : h < k)
    (hγ : (h : ℝ) ≤ γ) :
    GeneralHypercliqueCountAtRate h k γ ↔ RegularPartiteHypercliqueCountAtRate h k γ := by
  constructor
  · rintro ⟨kW, R, p, time, K, hkW, hK, hp, hb⟩
    obtain ⟨C_k, hCk⟩ := exists_nat_gt ((k : ℝ) ^ γ)
    refine ⟨kW, R, p, fun x w ↦ time ⟨k * x.n, (toFinUniform x.graph)⟩ w, K * max C_k 1,
      hkW, Nat.mul_pos hK (by omega), fun x w hw hfit ↦ ?_, fun x w hn hw ↦ ?_⟩
    · dsimp only
      rw [← (cliqueCount_toFinUniform x.graph) k]
      exact hp ⟨k * x.n, (toFinUniform x.graph)⟩ w hw hfit
    · have hk_pos : 1 ≤ k := by omega
      refine (hb ⟨k * x.n, (toFinUniform x.graph)⟩ w (Nat.mul_le_mul hk_pos hn) hw).trans ?_
      dsimp only
      rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg k) (Nat.cast_nonneg x.n)]
      have hk_le : (k : ℝ) ^ γ ≤ (max C_k 1 : ℕ) :=
        hCk.le.trans (by exact_mod_cast le_max_left C_k 1)
      have hxn_nn : 0 ≤ (x.n : ℝ) ^ γ := Real.rpow_nonneg (Nat.cast_nonneg x.n) γ
      push_cast
      calc (K : ℝ) * ((k : ℝ) ^ γ * (x.n : ℝ) ^ γ)
          = (K : ℝ) * (k : ℝ) ^ γ * (x.n : ℝ) ^ γ := by ring
        _ ≤ (K : ℝ) * max (C_k : ℝ) 1 * (x.n : ℝ) ^ γ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by simpa using hk_le) (Nat.cast_nonneg K)) hxn_nn
  · rintro ⟨kW_sub, r_sub, p_sub, time_sub, K_sub, hkW_sub, hK_sub, hp_sub, hb_sub⟩
    let B := templateSize h k
    have hB : 0 < B := templateSize_pos (by omega) k
    let Cv := k * B
    let D := Nat.factorial k * B
    have hD_pos : 0 < D := Nat.mul_pos (Nat.factorial_pos k) hB
    let R := max (20 + 2 * h) (max r_sub 8)
    have hR7 : 7 ≤ R := by dsimp [R]; omega
    have hr_le : r_sub ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
    have h20_le : 20 + 2 * h ≤ R := le_max_left _ _
    let pre : Code .standard R := (regularizeCode h k hh).rename (Fin.castLE h20_le)
    let resReg : Fin R := ⟨0, by omega⟩
    let tmpReg : Fin R := ⟨1, by omega⟩
    let ansReg : Fin R := ⟨2, by omega⟩
    let post : Code .standard R :=
      .seq (.op (.const tmpReg D)) (.op (.bin .div ansReg resReg tmpReg))
    let fullProg := composeCleanScalarPipe hR7 hr_le pre ⟨6, by omega⟩ ⟨19, by omega⟩
      p_sub resReg post ansReg
    let C_mult := max (4 * (Cv + 4) ^ (h + 2)) D
    let kW_red := Nat.log 2 (C_mult + 1) + 1 + max (h + 2) (k + 2)
    let kW_out := (h + 2) * (Nat.log 2 (Cv + 3) + 2)
    let kW_scale := kW_sub * (Nat.log 2 (Cv + 3) + 2)
    let kW := max (max kW_red kW_out) kW_scale
    let C_step := 250 + 30 * h + (2 * h + 5) * Nat.factorial h + 4 * Cv ^ h
    let C_bnd := 2 * h * Cv ^ h + 20
    let regInst (x : Σ N : ℕ, TauCeti.UniformHypergraph h (Fin N)) :
        RegularPartiteHypercliqueInstance h k :=
      { n := x.1 * B
        lam := (k - h + 1) * x.1
        graph := regularizeHypergraph (k := k) hh x.2
        isRegular := (regularizeHypergraph_properties hh hhk x.2).1 }
    let totalTime (x : Σ N : ℕ, TauCeti.UniformHypergraph h (Fin N)) (w : ℕ) : ℕ :=
      C_step * (Cv ^ h * x.1 ^ h + 1) + 6 * (C_bnd * (x.1 ^ h + 1)) + R + 17 +
        time_sub (regInst x) w
    obtain ⟨C_Bγ, hCBγ⟩ := exists_nat_gt ((B : ℝ) ^ γ)
    let K_tot := C_step * (Cv ^ h + 1) + 12 * C_bnd + R + 18 + K_sub * max C_Bγ 1
    refine ⟨kW, R, fullProg, totalTime, K_tot,
      by dsimp [kW, kW_red]; omega, by dsimp [K_tot]; positivity,
      fun x w hw _ ↦ ?_, fun x w hn hw ↦ ?_⟩
    · have hw_red : logWidth kW_red (x.1 + 3) ≤ w :=
        (logWidth_mono (le_trans (le_max_left _ _) (le_max_left _ _)) le_rfl).trans hw
      have hfit_mult : Fits w (C_mult * (x.1 + 3) ^ max (h + 2) (k + 2)) :=
        fits_const_mul_pow_of_logWidth (by omega : 2 ≤ x.1 + 3) hw_red
      have hpow_h2 : (x.1 + 3) ^ (h + 2) ≤ (x.1 + 3) ^ max (h + 2) (k + 2) :=
        Nat.pow_le_pow_right (by omega) (le_max_left _ _)
      have hfit_reg : Fits w (4 * (Cv * x.1 + 4) ^ (h + 2)) :=
        fits_regularize_bound (hfit_mult.of_le (Nat.mul_le_mul (le_max_left _ _) hpow_h2))
      have hfit_D : Fits w D := hfit_mult.of_le (by
        have : 1 ≤ (x.1 + 3) ^ max (h + 2) (k + 2) := Nat.one_le_pow _ _ (by omega)
        calc D = D * 1 := (mul_one D).symm
          _ ≤ C_mult * (x.1 + 3) ^ max (h + 2) (k + 2) :=
              Nat.mul_le_mul (le_max_right _ _) this)
      have hmul_le : k * (x.1 * B) + 3 ≤ (Cv + 3) * (x.1 + 3) := by dsimp [Cv]; nlinarith
      have hw1 : logWidth kW_sub (k * (x.1 * B) + 3) ≤ w := by
        calc logWidth kW_sub (k * (x.1 * B) + 3)
            ≤ logWidth kW_sub ((Cv + 3) * (x.1 + 3)) := by simp only [logWidth]; gcongr
          _ ≤ logWidth kW_scale (x.1 + 3) := logWidth_const_mul_le kW_sub (Cv + 3) (x.1 + 3)
          _ ≤ logWidth kW (x.1 + 3) := logWidth_mono (le_max_right _ _) le_rfl
          _ ≤ w := hw
      have hw2 : logWidth (h + 2) (k * (x.1 * B) + 2) ≤ w := by
        calc logWidth (h + 2) (k * (x.1 * B) + 2)
            ≤ logWidth (h + 2) ((Cv + 3) * (x.1 + 3)) := by simp only [logWidth]; gcongr; omega
          _ ≤ logWidth kW_out (x.1 + 3) := logWidth_const_mul_le (h + 2) (Cv + 3) (x.1 + 3)
          _ ≤ logWidth kW (x.1 + 3) :=
              logWidth_mono (le_trans (le_max_right _ _) (le_max_left _ _)) le_rfl
          _ ≤ w := hw
      have hfit_sub : InputFits w (encodePartiteHypergraph (x.1 * B) (regInst x).graph) :=
        (inputFits_encodeUniformHypergraph (by omega) (k * (x.1 * B))
          (toFinUniform (regInst x).graph)).mono hw2
      obtain ⟨n_s, hexec_s, hns_le⟩ := hp_sub (regInst x) w hw1 hfit_sub
      obtain ⟨y0, ⟨n0, hn0, ey0⟩, hy0_out, hy0_len, hy0_bnd_nh, hy0_bnd_fit, hy0_zero⟩ :=
        exec_regularizeCode hh hhk x.2 hfit_reg
      have hinj := Fin.castLE_injective h20_le
      let inp0 := encodeUniformHypergraph x.1 x.2
      have ey_wide : Exec w pre (.init inp0)
          (y0.extend (Fin.castLE h20_le) (.init inp0)) n0 :=
        (ey0 : Exec w (regularizeCode h k hh)
          ((Data.init inp0 : Data R).comap (Fin.castLE h20_le)) y0 n0).rename hinj
      let yR := y0.extend (Fin.castLE h20_le) (.init inp0)
      have hyR_mem : yR.mem = y0.mem := rfl
      have hyR_6 : yR.regs ⟨6, by omega⟩ = y0.regs ⟨6, by omega⟩ :=
        congrFun (congrArg Data.regs (Data.comap_extend hinj y0 _)) ⟨6, by omega⟩
      have hyR_19 : yR.regs ⟨19, by omega⟩ = y0.regs ⟨19, by omega⟩ :=
        congrFun (congrArg Data.regs (Data.comap_extend hinj y0 _)) ⟨19, by omega⟩
      let bndVal := min (C_bnd * (x.1 ^ h + 1)) (4 * (Cv * x.1 + 4) ^ (h + 2))
      have hcnt_eq := (regularizeHypergraph_properties hh hhk x.2).2.2.2.1
      have hdiv_cnt : (D * UniformHypergraph.cliqueCount x.2 k) / D =
          UniformHypergraph.cliqueCount x.2 k := Nat.mul_div_cancel_left _ hD_pos
      obtain ⟨n_tot, hexec_tot, htot_le⟩ :=
        executes_cleanScalarPipe (bnd := bndVal) (T_post := 2)
          (ans := UniformHypergraph.cliqueCount x.2 k)
          hR7 hr_le pre ⟨6, by omega⟩ ⟨19, by omega⟩ p_sub resReg post ansReg
          inp0
          (encodePartiteHypergraph (x.1 * B) (regInst x).graph)
          ⟨yR, ⟨n0, hn0, ey_wide⟩, by rw [hyR_mem, hyR_6]; exact hy0_out,
           by rw [hyR_6, hyR_19]; exact hy0_len,
           by rw [hyR_19]; exact le_min hy0_bnd_nh hy0_bnd_fit,
           by intro a ha; rw [hyR_19] at ha; rw [hyR_mem]; exact hy0_zero a ha⟩
          (hfit_reg.of_le (min_le_right _ _)) hexec_s
          (fun z hz_res ↦ by
            let z1 := z.set tmpReg D
            have e1 : Exec (B := .standard) w (.op (.const tmpReg D)) z z1 1 := Exec.const hfit_D
            have hne_rt : resReg ≠ tmpReg := fun hEq ↦ Nat.zero_ne_one (congrArg Fin.val hEq)
            have hz1_res : z1.regs resReg = D * UniformHypergraph.cliqueCount x.2 k := by
              rw [Data.set_regs, Function.update_of_ne hne_rt, hz_res]
              exact hcnt_eq
            have hz1_tmp : z1.regs tmpReg = D := by simp [z1]
            have hquo_eq : BinOp.div.eval (z1.regs resReg) (z1.regs tmpReg) =
                UniformHypergraph.cliqueCount x.2 k := by
              simp [BinOp.eval, hz1_res, hz1_tmp, hdiv_cnt]
            have hfit_cnt : Fits w (UniformHypergraph.cliqueCount x.2 k) := by
              refine hfit_mult.of_le ?_
              have h1 := (cliqueCount_le_choose x.2).trans (choose_le_succ_pow x.1 k)
              have h2 : (x.1 + 1) ^ k ≤ (x.1 + 3) ^ max (h + 2) (k + 2) :=
                (Nat.pow_le_pow_left (by omega) k).trans
                  (Nat.pow_le_pow_right (by omega)
                    (le_trans (by omega : k ≤ k + 2) (le_max_right _ _)))
              have hC1 : 1 ≤ C_mult := le_trans (by omega : 1 ≤ D) (le_max_right _ _)
              calc UniformHypergraph.cliqueCount x.2 k
                  ≤ (x.1 + 3) ^ max (h + 2) (k + 2) := h1.trans h2
                _ = 1 * (x.1 + 3) ^ max (h + 2) (k + 2) := (one_mul _).symm
                _ ≤ C_mult * (x.1 + 3) ^ max (h + 2) (k + 2) := Nat.mul_le_mul_right _ hC1
            have e2 : Exec w (.op (.bin .div ansReg resReg tmpReg)) z1
                (z1.set ansReg (BinOp.div.eval (z1.regs resReg) (z1.regs tmpReg))) 1 :=
              Exec.bin (hquo_eq ▸ hfit_cnt)
            exact ⟨_, (e1.seq e2).within, by simpa using hquo_eq⟩)
      have hbnd_le1 : bndVal ≤ C_bnd * (x.1 ^ h + 1) := min_le_left _ _
      exact ⟨n_tot, hexec_tot, htot_le.trans (by
        dsimp only [totalTime, C_step, C_bnd, Cv, B] at hn0 hbnd_le1 ⊢; omega)⟩
    · have hmul_le : k * (x.1 * B) + 3 ≤ (Cv + 3) * (x.1 + 3) := by dsimp [Cv]; nlinarith
      have hw1 : logWidth kW_sub (k * (x.1 * B) + 3) ≤ w := by
        calc logWidth kW_sub (k * (x.1 * B) + 3)
            ≤ logWidth kW_sub ((Cv + 3) * (x.1 + 3)) := by simp only [logWidth]; gcongr
          _ ≤ logWidth kW_scale (x.1 + 3) := logWidth_const_mul_le kW_sub (Cv + 3) (x.1 + 3)
          _ ≤ logWidth kW (x.1 + 3) := logWidth_mono (le_max_right _ _) le_rfl
          _ ≤ w := hw
      have hsub_t := hb_sub (regInst x) w (Nat.mul_le_mul hn hB) hw1
      have hx_ge1 : (1 : ℝ) ≤ (x.1 : ℝ) := by exact_mod_cast hn
      have hxh_le_γ : ((x.1 ^ h : ℕ) : ℝ) ≤ (x.1 : ℝ) ^ γ := by
        rw [Nat.cast_pow, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hx_ge1 hγ
      have hsub_scale : (time_sub (regInst x) w : ℝ) ≤
          ((K_sub * max C_Bγ 1 : ℕ) : ℝ) * (x.1 : ℝ) ^ γ := by
        refine hsub_t.trans ?_
        dsimp only [regInst]
        rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg x.1) (Nat.cast_nonneg B)]
        have hB_le : (B : ℝ) ^ γ ≤ ((max C_Bγ 1 : ℕ) : ℝ) :=
          hCBγ.le.trans (by exact_mod_cast le_max_left C_Bγ 1)
        have hxγ_nn : 0 ≤ (x.1 : ℝ) ^ γ := Real.rpow_nonneg (Nat.cast_nonneg x.1) γ
        push_cast
        calc (K_sub : ℝ) * ((x.1 : ℝ) ^ γ * (B : ℝ) ^ γ)
            = (K_sub : ℝ) * (B : ℝ) ^ γ * (x.1 : ℝ) ^ γ := by ring
          _ ≤ (K_sub : ℝ) * max (C_Bγ : ℝ) 1 * (x.1 : ℝ) ^ γ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (by simpa using hB_le) (Nat.cast_nonneg K_sub)) hxγ_nn
      have hpre_nat : C_step * (Cv ^ h * x.1 ^ h + 1) + 6 * (C_bnd * (x.1 ^ h + 1)) + R + 17 ≤
          (C_step * (Cv ^ h + 1) + 12 * C_bnd + R + 18) * x.1 ^ h := by
        have : 1 ≤ x.1 ^ h := Nat.one_le_pow h x.1 hn
        nlinarith
      have hpre_real : ((C_step * (Cv ^ h * x.1 ^ h + 1) +
          6 * (C_bnd * (x.1 ^ h + 1)) + R + 17 : ℕ) : ℝ) ≤
          ((C_step * (Cv ^ h + 1) + 12 * C_bnd + R + 18 : ℕ) : ℝ) * (x.1 : ℝ) ^ γ := by
        have hcast : ((C_step * (Cv ^ h * x.1 ^ h + 1) +
            6 * (C_bnd * (x.1 ^ h + 1)) + R + 17 : ℕ) : ℝ) ≤
            ((C_step * (Cv ^ h + 1) + 12 * C_bnd + R + 18 : ℕ) : ℝ) * ((x.1 ^ h : ℕ) : ℝ) := by
          exact_mod_cast hpre_nat
        exact hcast.trans (mul_le_mul_of_nonneg_left hxh_le_γ (Nat.cast_nonneg _))
      dsimp only [totalTime, K_tot]
      push_cast at hpre_real hsub_scale ⊢
      linarith

/-! ### 4. Concrete Non-Degenerate Regularization Witnesses -/

/-- Non-degenerate concrete witness for `h = 2, k = 3, N = 3`: regularizing `K₃` produces a
`6`-regular `3`-partite graph on `3 × 24 = 72` vertices containing `48` partite `3`-cliques. -/
theorem regularize_witness_h2_k3 :
    let G' := regularizeHypergraph (h := 2) (k := 3) (by decide)
      (TauCeti.UniformHypergraph.complete 2 (Fin 3))
    G'.IsRegular 6 ∧ G'.HasPartiteClique ∧
      UniformHypergraph.cliqueCount G'.toUniformHypergraph 3 = 48 := by
  intro G'
  have hp := regularizeHypergraph_properties (h := 2) (k := 3) (by decide) (by decide)
    (TauCeti.UniformHypergraph.complete 2 (Fin 3))
  have hcnt_K3 : UniformHypergraph.cliqueCount (TauCeti.UniformHypergraph.complete 2 (Fin 3)) 3 =
      1 := by
    rw [UniformHypergraph.cliqueCount_complete]; decide
  have hclq_K3 : UniformHypergraph.HasClique (TauCeti.UniformHypergraph.complete 2 (Fin 3)) 3 :=
    (UniformHypergraph.cliqueCount_pos_iff_hasClique _ 3).mp (by omega)
  refine ⟨by simpa using hp.1, hp.2.2.1.mpr hclq_K3, ?_⟩
  have hc := hp.2.2.2.1
  have hf3 : Nat.factorial 3 = 6 := rfl
  rw [hcnt_K3, hf3] at hc
  simpa [templateSize_eq] using hc

/-- Non-degenerate concrete witness for `h = 3, k = 4, N = 4`: regularizing `K₄³` produces an
`8`-regular (and `(1, lam₁)`-regular) `4`-partite `3`-uniform hypergraph on `4 × 324 = 1296`
vertices containing `1944` partite `4`-cliques. -/
theorem regularize_witness_h3_k4 :
    let G' := regularizeHypergraph (h := 3) (k := 4) (by decide)
      (TauCeti.UniformHypergraph.complete 3 (Fin 4))
    G'.IsRegular 8 ∧ (∃ lam₁, G'.IsPartiteRegular 1 lam₁) ∧ G'.HasPartiteClique ∧
      UniformHypergraph.cliqueCount G'.toUniformHypergraph 4 = 1944 := by
  intro G'
  have hp := regularizeHypergraph_properties (h := 3) (k := 4) (by decide) (by decide)
    (TauCeti.UniformHypergraph.complete 3 (Fin 4))
  have hcnt_K4 : UniformHypergraph.cliqueCount (TauCeti.UniformHypergraph.complete 3 (Fin 4)) 4 =
      1 := by
    rw [UniformHypergraph.cliqueCount_complete]; decide
  have hclq_K4 : UniformHypergraph.HasClique (TauCeti.UniformHypergraph.complete 3 (Fin 4)) 4 :=
    (UniformHypergraph.cliqueCount_pos_iff_hasClique _ 4).mp (by omega)
  refine ⟨by simpa using hp.1, hp.2.1 1 (by decide), hp.2.2.1.mpr hclq_K4, ?_⟩
  have hc := hp.2.2.2.1
  have hf4 : Nat.factorial 4 = 24 := rfl
  rw [hcnt_K4, hf4] at hc
  simpa [templateSize_eq] using hc

end Papers.arxiv_2505_17314

end
