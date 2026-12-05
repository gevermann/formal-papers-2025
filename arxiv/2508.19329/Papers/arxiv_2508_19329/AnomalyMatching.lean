module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Gioia, Anton A. Burkov, Taylor L.
   Hughes, "No-go theorem for single time-reversal invariant symmetry-protected Dirac fermions
   in 3+1d", arXiv:2508.19329 (v1), https://arxiv.org/abs/2508.19329. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19329.AnomalyForms
public import Papers.arxiv_2508_19329.FreeFermionNoGo
public import Papers.arxiv_2508_19329.SymmetryProtection
import Papers.arxiv_2508_19329.AnomalyWitnesses
import TauCeti.Topology.Circle.Degree
import Mathlib.Tactic.FinCases

/-!
# Anomaly Matching, Nielsen–Ninomiya, and the Single-Dirac No-Go Theorems

Formalization of the headline anomaly-matching no-go theorems of `arXiv:2508.19329v1` under
standard Lean axioms:

1. **Continuous `U(1)` winding classification & Nielsen–Ninomiya in 3+1d** (`sec:NNthm`,
   `eq:nontrivialwrapping`, `arxiv.tex:303–305`): every continuous homomorphism `Circle →* Circle`
   is a power map `z ↦ z ^ q` (`q : ℤ`); vanishing of the pulled-back 4+1d Weyl Chern–Simons
   anomaly (or its 3+1d boundary gauge variation) forces `q = 0`, leaving the single Weyl fermion
   fine-tuned.
2. **Case 1 No-Go & Corollaries (`sec:case1symm`–`sec:nogo`, `thm:nodirac`, `thm:noweyl`)**:
   assembling internal, `ℤ_{2N}`/odd point-group, and `ℤ` crystalline obstructions to prove that
   every Case 1 single Dirac node preserves `M₁ = sym2Mass ![1, 0, 0, 0, 0, 0]` (`thm:nodirac`),
   and that a single TR-invariant pair of Weyl nodes at distinct momenta cannot exist even as a
   fine-tuned system (`thm:noweyl`).
3. **Case 2 Chern Insulator Pump & Theorem 1 (`sec:case2`, `thm:1`, `arxiv.tex:118–121`)**:
   combining the normalizer `Pin⁻(2)` vortex-step analysis with the `|d · k| ≠ 1` Chern-pump
   obstruction (`eq:gaugequant` vs `eq:phiIR`) into the unified single-Dirac no-go theorem, plus
   an explicit non-vacuity witness on `(U(1)_V ⋊ ℤ₄^T) ⧸ ℤ₂`.
-/

public section

namespace Papers.arxiv_2508_19329

open Complex Matrix TauCeti
open scoped Manifold ContDiff

/-! ## 1. Continuous `Circle` Winding Classification and Nielsen–Ninomiya in 3+1d (`sec:NNthm`) -/

section NielsenNinomiya

/-- Every continuous group homomorphism `ρ : Circle →* Circle` is a power map `z ↦ z ^ q` for a
unique integer winding number `q : ℤ` (`eq:nontrivialwrapping`, `arxiv.tex:246–249`). -/
theorem continuous_circle_hom_eq_zpow (ρ : Circle →* Circle) (hρ : Continuous ρ) :
    ∃! q : ℤ, ∀ θ : ℝ, ρ (Circle.exp θ) = Circle.exp (q * θ) := by
  let γ : Path (1 : Circle) 1 := (Circle.expLoop.map hρ).cast (map_one ρ).symm (map_one ρ).symm
  obtain ⟨θ, hθ⟩ := Circle.exists_lift γ
  let q : ℤ := Circle.degree γ
  have hθ01 : θ 1 - θ 0 = q * (2 * Real.pi) := Circle.sub_eq_degree_mul γ θ.continuous hθ
  let ψ : unitInterval → ℝ := fun t => θ t - θ 0
  have hψ_cont : Continuous ψ := θ.continuous.sub continuous_const
  have hψ_exp : ∀ t : unitInterval, Circle.exp (ψ t) = ρ (Circle.exp (2 * Real.pi * (t : ℝ))) := by
    intro t
    have h0 : Circle.exp (θ 0) = 1 := by simpa [γ] using hθ 0
    have ht : Circle.exp (θ t) = ρ (Circle.exp (2 * Real.pi * (t : ℝ))) := by
      simpa [γ, Circle.expLoop_apply] using hθ t
    rw [show ψ t = θ t + (-θ 0) by ring, Circle.exp_add, Circle.exp_neg, h0, inv_one, mul_one, ht]
  have hψ0 : ψ 0 = 0 := sub_self _
  have hψ1 : ψ 1 = q * (2 * Real.pi) := hθ01
  have hψ_add : ∀ s t : unitInterval, (s : ℝ) + (t : ℝ) ≤ 1 →
      ∀ st : unitInterval, (st : ℝ) = (s : ℝ) + (t : ℝ) → ψ st = ψ s + ψ t := by
    intro s t hst st hsteq
    let A := Set.Icc (0 : ℝ) (1 - (s : ℝ))
    have hAconn : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
    let mkI (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : unitInterval := ⟨x, hx0, hx1⟩
    let G : A → ℝ := fun x => ψ (mkI ((s : ℝ) + x.1) (by linarith [s.2.1, x.2.1])
      (by linarith [x.2.2]))
    let G' : A → ℝ := fun x => ψ s + ψ (mkI x.1 x.2.1 (by linarith [s.2.1, x.2.2]))
    have hG_cont : Continuous G :=
      hψ_cont.comp (Continuous.subtype_mk (continuous_const.add continuous_subtype_val) _)
    have hG'_cont : Continuous G' :=
      continuous_const.add (hψ_cont.comp (Continuous.subtype_mk continuous_subtype_val _))
    have hGG' : ∀ x : A, Circle.exp (G x) = Circle.exp (G' x) := by
      intro x
      rw [Circle.exp_add, hψ_exp, hψ_exp, hψ_exp, ← map_mul, ← Circle.exp_add]
      congr 2; simp [mkI]; ring
    obtain ⟨m, hm⟩ := Circle.exists_int_forall_eq_add_of_exp_eq hG_cont hG'_cont hGG'
    have h0mem : (0 : ℝ) ∈ A := ⟨le_rfl, by linarith [s.2.2]⟩
    have hm0 := hm ⟨0, h0mem⟩
    have hG0 : G ⟨0, h0mem⟩ = ψ s := by
      dsimp only [G, mkI]; congr 1; apply Subtype.ext; simp
    have hG'0 : G' ⟨0, h0mem⟩ = ψ s := by
      have hz : (⟨0, h0mem.1, by linarith [s.2.1, h0mem.2]⟩ : unitInterval) = 0 := Subtype.ext rfl
      change ψ s + ψ ⟨0, h0mem.1, by linarith [s.2.1, h0mem.2]⟩ = ψ s
      rw [hz, hψ0, add_zero]
    rw [hG0, hG'0] at hm0
    have hm_zero : (m : ℝ) * (2 * Real.pi) = 0 := by linarith
    have htmem : (t : ℝ) ∈ A := ⟨t.2.1, by linarith⟩
    have hmt := hm ⟨t.1, htmem⟩
    have hGt : G ⟨t.1, htmem⟩ = ψ st := by
      dsimp only [G, mkI]; congr 1; apply Subtype.ext; exact hsteq.symm
    have hG't : G' ⟨t.1, htmem⟩ = ψ s + ψ t := by
      dsimp only [G', mkI]
    rw [hGt, hG't, hm_zero, add_zero] at hmt
    exact hmt
  have hψ_nat : ∀ (n k : ℕ) (hn : 0 < n) (hk : k ≤ n),
      ψ ⟨(k : ℝ) / n, by positivity,
          (div_le_one (by exact_mod_cast hn)).mpr (by exact_mod_cast hk)⟩ =
        (k : ℝ) * ψ ⟨(1 : ℝ) / n, by positivity,
          (div_le_one (by exact_mod_cast hn)).mpr (by exact_mod_cast hn)⟩ := by
    intro n k hn hk
    induction k with
    | zero =>
      simp [hψ0]
    | succ k ih =>
      have hk1 : k ≤ n := Nat.le_of_succ_le hk
      have hsum_le : (k : ℝ) / n + 1 / n ≤ 1 := by
        rw [← add_div, div_le_one (by exact_mod_cast hn)]; exact_mod_cast hk
      have hstep := hψ_add
        ⟨(k : ℝ) / n, by positivity,
          (div_le_one (by exact_mod_cast hn)).mpr (by exact_mod_cast hk1)⟩
        ⟨(1 : ℝ) / n, by positivity,
          (div_le_one (by exact_mod_cast hn)).mpr (by exact_mod_cast hn)⟩
        hsum_le
        ⟨((k + 1 : ℕ) : ℝ) / n, by positivity,
          (div_le_one (by exact_mod_cast hn)).mpr (by exact_mod_cast hk)⟩
        (by push_cast; ring)
      rw [hstep, ih hk1]; push_cast; ring
  have hψ_rat : ∀ (n k : ℕ) (hn : 0 < n) (hk : k ≤ n),
      ψ ⟨(k : ℝ) / n, by positivity,
          (div_le_one (by exact_mod_cast hn)).mpr (by exact_mod_cast hk)⟩ =
        ((k : ℝ) / n) * (q * (2 * Real.pi)) := by
    intro n k hn hk
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hnn := hψ_nat n n hn le_rfl
    have h1eq : (⟨(n : ℝ) / n, by positivity, (div_le_one (by exact_mod_cast hn)).mpr le_rfl⟩ :
        unitInterval) = 1 := Subtype.ext (div_self hnR)
    rw [h1eq, hψ1] at hnn
    rw [hψ_nat n k hn hk]
    have hunit : ψ ⟨(1 : ℝ) / n, by positivity,
        (div_le_one (by exact_mod_cast hn)).mpr (by exact_mod_cast hn)⟩ =
        (q * (2 * Real.pi)) / n := by
      field_simp [hnR]; linarith
    rw [hunit]; ring
  have hψ_all : ∀ t : unitInterval, ψ t = (t : ℝ) * (q * (2 * Real.pi)) := by
    intro t
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    let seq : ℕ → unitInterval := fun n =>
      ⟨(Nat.floor ((n + 1 : ℝ) * (t : ℝ)) : ℝ) / (n + 1 : ℕ), by positivity,
        (div_le_one (by positivity)).mpr <| by
          have hle : (Nat.floor ((n + 1 : ℝ) * (t : ℝ)) : ℝ) ≤ (n + 1 : ℝ) * (t : ℝ) :=
            Nat.floor_le (mul_nonneg (by positivity) ht0)
          have hle2 : (n + 1 : ℝ) * (t : ℝ) ≤ (n + 1 : ℝ) := by nlinarith
          exact_mod_cast hle.trans hle2⟩
    have hseq_tendsto : Filter.Tendsto seq Filter.atTop (nhds t) := by
      rw [tendsto_subtype_rng]
      refine tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ => norm_nonneg _)
        (fun n => ?_) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      change |(Nat.floor ((n + 1 : ℝ) * (t : ℝ)) : ℝ) / ((n + 1 : ℕ) : ℝ) - (t : ℝ)| ≤
        1 / ((n : ℝ) + 1)
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hfl1 : (Nat.floor ((n + 1 : ℝ) * (t : ℝ)) : ℝ) ≤ (n + 1 : ℝ) * (t : ℝ) :=
        Nat.floor_le (mul_nonneg (by positivity) ht0)
      have hfl2 : (n + 1 : ℝ) * (t : ℝ) - 1 < (Nat.floor ((n + 1 : ℝ) * (t : ℝ)) : ℝ) := by
        linarith [Nat.lt_floor_add_one ((n + 1 : ℝ) * (t : ℝ))]
      rw [abs_le, Nat.cast_add, Nat.cast_one]
      constructor
      · have h1 : ((n : ℝ) + 1) * (-(1 / ((n : ℝ) + 1))) ≤
            ((n : ℝ) + 1) *
              ((Nat.floor ((n + 1 : ℝ) * (t : ℝ)) : ℝ) / ((n : ℝ) + 1) - (t : ℝ)) := by
          field_simp [hn1.ne']; linarith
        exact le_of_mul_le_mul_left h1 hn1
      · have h2 : ((n : ℝ) + 1) * ((Nat.floor ((n + 1 : ℝ) * (t : ℝ)) : ℝ) / ((n : ℝ) + 1) -
            (t : ℝ)) ≤ ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) := by
          field_simp [hn1.ne']; linarith
        exact le_of_mul_le_mul_left h2 hn1
    have hlim1 : Filter.Tendsto (fun n => ψ (seq n)) Filter.atTop (nhds (ψ t)) :=
      (hψ_cont.tendsto t).comp hseq_tendsto
    have hlim2 : Filter.Tendsto (fun n => (seq n : ℝ) * (q * (2 * Real.pi))) Filter.atTop
        (nhds ((t : ℝ) * (q * (2 * Real.pi)))) :=
      ((continuous_subtype_val.tendsto t).comp hseq_tendsto).mul tendsto_const_nhds
    have heq_seq : (fun n => ψ (seq n)) = (fun n => (seq n : ℝ) * (q * (2 * Real.pi))) := by
      funext n
      have hle : Nat.floor ((n + 1 : ℝ) * (t : ℝ)) ≤ n + 1 := by
        exact_mod_cast (Nat.floor_le (mul_nonneg (by positivity) ht0)).trans
          (by nlinarith : (n + 1 : ℝ) * (t : ℝ) ≤ (n + 1 : ℝ))
      exact hψ_rat (n + 1) (Nat.floor ((n + 1 : ℝ) * (t : ℝ))) (Nat.succ_pos n) hle
    rw [heq_seq] at hlim1
    exact tendsto_nhds_unique hlim1 hlim2
  have hq_all : ∀ φ : ℝ, ρ (Circle.exp φ) = Circle.exp (q * φ) := fun φ => by
    have h2pi : 0 < 2 * Real.pi := by positivity
    let k : ℤ := Int.floor (φ / (2 * Real.pi))
    let r : ℝ := φ / (2 * Real.pi) - k
    have hr0 : 0 ≤ r := sub_nonneg.mpr (Int.floor_le _)
    have hr1 : r ≤ 1 := by linarith [Int.lt_floor_add_one (φ / (2 * Real.pi))]
    have hφ : φ = 2 * Real.pi * r + k * (2 * Real.pi) := by
      dsimp only [r]; field_simp [h2pi.ne']; ring
    have hper : Circle.exp φ = Circle.exp (2 * Real.pi * r) := by
      rw [hφ, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
    have hper' : Circle.exp ((q : ℝ) * φ) = Circle.exp (r * ((q : ℝ) * (2 * Real.pi))) := by
      have hmul : (q : ℝ) * φ = r * ((q : ℝ) * (2 * Real.pi)) +
          ((q * k : ℤ) : ℝ) * (2 * Real.pi) := by rw [hφ]; push_cast; ring
      rw [hmul, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
    rw [hper, hper', ← hψ_exp ⟨r, hr0, hr1⟩, hψ_all ⟨r, hr0, hr1⟩]
  refine ⟨q, hq_all, fun q' hq' => ?_⟩
  by_contra hne
  have hdiff : q' - q ≠ 0 := sub_ne_zero.mpr hne
  let φ₀ : ℝ := Real.pi / (q' - q : ℤ)
  have harg : ((q' - q : ℤ) : ℝ) * φ₀ = Real.pi := by
    have hdR : ((q' - q : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hdiff
    dsimp only [φ₀]; field_simp [hdR]
  have hval : Circle.exp Real.pi = 1 := by
    rw [← harg, Int.cast_sub, sub_mul, sub_eq_add_neg, Circle.exp_add, Circle.exp_neg,
      ← hq' φ₀, ← hq_all φ₀, mul_inv_cancel]
  have hC := congrArg (fun z : Circle => (z : ℂ)) hval
  rw [Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_one] at hC
  norm_num at hC

/-- **Nielsen–Ninomiya Theorem in 3+1d (`sec:NNthm`, `arxiv.tex:303–305`)**:
For any continuous RG homomorphism `ρ : U(1)_UV →* U(1)_IR` (`Circle →* Circle`), let `q : ℤ` be
its winding charge (`ρ(e^{iθ}) = e^{iqθ}`). If the pulled-back 4+1d UV Weyl Chern–Simons anomaly
vanishes (or its 3+1d boundary gauge variation vanishes — the on-site gaugeability condition), then
`q = 0`, `ρ = 1`, and the single Weyl fermion is **fine-tuned** (`¬ forbidsWeylMass ρ.range`,
admitting a nonzero mass `M = 1`). -/
theorem nielsen_ninomiya_3plus1d (ρ : Circle →* Circle) (hρ : Continuous ρ)
    (hanom :
      (∀ (A : SmoothForm 𝓘(ℝ, Fin 5 → ℝ) (Fin 5 → ℝ) ℝ 1)
          (trRR : SmoothForm 𝓘(ℝ, Fin 5 → ℝ) (Fin 5 → ℝ) ℝ 4),
        ∀ q : ℤ, (∀ θ : ℝ, ρ (Circle.exp θ) = Circle.exp (q * θ)) →
          weylCSForm 𝓘(ℝ, Fin 5 → ℝ) ((q : ℝ) • A) trRR = 0) ∨
      (∀ (θ : SmoothForm 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) ℝ 0)
          (A : SmoothForm 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) ℝ 1)
          (trRR : SmoothForm 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) ℝ 4),
        ∀ q : ℤ, (∀ φ : ℝ, ρ (Circle.exp φ) = Circle.exp (q * φ)) →
          weylBoundaryForm 𝓘(ℝ, Fin 4 → ℝ) ((q : ℝ) • θ) ((q : ℝ) • A) trRR = 0)) :
    (∀ z : Circle, ρ z = 1) ∧ ¬ forbidsWeylMass ρ.range := by
  obtain ⟨q, hq, _⟩ := continuous_circle_hom_eq_zpow ρ hρ
  have hq0 : q = 0 := by
    rcases hanom with h5 | h4
    · exact (weylCSForm_pullback_eq_zero_iff q).mp fun A trRR => h5 A trRR q hq
    · exact (weylBoundaryForm_pullback_eq_zero_iff q).mp fun θ A trRR => h4 θ A trRR q hq
  have htriv : ∀ z : Circle, ρ z = 1 := fun z => by
    obtain ⟨φ, rfl⟩ := Circle.exp_surjective z
    rw [hq φ, hq0]; simp
  refine ⟨htriv, fun hforb => ?_⟩
  have hbot : ρ.range = ⊥ := by
    ext z; simp only [MonoidHom.mem_range, Subgroup.mem_bot]
    exact ⟨fun ⟨w, hw⟩ => by rw [← hw, htriv], fun hz => ⟨1, by simp [hz]⟩⟩
  rw [hbot] at hforb
  exact not_forbidsWeylMass_bot hforb

end NielsenNinomiya

/-! ## 2. Case 1 No-Go, `thm:nodirac`, and `thm:noweyl` (`sec:case1symm`–`sec:nogo`) -/

section Case1NoGo

private theorem thetaBar_inv_mul_mem_ker {x : GIRBar} (h : girBarTRSign x ≠ 1) :
    thetaBar⁻¹ * x ∈ girBarTRSign.ker := by
  rw [MonoidHom.mem_ker, map_mul, map_inv]
  rcases eq_u2ToGIRBar_or_thetaBar_mul_u2ToGIRBar x with ⟨U, rfl⟩ | ⟨U, rfl⟩
  · exact absurd (girBarTRSign_u2ToGIRBar U) h
  · rw [map_mul, girBarTRSign_u2ToGIRBar, mul_one, inv_mul_cancel]

/-- Action of an element `x ∈ G_IR_bar` on the `Sym₂(ℂ)` Dirac mass space: unitary elements
`u2ToGIRBar U` act by `U M Uᵀ`, while anti-unitary elements `Θ̄ · u2ToGIRBar U` act by
`M ↦ (U M Uᵀ)*`. -/
noncomputable def girBarMassAct (x : GIRBar) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  if h : girBarTRSign x = 1 then
    unitaryMassAct (girBarTRSign_ker.le h).choose M
  else
    thetaMassAct (unitaryMassAct (girBarTRSign_ker.le (thetaBar_inv_mul_mem_ker h)).choose M)

@[simp] theorem girBarMassAct_u2 (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    girBarMassAct (u2ToGIRBar U) M = unitaryMassAct U M := by
  have h1 : girBarTRSign (u2ToGIRBar U) = 1 := girBarTRSign_u2ToGIRBar U
  rw [girBarMassAct, dite_eq_left h1]
  have hU : (girBarTRSign_ker.le h1).choose = U :=
    u2ToGIRBar_injective (girBarTRSign_ker.le h1).choose_spec
  rw [hU]

@[simp] theorem girBarMassAct_thetaBar_mul_u2 (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    girBarMassAct (thetaBar * u2ToGIRBar U) M = thetaMassAct (unitaryMassAct U M) := by
  have hne : girBarTRSign (thetaBar * u2ToGIRBar U) ≠ 1 := by
    rw [map_mul, girBarTRSign_u2ToGIRBar, mul_one]; exact girBarTRSign_thetaBar_ne_one
  rw [girBarMassAct, dite_eq_right hne]
  have hU : (girBarTRSign_ker.le (thetaBar_inv_mul_mem_ker hne)).choose = U :=
    u2ToGIRBar_injective
      ((girBarTRSign_ker.le (thetaBar_inv_mul_mem_ker hne)).choose_spec.trans (by group))
  rw [hU]

@[simp] theorem girBarMassAct_one (M : Matrix (Fin 2) (Fin 2) ℂ) :
    girBarMassAct 1 M = M := by
  simpa using girBarMassAct_u2 1 M

@[simp] theorem girBarMassAct_thetaBar (M : Matrix (Fin 2) (Fin 2) ℂ) :
    girBarMassAct thetaBar M = thetaMassAct M := by
  have h := girBarMassAct_thetaBar_mul_u2 1 M
  simpa using h

private theorem unitaryMassAct_neg_one (M : Matrix (Fin 2) (Fin 2) ℂ) :
    unitaryMassAct (-1) M = M := by
  change ((-1 : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * M *
    ((-1 : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)ᵀ = M
  simp [Unitary.coe_neg]

private theorem u2StarAut_self (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    u2StarAut (u2StarAut U) = U :=
  congrArg (fun f : MulAut (Matrix.unitaryGroup (Fin 2) ℂ) => f U) u2StarAut_mul_self

private theorem thetaMassAct_involutive (M : Matrix (Fin 2) (Fin 2) ℂ) :
    thetaMassAct (thetaMassAct M) = M := by
  change (M.map star).map star = M
  ext i j; simp

theorem girBarMassAct_mul (x y : GIRBar) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    girBarMassAct (x * y) M = girBarMassAct x (girBarMassAct y M) := by
  rcases eq_u2ToGIRBar_or_thetaBar_mul_u2ToGIRBar x with ⟨U, rfl⟩ | ⟨U, rfl⟩ <;>
    rcases eq_u2ToGIRBar_or_thetaBar_mul_u2ToGIRBar y with ⟨V, rfl⟩ | ⟨V, rfl⟩
  · rw [← map_mul, girBarMassAct_u2, girBarMassAct_u2, girBarMassAct_u2, unitaryMassAct_mul]
  · have hswap : u2ToGIRBar U * (thetaBar * u2ToGIRBar V) =
        thetaBar * u2ToGIRBar (u2StarAut U * V) := by
      have hconj : thetaBar⁻¹ * u2ToGIRBar U * thetaBar = u2ToGIRBar (u2StarAut U) := by
        have h := thetaBar_conj_u2 (u2StarAut U)
        rw [u2StarAut_self] at h
        calc thetaBar⁻¹ * u2ToGIRBar U * thetaBar
            = thetaBar⁻¹ * (thetaBar * u2ToGIRBar (u2StarAut U) * thetaBar⁻¹) * thetaBar := by
                rw [h]
          _ = u2ToGIRBar (u2StarAut U) := by group
      calc u2ToGIRBar U * (thetaBar * u2ToGIRBar V)
          = thetaBar * (thetaBar⁻¹ * u2ToGIRBar U * thetaBar) * u2ToGIRBar V := by group
        _ = thetaBar * u2ToGIRBar (u2StarAut U) * u2ToGIRBar V := by rw [hconj]
        _ = thetaBar * u2ToGIRBar (u2StarAut U * V) := by rw [mul_assoc, map_mul]
    rw [hswap, girBarMassAct_thetaBar_mul_u2, girBarMassAct_thetaBar_mul_u2, girBarMassAct_u2,
      unitaryMassAct_mul, thetaMassAct_unitaryMassAct, u2StarAut_self]
  · rw [mul_assoc, ← map_mul, girBarMassAct_thetaBar_mul_u2, girBarMassAct_u2,
      girBarMassAct_thetaBar_mul_u2, unitaryMassAct_mul]
  · have hswap : thetaBar * u2ToGIRBar U * (thetaBar * u2ToGIRBar V) =
        u2ToGIRBar (-(u2StarAut U * V)) := by
      have hconj : thetaBar⁻¹ * u2ToGIRBar U * thetaBar = u2ToGIRBar (u2StarAut U) := by
        have h := thetaBar_conj_u2 (u2StarAut U)
        rw [u2StarAut_self] at h
        calc thetaBar⁻¹ * u2ToGIRBar U * thetaBar
            = thetaBar⁻¹ * (thetaBar * u2ToGIRBar (u2StarAut U) * thetaBar⁻¹) * thetaBar := by
                rw [h]
          _ = u2ToGIRBar (u2StarAut U) := by group
      have hsq : thetaBar * thetaBar = u2ToGIRBar (-1) := by simpa [sq] using thetaBar_sq
      calc thetaBar * u2ToGIRBar U * (thetaBar * u2ToGIRBar V)
          = (thetaBar * thetaBar) * (thetaBar⁻¹ * u2ToGIRBar U * thetaBar) * u2ToGIRBar V := by
              group
        _ = u2ToGIRBar (-1) * u2ToGIRBar (u2StarAut U) * u2ToGIRBar V := by rw [hsq, hconj]
        _ = u2ToGIRBar (-(u2StarAut U * V)) := by
            rw [← map_mul, ← map_mul, neg_one_mul, neg_mul]
    rw [hswap, girBarMassAct_u2, girBarMassAct_thetaBar_mul_u2, girBarMassAct_thetaBar_mul_u2,
      show -(u2StarAut U * V) = (-1) * (u2StarAut U * V) by simp, unitaryMassAct_mul,
      unitaryMassAct_neg_one, unitaryMassAct_mul, thetaMassAct_unitaryMassAct,
      thetaMassAct_involutive]

/-- The canonical nonzero TR- and `U(1)_V`-invariant Dirac mass `M₁ = sym2Mass ![1, 0, 0, 0, 0, 0]`
(`eq:3dmasses`, Table 2 `tab:symtomass`). -/
def canonicalTRDiracMass : Fin 6 → ℝ := ![1, 0, 0, 0, 0, 0]

private theorem u1VToGIRBar_apply (z : Circle) :
    u1VToGIRBar z = u2ToGIRBar (u1VHom z) := rfl

private theorem sym2Mass_canonicalTRDiracMass :
    sym2Mass canonicalTRDiracMass = diracVortexMass 1 0 := by
  change sym2Mass canonicalTRDiracMass = sym2Mass ![1 * Real.cos 0, 1 * Real.sin 0, 0, 0, 0, 0]
  congr 1; ext k; fin_cases k <;> simp [canonicalTRDiracMass]

theorem canonicalTRDiracMass_ne_zero : canonicalTRDiracMass ≠ 0 := by
  intro h; have h0 := congrFun h 0; simp [canonicalTRDiracMass] at h0

theorem canonicalTRDiracMass_u1V_invariant (z : Circle) :
    girBarMassAct (u1VToGIRBar z) (sym2Mass canonicalTRDiracMass) =
      sym2Mass canonicalTRDiracMass := by
  rw [u1VToGIRBar_apply, girBarMassAct_u2]
  exact ((table2_u1V canonicalTRDiracMass).mpr (by simp [canonicalTRDiracMass])) z

theorem canonicalTRDiracMass_thetaBar_invariant :
    girBarMassAct thetaBar (sym2Mass canonicalTRDiracMass) = sym2Mass canonicalTRDiracMass := by
  rw [girBarMassAct_thetaBar]
  exact (table2_theta canonicalTRDiracMass).mpr (by simp [canonicalTRDiracMass])

/-- Case 1 unitary elements under `eq:center` (`ρBar.range ≤ eqProtSubgroup`) map into diagonal
matrices `u1AHom α * u1VHom β`. -/
theorem case1_unitary_image_diag {G_UV : Type*} [Group G_UV] (ρBar : G_UV →* GIRBar)
    (hcase1 : ρBar.range ≤ eqProtSubgroup) {g : G_UV} (hunit : girBarTRSign (ρBar g) = 1) :
    ∃ α β : Circle, ρBar g = u2ToGIRBar (u1AHom α * u1VHom β) := by
  rcases eq_u2ToGIRBar_or_thetaBar_mul_u2ToGIRBar (ρBar g) with ⟨U, hU⟩ | ⟨U, hU⟩
  · have hcent : U ∈ Subgroup.centralizer (Set.range u1VHom) := by
      rintro _ ⟨z, rfl⟩
      have hcomm := ((mem_eqProtSubgroup_iff (ρBar g)).mp (hcase1 ⟨g, rfl⟩) z).1 hunit
      rw [hU, u1VToGIRBar_apply, ← map_inv, ← map_mul, ← map_mul] at hcomm
      exact (mul_inv_eq_iff_eq_mul.mp (u2ToGIRBar_injective hcomm)).symm
    obtain ⟨α, β, rfl⟩ := (mem_centralizer_u1V_iff_exists U).mp hcent
    exact ⟨α, β, hU⟩
  · rw [hU, map_mul, girBarTRSign_u2ToGIRBar, mul_one] at hunit
    exact absurd hunit girBarTRSign_thetaBar_ne_one

/-- Case 1 crystalline rigidity (`eq:nom`): any unitary element commuting with `Θ̄` in `G_IR_bar`
maps to `{1, -1, z2RMat, -z2RMat}`, giving a binary charge `q_c ∈ {0, 1}` where `q_c = 0` preserves
`M₁` and `q_c = 1` forbids `M₁`. -/
theorem case1_crystal_image_rigidity {G_UV : Type*} [Group G_UV] (ρBar : G_UV →* GIRBar)
    (hcase1 : ρBar.range ≤ eqProtSubgroup) {g : G_UV} (hunit : girBarTRSign (ρBar g) = 1)
    (hTRcomm : thetaBar * ρBar g * thetaBar⁻¹ = ρBar g) :
    ∃ (U : Matrix.unitaryGroup (Fin 2) ℂ) (qc : ℕ),
      ρBar g = u2ToGIRBar U ∧ (qc = 0 ∨ qc = 1) ∧
      (qc = 0 → (U = 1 ∨ U = -1) ∧
        girBarMassAct (ρBar g) (sym2Mass canonicalTRDiracMass) = sym2Mass canonicalTRDiracMass) ∧
      (qc = 1 → (U = z2RMat ∨ U = -z2RMat) ∧
        girBarMassAct (ρBar g) (sym2Mass canonicalTRDiracMass) ≠
          sym2Mass canonicalTRDiracMass) := by
  obtain ⟨α, β, hU⟩ := case1_unitary_image_diag ρBar hcase1 hunit
  have hstar : u2StarAut (u1AHom α * u1VHom β) = u1AHom α * u1VHom β := by
    apply u2ToGIRBar_injective
    rw [← thetaBar_conj_u2, ← hU, hTRcomm, hU]
  rcases (case1_crystal_tr_rigidity hstar).2.2 with h1 | h1 | h1 | h1
  · have hU' : ρBar g = u2ToGIRBar 1 := h1 ▸ hU
    refine ⟨1, 0, hU', Or.inl rfl, fun _ => ⟨Or.inl rfl, ?_⟩, fun h => by omega⟩
    rw [hU', girBarMassAct_u2, unitaryMassAct_one]
  · have hU' : ρBar g = u2ToGIRBar (-1) := h1 ▸ hU
    refine ⟨-1, 0, hU', Or.inl rfl, fun _ => ⟨Or.inr rfl, ?_⟩, fun h => by omega⟩
    rw [hU', girBarMassAct_u2, unitaryMassAct_neg_one]
  · have hU' : ρBar g = u2ToGIRBar z2RMat := h1 ▸ hU
    refine ⟨z2RMat, 1, hU', Or.inr rfl, fun h => by omega, fun _ => ⟨Or.inl rfl, ?_⟩⟩
    rw [hU', girBarMassAct_u2]
    intro heq
    have hm0 := (table2_z2R canonicalTRDiracMass).mp heq
    simp [canonicalTRDiracMass] at hm0
  · have hU' : ρBar g = u2ToGIRBar (-z2RMat) := h1 ▸ hU
    refine ⟨-z2RMat, 1, hU', Or.inr rfl, fun h => by omega, fun _ => ⟨Or.inr rfl, ?_⟩⟩
    rw [hU', girBarMassAct_u2, unitaryMassAct_neg_z2RMat]
    intro heq
    have hm0 := (table2_z2R canonicalTRDiracMass).mp heq
    simp [canonicalTRDiracMass] at hm0

/-- **Case 1(a) Internal anomaly obstruction (`sec:nogo` (a), `arxiv.tex:747`)**:
If an on-site internal element `g` has axial phase `q : ℝ` (`α = Circle.exp (-q)`) whose UV
anomaly 5-form `internalUVAnomalyForm q` vanishes, then `q = 0` and `g` leaves `M₁` invariant. -/
theorem case1_obstruction_a_internal (q : ℝ) (β : Circle)
    (hanom : ∀ (A zT : SmoothForm 𝓘(ℝ, Fin 5 → ℝ) (Fin 5 → ℝ) ℝ 1)
        (trRR : SmoothForm 𝓘(ℝ, Fin 5 → ℝ) (Fin 5 → ℝ) ℝ 4),
      internalUVAnomalyForm 𝓘(ℝ, Fin 5 → ℝ) q A zT trRR = 0) :
    girBarMassAct (u2ToGIRBar (u1AHom (Circle.exp (-q)) * u1VHom β))
      (sym2Mass canonicalTRDiracMass) = sym2Mass canonicalTRDiracMass := by
  have hq : q = 0 := (internalUVAnomalyForm_eq_zero_iff q).mp hanom
  rw [hq, neg_zero, Circle.exp_zero, map_one, one_mul, girBarMassAct_u2,
    sym2Mass_canonicalTRDiracMass, diracVortexMass_u1V_invariant]

/-- **Case 1(b)–(c) Crystalline anomaly obstructions (`sec:nogo` (b)–(c), `arxiv.tex:749–766`)**:
For `q_c ∈ {0, 1}`, vanishing of `crystalUVAnomalyForm qc` (`eq:OmegaUVsimp`), vanishing of the
`ℤ_{2N}` disclination IQH level `q_c N / (4π)` for `N ≥ 1` (`eq:disclinationterm`), or
`2π`-triviality of the `ℤ`-layer `θ`-angle `q_c π ∈ 2πℤ` (`eq:layeranomaly`) each force `q_c = 0`.
-/
theorem case1_crystal_qc_eq_zero {qc : ℕ} (hqc : qc = 0 ∨ qc = 1)
    (hanom :
      (∀ (A zT : SmoothForm 𝓘(ℝ, Fin 5 → ℝ) (Fin 5 → ℝ) ℝ 1),
        crystalUVAnomalyForm 𝓘(ℝ, Fin 5 → ℝ) (qc : ℝ) A zT = 0) ∨
      (∃ N : ℕ, 0 < N ∧ (qc : ℝ) * (N : ℝ) / (4 * Real.pi) = 0) ∨
      (∃ m : ℤ, (qc : ℝ) * Real.pi = m * (2 * Real.pi))) :
    qc = 0 := by
  rcases hanom with h5 | ⟨N, hN, hdis⟩ | ⟨m, hlay⟩
  · exact_mod_cast (crystalUVAnomalyForm_eq_zero_iff (qc : ℝ)).mp h5
  · have hpi : (4 * Real.pi) ≠ 0 := by positivity
    have hmul : (qc : ℝ) * (N : ℝ) = 0 := (div_eq_zero_iff.mp hdis).resolve_right hpi
    have hq0 : (qc : ℝ) = 0 := (mul_eq_zero.mp hmul).resolve_right (Nat.cast_ne_zero.mpr hN.ne')
    exact_mod_cast hq0
  · have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hm : (qc : ℝ) = (2 * m : ℤ) := by
      have : (qc : ℝ) * Real.pi = ((2 * m : ℤ) : ℝ) * Real.pi := by push_cast; linarith
      exact mul_right_cancel₀ hpi this
    have hqZ : (qc : ℤ) = 2 * m := by exact_mod_cast hm
    rcases hqc with rfl | rfl
    · rfl
    · omega

private theorem anti_factor_of_thetaUV {G_UV : Type*} [Group G_UV]
    (ρBar : G_UV →* GIRBar) {θ_UV : G_UV} (hθ : ρBar θ_UV = thetaBar)
    {g : G_UV} (hne : girBarTRSign (ρBar g) ≠ 1) :
    ∃ u : G_UV, girBarTRSign (ρBar u) = 1 ∧ ρBar g = thetaBar * ρBar u := by
  refine ⟨θ_UV⁻¹ * g, ?_, ?_⟩
  · have hmem := thetaBar_inv_mul_mem_ker hne
    rw [MonoidHom.mem_ker] at hmem
    simpa [map_mul, map_inv, hθ] using hmem
  · simp [map_mul, map_inv, hθ]

/-- **Corollary 1 (`thm:nodirac`, `arxiv.tex:778–781`) — Case 1 Single Dirac Node No-Go**:
In a 3+1d time-reversal (`θ_UV ↦ Θ̄`) and on-site `U(1)_{V,UV}`-symmetric system obeying Case 1
(`eq:center`, so unitary elements commute with `U(1)_{V,UV}` and anti-unitary elements invert it,
forcing `ρBar.range ≤ eqProtSubgroup`), if every unitary symmetry in `G_UV` is anomaly-free in
cases (a), (b), or (c) of Section 3.4.4, then the nonzero `U(1)_V`- and `Θ`-invariant Dirac mass
`M₁ = sym2Mass ![1, 0, 0, 0, 0, 0]` is preserved by the entire emanant symmetry group `ρBar(G_UV)`:
the single Dirac node is **fine-tuned**. -/
theorem corollary_no_single_protected_dirac_node {G_UV : Type*} [Group G_UV]
    (u1V : Circle →* G_UV) (θ_UV : G_UV) (ρBar : G_UV →* GIRBar)
    (hu1V : ∀ z : Circle, ρBar (u1V z) = u1VToGIRBar z)
    (hθ : ρBar θ_UV = thetaBar)
    (hcenter : ∀ (g : G_UV) (z : Circle),
      (girBarTRSign (ρBar g) = 1 → g * u1V z * g⁻¹ = u1V z) ∧
      (girBarTRSign (ρBar g) ≠ 1 → g * u1V z * g⁻¹ = u1V z⁻¹))
    (hunit_anom : ∀ g : G_UV, girBarTRSign (ρBar g) = 1 →
      (∃ (q : ℝ) (β : Circle), ρBar g = u2ToGIRBar (u1AHom (Circle.exp (-q)) * u1VHom β) ∧
        ∀ (A zT : SmoothForm 𝓘(ℝ, Fin 5 → ℝ) (Fin 5 → ℝ) ℝ 1)
          (trRR : SmoothForm 𝓘(ℝ, Fin 5 → ℝ) (Fin 5 → ℝ) ℝ 4),
          internalUVAnomalyForm 𝓘(ℝ, Fin 5 → ℝ) q A zT trRR = 0) ∨
      (thetaBar * ρBar g * thetaBar⁻¹ = ρBar g ∧
        ∀ qc : ℕ,
          ((qc = 0 ∧ (ρBar g = u2ToGIRBar 1 ∨ ρBar g = u2ToGIRBar (-1))) ∨
           (qc = 1 ∧ (ρBar g = u2ToGIRBar z2RMat ∨ ρBar g = u2ToGIRBar (-z2RMat)))) →
          (∀ (A zT : SmoothForm 𝓘(ℝ, Fin 5 → ℝ) (Fin 5 → ℝ) ℝ 1),
            crystalUVAnomalyForm 𝓘(ℝ, Fin 5 → ℝ) (qc : ℝ) A zT = 0) ∨
          (∃ N : ℕ, 0 < N ∧ (qc : ℝ) * (N : ℝ) / (4 * Real.pi) = 0) ∨
          (∃ m : ℤ, (qc : ℝ) * Real.pi = m * (2 * Real.pi)))) :
    ∃ m : Fin 6 → ℝ, m ≠ 0 ∧
      (∀ z : Circle, girBarMassAct (u1VToGIRBar z) (sym2Mass m) = sym2Mass m) ∧
      girBarMassAct thetaBar (sym2Mass m) = sym2Mass m ∧
      ∀ g : G_UV, girBarMassAct (ρBar g) (sym2Mass m) = sym2Mass m := by
  have hcase1 : ρBar.range ≤ eqProtSubgroup := by
    rintro _ ⟨g, rfl⟩
    rw [mem_eqProtSubgroup_iff]
    intro z
    refine ⟨fun hu => ?_, fun ha => ?_⟩
    · have hc := congrArg ρBar ((hcenter g z).1 hu)
      simpa [map_mul, map_inv, hu1V] using hc
    · have hc := congrArg ρBar ((hcenter g z).2 ha)
      simpa [map_mul, map_inv, hu1V] using hc
  have hunit_inv : ∀ g : G_UV, girBarTRSign (ρBar g) = 1 →
      girBarMassAct (ρBar g) (sym2Mass canonicalTRDiracMass) = sym2Mass canonicalTRDiracMass := by
    intro g hunit
    rcases hunit_anom g hunit with ⟨q, β, heq, han⟩ | ⟨hTRcomm, han⟩
    · rw [heq]; exact case1_obstruction_a_internal q β han
    · obtain ⟨U, qc, hUg, hqc, h0, h1⟩ := case1_crystal_image_rigidity ρBar hcase1 hunit hTRcomm
      have hcharge : (qc = 0 ∧ (ρBar g = u2ToGIRBar 1 ∨ ρBar g = u2ToGIRBar (-1))) ∨
          (qc = 1 ∧ (ρBar g = u2ToGIRBar z2RMat ∨ ρBar g = u2ToGIRBar (-z2RMat))) := by
        rcases hqc with rfl | rfl
        · left
          refine ⟨rfl, ?_⟩
          rcases (h0 rfl).1 with rfl | rfl <;> simp [hUg]
        · right
          refine ⟨rfl, ?_⟩
          rcases (h1 rfl).1 with rfl | rfl <;> simp [hUg]
      have hqc0 : qc = 0 := case1_crystal_qc_eq_zero hqc (han qc hcharge)
      exact (h0 hqc0).2
  refine ⟨canonicalTRDiracMass, canonicalTRDiracMass_ne_zero, canonicalTRDiracMass_u1V_invariant,
    canonicalTRDiracMass_thetaBar_invariant, fun g => ?_⟩
  by_cases hunit : girBarTRSign (ρBar g) = 1
  · exact hunit_inv g hunit
  · obtain ⟨u, hu, hgu⟩ := anti_factor_of_thetaUV ρBar hθ hunit
    rw [hgu, girBarMassAct_mul, hunit_inv u hu, canonicalTRDiracMass_thetaBar_invariant]

/-- IR translation action `T_i` in the Weyl-doublet `(ψ_R, Ĉ ψ_L*)` basis for a pair of right-
and left-handed Weyl nodes at momenta `kR, kL : Fin 3 → ℝ`:
`T_i ↦ diag(e^{i kR_i}, e^{-i kL_i}) = u1AHom(e^{i(kR_i - kL_i)/2}) · u1VHom(e^{i(kR_i + kL_i)/2})`.
-/
noncomputable def weylPairTranslationRG (kR kL : Fin 3 → ℝ) (i : Fin 3) : GIRBar :=
  u2ToGIRBar (u1AHom (Circle.exp ((kR i - kL i) / 2)) *
    u1VHom (Circle.exp ((kR i + kL i) / 2)))

private theorem u1AHom_mul_u1VHom_of_int_mul_pi (a b : ℤ) :
    (u1AHom (Circle.exp (((a : ℝ) * Real.pi - (b : ℝ) * Real.pi) / 2)) *
        u1VHom (Circle.exp (((a : ℝ) * Real.pi + (b : ℝ) * Real.pi) / 2)) :
        Matrix.unitaryGroup (Fin 2) ℂ) =
      if Even (a - b) then (if Even a then 1 else -1)
      else (if Even a then z2RMat else -z2RMat) := by
  apply Subtype.ext
  have hdiag : ((u1AHom (Circle.exp (((a : ℝ) * Real.pi - (b : ℝ) * Real.pi) / 2)) *
      u1VHom (Circle.exp (((a : ℝ) * Real.pi + (b : ℝ) * Real.pi) / 2)) :
        Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![Complex.exp ((a : ℂ) * Real.pi * I),
        Complex.exp (-(b : ℂ) * Real.pi * I)] := by
    have hA (z : Circle) : (u1AHom z : Matrix (Fin 2) (Fin 2) ℂ) = (z : ℂ) • 1 := rfl
    have hV (z : Circle) : (u1VHom z : Matrix (Fin 2) (Fin 2) ℂ) = TauCeti.SU2.torusMatrix z :=
      TauCeti.SU2.coe_torusHom z
    rw [Matrix.UnitaryGroup.mul_val, hA, hV]
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp only [Matrix.smul_mul, one_mul, Matrix.smul_apply, smul_eq_mul,
        TauCeti.SU2.torusMatrix_apply_zero_zero, TauCeti.SU2.torusMatrix_apply_zero_one,
        TauCeti.SU2.torusMatrix_apply_one_zero, TauCeti.SU2.torusMatrix_apply_one_one,
        mul_zero, Circle.coe_exp, ← Complex.exp_neg, ← Complex.exp_add,
        Matrix.diagonal_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte,
        Fin.reduceEq, Matrix.cons_val_zero, Matrix.cons_val_one]
    · congr 1; push_cast; ring
    · congr 1; push_cast; ring
  have hexp_int : ∀ n : ℤ, Complex.exp ((n : ℂ) * Real.pi * I) = if Even n then 1 else -1 := by
    intro n
    rw [show (n : ℂ) * Real.pi * I = n * (Real.pi * I) by ring, Complex.exp_int_mul,
      Complex.exp_pi_mul_I]
    rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [ite_eq_left ⟨m, rfl⟩, show m + m = 2 * m by ring, _root_.zpow_mul]; simp
    · rw [ite_eq_right (by intro ⟨k, hk⟩; omega),
        _root_.zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), _root_.zpow_mul]; simp
  have hexp_neg : Complex.exp (-(b : ℂ) * Real.pi * I) = if Even b then 1 else -1 := by
    rw [show -(b : ℂ) * Real.pi * I = ((-b : ℤ) : ℂ) * Real.pi * I by push_cast; ring,
      hexp_int (-b)]
    simp only [even_neg]
  have hz2R : (z2RMat : Matrix (Fin 2) (Fin 2) ℂ) = pauliZ := rfl
  rw [hdiag, hexp_int a, hexp_neg]
  rcases Int.even_or_odd a with ha | ha <;> rcases Int.even_or_odd b with hb | hb
  · have hab : Even (a - b) := by
      obtain ⟨m, rfl⟩ := ha; obtain ⟨n, rfl⟩ := hb; exact ⟨m - n, by ring⟩
    simp only [ha, hb, hab, ↓reduceIte]
    ext r c; fin_cases r <;> fin_cases c <;> simp
  · have hab : ¬ Even (a - b) := by
      obtain ⟨m, rfl⟩ := ha; obtain ⟨n, rfl⟩ := hb; intro ⟨k, hk⟩; omega
    have hnb : ¬ Even b := by obtain ⟨n, rfl⟩ := hb; intro ⟨k, hk⟩; omega
    simp only [ha, hnb, hab, ↓reduceIte]
    ext r c; fin_cases r <;> fin_cases c <;> simp [hz2R, pauliZ_eq_of]
  · have hab : ¬ Even (a - b) := by
      obtain ⟨m, rfl⟩ := ha; obtain ⟨n, rfl⟩ := hb; intro ⟨k, hk⟩; omega
    have hna : ¬ Even a := by obtain ⟨m, rfl⟩ := ha; intro ⟨k, hk⟩; omega
    simp only [hna, hb, hab, ↓reduceIte]
    ext r c; fin_cases r <;> fin_cases c <;> simp [Unitary.coe_neg, hz2R, pauliZ_eq_of]
  · have hab : Even (a - b) := by
      obtain ⟨m, rfl⟩ := ha; obtain ⟨n, rfl⟩ := hb; exact ⟨m - n, by ring⟩
    have hna : ¬ Even a := by obtain ⟨m, rfl⟩ := ha; intro ⟨k, hk⟩; omega
    have hnb : ¬ Even b := by obtain ⟨n, rfl⟩ := hb; intro ⟨k, hk⟩; omega
    simp only [hna, hnb, hab, ↓reduceIte]
    ext r c; fin_cases r <;> fin_cases c <;> simp [Unitary.coe_neg]

/-- For TRIM momenta `kR, kL`, along every axis `i` the translation RG image lands in
`{±1}` (charge `q_c = 0`) iff `kR i - kL i ∈ 2πℤ`, and in `{±z2RMat}` (charge `q_c = 1`)
otherwise (`sec:UVtoIRsymm`, `arxiv.tex:782`). -/
theorem weylPairTranslationRG_trim_dichotomy {kR kL : Fin 3 → ℝ}
    (hR : IsTRIM 3 kR) (hL : IsTRIM 3 kL) (i : Fin 3) :
    ((∃ n : ℤ, kR i - kL i = n * (2 * Real.pi)) ↔
      weylPairTranslationRG kR kL i = u2ToGIRBar 1 ∨
        weylPairTranslationRG kR kL i = u2ToGIRBar (-1)) ∧
    ((¬ ∃ n : ℤ, kR i - kL i = n * (2 * Real.pi)) ↔
      weylPairTranslationRG kR kL i = u2ToGIRBar z2RMat ∨
        weylPairTranslationRG kR kL i = u2ToGIRBar (-z2RMat)) := by
  obtain ⟨a, ha⟩ := hR i
  obtain ⟨b, hb⟩ := hL i
  have hRG : weylPairTranslationRG kR kL i =
      u2ToGIRBar (if Even (a - b) then (if Even a then 1 else -1)
        else (if Even a then z2RMat else -z2RMat)) := by
    rw [weylPairTranslationRG, ha, hb, u1AHom_mul_u1VHom_of_int_mul_pi]
  have heven_iff : (∃ n : ℤ, kR i - kL i = n * (2 * Real.pi)) ↔ Even (a - b) := by
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      have hpi : ((a - b : ℤ) : ℝ) * Real.pi = ((2 * n : ℤ) : ℝ) * Real.pi := by
        push_cast; linarith
      have hZ : a - b = 2 * n := by exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero hpi
      omega
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      rw [ha, hb, show (a : ℝ) * Real.pi - (b : ℝ) * Real.pi = ((a - b : ℤ) : ℝ) * Real.pi by
        push_cast; ring, hn]
      push_cast; ring
  have hz2R : (z2RMat : Matrix (Fin 2) (Fin 2) ℂ) = pauliZ := rfl
  have h1_ne_z : (1 : Matrix.unitaryGroup (Fin 2) ℂ) ≠ z2RMat := fun h => by
    have := congrArg (fun A : Matrix.unitaryGroup (Fin 2) ℂ => (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1) h
    simp [hz2R, pauliZ_eq_of] at this; norm_num at this
  have h1_ne_nz : (1 : Matrix.unitaryGroup (Fin 2) ℂ) ≠ -z2RMat := fun h => by
    have := congrArg (fun A : Matrix.unitaryGroup (Fin 2) ℂ => (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
    simp [Unitary.coe_neg, hz2R, pauliZ_eq_of] at this; norm_num at this
  have hn1_ne_z : (-1 : Matrix.unitaryGroup (Fin 2) ℂ) ≠ z2RMat := fun h => by
    have := congrArg (fun A : Matrix.unitaryGroup (Fin 2) ℂ => (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
    simp [Unitary.coe_neg, hz2R, pauliZ_eq_of] at this; norm_num at this
  have hn1_ne_nz : (-1 : Matrix.unitaryGroup (Fin 2) ℂ) ≠ -z2RMat := fun h => by
    have := congrArg (fun A : Matrix.unitaryGroup (Fin 2) ℂ => (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1) h
    simp [Unitary.coe_neg, hz2R, pauliZ_eq_of] at this; norm_num at this
  rw [heven_iff, hRG]
  by_cases hab : Even (a - b) <;> by_cases hae : Even a <;>
    simp only [hab, hae, ↓reduceIte, not_true_eq_false, not_false_eq_true,
      u2ToGIRBar_injective.eq_iff, true_iff, false_iff, not_or]
  · exact ⟨Or.inl trivial, h1_ne_z, h1_ne_nz⟩
  · exact ⟨Or.inr trivial, hn1_ne_z, hn1_ne_nz⟩
  · exact ⟨⟨h1_ne_z.symm, hn1_ne_z.symm⟩, Or.inl trivial⟩
  · exact ⟨⟨h1_ne_nz.symm, hn1_ne_nz.symm⟩, Or.inr trivial⟩

/-- If a right-handed and left-handed Weyl node lie at distinct TRIMs (`kR - kL ∉ (2πℤ)³`), then
some lattice translation `T_i` maps to `±z2RMat` (`q_c = 1`) and automatically forbids all Dirac
masses together with `U(1)_V` (`arxiv.tex:782`). -/
theorem weylPairTranslationRG_protects_of_distinct {kR kL : Fin 3 → ℝ}
    (hR : IsTRIM 3 kR) (hL : IsTRIM 3 kL)
    (hdist : ¬ ∃ n : Fin 3 → ℤ, ∀ i, kR i - kL i = n i * (2 * Real.pi)) :
    ∃ i : Fin 3,
      (weylPairTranslationRG kR kL i = u2ToGIRBar z2RMat ∨
        weylPairTranslationRG kR kL i = u2ToGIRBar (-z2RMat)) ∧
      ∀ m : Fin 6 → ℝ,
        girBarMassAct (weylPairTranslationRG kR kL i) (sym2Mass m) = sym2Mass m →
        (∀ z : Circle, girBarMassAct (u1VToGIRBar z) (sym2Mass m) = sym2Mass m) →
        m = 0 := by
  have hex : ∃ i : Fin 3, ¬ ∃ n : ℤ, kR i - kL i = n * (2 * Real.pi) := by
    by_contra hall
    push Not at hall
    choose n hn using hall
    exact hdist ⟨n, hn⟩
  obtain ⟨i, hi⟩ := hex
  have hz : weylPairTranslationRG kR kL i = u2ToGIRBar z2RMat ∨
      weylPairTranslationRG kR kL i = u2ToGIRBar (-z2RMat) :=
    (weylPairTranslationRG_trim_dichotomy hR hL i).2.mp hi
  refine ⟨i, hz, fun m hT hV => ?_⟩
  have hV' : ∀ z : Circle, unitaryMassAct (u1VHom z) (sym2Mass m) = sym2Mass m := fun z => by
    simpa [u1VToGIRBar_apply, girBarMassAct_u2] using hV z
  rcases hz with hTi | hTi
  · rw [hTi, girBarMassAct_u2] at hT
    exact (table2_z2R_u1V m).mp ⟨hT, hV'⟩
  · rw [hTi, girBarMassAct_u2, unitaryMassAct_neg_z2RMat] at hT
    exact (table2_z2R_u1V m).mp ⟨hT, hV'⟩

/-- **Corollary 2 (`thm:noweyl`, `arxiv.tex:783–786`) — No Single TR-Invariant Pair of Weyl Nodes
at Distinct Momenta**:
If a single right-handed Weyl node at `k_R` and a single left-handed Weyl node at `k_L` are each
fixed by time-reversal modulo `2πℤ` (`IsTRIM 3 k_R`, `IsTRIM 3 k_L`) yet occupy distinct
Brillouin-zone momenta (`k_R - k_L ∉ (2πℤ)³`), then along some axis `i` the lattice translation
`weylPairTranslationRG kR kL i` maps to `±z2RMat` (`q_c = 1`), automatically symmetry-protecting
the pair and producing a nontrivial stacked-TI anomaly (`crystalUVAnomalyForm` / `eq:layeranomaly`),
which contradicts UV anomaly triviality (`case1_crystal_qc_eq_zero`). Hence no such system exists,
not even as a fine-tuned model. -/
theorem corollary_no_single_weyl_pair_distinct_momenta {kR kL : Fin 3 → ℝ}
    (hR : IsTRIM 3 kR) (hL : IsTRIM 3 kL)
    (hdist : ¬ ∃ n : Fin 3 → ℤ, ∀ i, kR i - kL i = n i * (2 * Real.pi))
    (hanom : ∀ (i : Fin 3) (qc : ℕ),
      ((qc = 0 ∧ (weylPairTranslationRG kR kL i = u2ToGIRBar 1 ∨
          weylPairTranslationRG kR kL i = u2ToGIRBar (-1))) ∨
       (qc = 1 ∧ (weylPairTranslationRG kR kL i = u2ToGIRBar z2RMat ∨
          weylPairTranslationRG kR kL i = u2ToGIRBar (-z2RMat)))) →
      (∀ (A zT : SmoothForm 𝓘(ℝ, Fin 5 → ℝ) (Fin 5 → ℝ) ℝ 1),
        crystalUVAnomalyForm 𝓘(ℝ, Fin 5 → ℝ) (qc : ℝ) A zT = 0) ∨
      (∃ m : ℤ, (qc : ℝ) * Real.pi = m * (2 * Real.pi))) :
    False := by
  obtain ⟨i, hi, _⟩ := weylPairTranslationRG_protects_of_distinct hR hL hdist
  have htriv := hanom i 1 (Or.inr ⟨rfl, hi⟩)
  have h0 : (1 : ℕ) = 0 := case1_crystal_qc_eq_zero (Or.inr rfl) <|
    htriv.elim Or.inl (fun h => Or.inr (Or.inr h))
  omega

/-- Free-fermion Bloch specialization of `thm:noweyl` (`arxiv.tex:787`): a `2`-band `Θ`-invariant
Bloch Hamiltonian with a finite chirality-neutral set of non-TRIM Weyl nodes in `[0, 2π)³` can
never have exactly `2` Weyl nodes (and always has `4 ∣ nodes.card`). -/
theorem corollary_noweyl_free_fermion (H : BlochHamiltonian 3 2)
    {UT : Matrix.unitaryGroup (Fin 2) ℂ} (hTR : HasTimeReversalSymm H UT)
    {nodes : Finset (Fin 3 → ℝ)}
    (L : (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    (hIco : ∀ k ∈ nodes, ∀ i, k i ∈ Set.Ico 0 (2 * Real.pi))
    (hnonTRIM : ∀ k ∈ nodes, ¬ IsTRIM 3 k) (hclosed : ∀ k ∈ nodes, negModTwoPi k ∈ nodes)
    (hderiv : ∀ k ∈ nodes, HasFDerivAt H.toFun (L k) k)
    (hnondeg : ∀ k ∈ nodes,
      (weylVelocity (L k : (Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)).det ≠ 0)
    (hsum : ∑ k ∈ nodes,
      weylChirality (weylVelocity (L k : (Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)) = 0) :
    nodes.card ≠ 2 ∧ (nodes.Nonempty → 4 ≤ nodes.card) :=
  let h := H.four_dvd_card_non_trim_weyl_nodes_of_fderiv hTR L hIco hnonTRIM hclosed hderiv
    hnondeg hsum
  ⟨h.2.2, h.2.1⟩

end Case1NoGo

/-! ## 3. Case 2 Chern Insulator Pump and Theorem 1 (`sec:case2`, `thm:1`) -/

section Case2AndTheorem1

/-- Under Case 2 (`U(1)_{V,UV} ◁ G_UV`, `eq:normal`), the emanant image `ρBar(G_UV)` lies inside
the repaired normalizer `(U(1)_A ⊔ Pin⁻(2)) ⊔ ⟨Θ̄⟩` (`normalizer_u1V_in_GIRBar_pin2`). -/
theorem case2_image_le_normalizer {G_UV : Type*} [Group G_UV]
    (u1V : Circle →* G_UV) [hN : u1V.range.Normal] (ρBar : G_UV →* GIRBar)
    (hu1V : ∀ z : Circle, ρBar (u1V z) = u1VToGIRBar z) :
    ρBar.range ≤ (u1AToGIRBar.range ⊔ Subgroup.map u2ToGIRBar pin2Subgroup) ⊔
      Subgroup.zpowers thetaBar := by
  rw [← normalizer_u1V_in_GIRBar_pin2]
  rintro _ ⟨g, rfl⟩
  rw [Subgroup.mem_set_normalizer_iff]
  intro h
  refine ⟨fun ⟨z, hz⟩ => ?_, fun ⟨z, hz⟩ => ?_⟩
  · have hmem : g * u1V z * g⁻¹ ∈ u1V.range := hN.conj_mem (u1V z) ⟨z, rfl⟩ g
    obtain ⟨w, hw⟩ := hmem
    exact ⟨w, by rw [← hz, ← hu1V z, ← hu1V w, hw, map_mul, map_mul, map_inv]⟩
  · have hmem : g⁻¹ * u1V z * g ∈ u1V.range := by
      simpa using hN.conj_mem (u1V z) ⟨z, rfl⟩ g⁻¹
    obtain ⟨w, hw⟩ := hmem
    refine ⟨w, ?_⟩
    have hconj := congrArg (fun x => (ρBar g)⁻¹ * x * ρBar g) hz
    have hlhs : (ρBar g)⁻¹ * (ρBar g * h * (ρBar g)⁻¹) * ρBar g = h := by group
    rw [hlhs, ← hu1V z, ← map_inv, ← map_mul, ← map_mul, ← hw, hu1V w] at hconj
    exact hconj

/-- **Chern insulator pump obstruction (`eq:gaugequant` vs `eq:phiIR`, `arxiv.tex:880–887`)**:
For any step count `d ≥ 2` and integer pumped Chern number `k ∈ ℤ`:
1. `|(d : ℤ) * k| ≠ 1`, and
2. `((d * k : ℤ) : ℝ) • vortexPumpBoundaryForm ≠ vortexPumpBoundaryForm` on `ℝ⁴`. -/
theorem case2_chern_pump_obstruction {d : ℕ} (hd : 2 ≤ d) (k : ℤ) :
    |(d : ℤ) * k| ≠ 1 ∧
      ∃ (dβ A_V : SmoothForm 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) ℝ 1),
        (((d : ℤ) * k : ℤ) : ℝ) • vortexPumpBoundaryForm 𝓘(ℝ, Fin 4 → ℝ) dβ A_V ≠
          vortexPumpBoundaryForm 𝓘(ℝ, Fin 4 → ℝ) dβ A_V := by
  have habs : |(d : ℤ) * k| ≠ 1 := by
    intro h1
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ d)] at h1
    have hd1 : (d : ℤ) ∣ 1 := ⟨|k|, h1.symm⟩
    have hle : (d : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hd1
    omega
  refine ⟨habs, ?_⟩
  by_contra hall
  push Not at hall
  have h1 : (((d : ℤ) * k : ℤ) : ℝ) = 1 :=
    (vortexPumpBoundaryForm_scale_eq_self_iff _).mp hall
  have hZ : (d : ℤ) * k = 1 := by exact_mod_cast h1
  exact habs (by rw [hZ]; norm_num)

/-- **Case 2 Finite-Order On-Site No-Go (`sec:case2`, `arxiv.tex:864–891`)**:
In a normal-subgroup UV symmetry group (`U(1)_{V,UV} ◁ G_UV`), any finite-order unitary element
`U ∈ N_{U(2)}(U(1)_V)` (`U ^ N = 1`, `N ≥ 2`) whose on-site gauging across any nontrivial `2π / d`
vortex step (`d ≥ 2`, `d ∣ N`) quantizes the total pumped Chern insulator action (`eq:gaugequant`)
to match the Dirac vortex core action (`eq:phiIR`) must act trivially on the entire vortex mass
plane `M(α, β)`, and in particular preserves `M₁ = diracVortexMass 1 0`. -/
theorem case2_finite_order_onsite_no_protection {U : Matrix.unitaryGroup (Fin 2) ℂ} {N : ℕ}
    (hN : 2 ≤ N) (hord : U ^ N = 1)
    (hU : U ∈ Subgroup.normalizer (Set.range u1VHom : Set (Matrix.unitaryGroup (Fin 2) ℂ)))
    (hpump : ∀ d : ℕ, 2 ≤ d → d ∣ N →
      (∃ r : ℕ, ∀ α β : ℝ, unitaryMassAct (U ^ r) (diracVortexMass α β) =
        diracVortexMass α (β + 2 * Real.pi / d)) →
      ∃ k : ℤ, ∀ (dβ A_V : SmoothForm 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) ℝ 1),
        (((d : ℤ) * k : ℤ) : ℝ) • vortexPumpBoundaryForm 𝓘(ℝ, Fin 4 → ℝ) dβ A_V =
          vortexPumpBoundaryForm 𝓘(ℝ, Fin 4 → ℝ) dβ A_V) :
    (∀ α β : ℝ, unitaryMassAct U (diracVortexMass α β) = diracVortexMass α β) ∧
      unitaryMassAct U (sym2Mass canonicalTRDiracMass) = sym2Mass canonicalTRDiracMass := by
  have htriv : ∀ α β : ℝ, unitaryMassAct U (diracVortexMass α β) = diracVortexMass α β := by
    by_contra hnontriv
    push Not at hnontriv
    obtain ⟨d, r, hd2, hddvd, hstep⟩ := case2_finite_order_vortex_step hN hord hU hnontriv
    obtain ⟨k, hk⟩ := hpump d hd2 hddvd ⟨r, hstep⟩
    obtain ⟨_, dβ, A_V, hne⟩ := case2_chern_pump_obstruction hd2 k
    exact hne (hk dβ A_V)
  refine ⟨htriv, ?_⟩
  rw [sym2Mass_canonicalTRDiracMass]
  exact htriv 1 0

/-- **Theorem 1 (`thm:1`, `arxiv.tex:118–121`) — Unified No-Go Theorem for Single Time-Reversal
Invariant Symmetry-Protected Dirac Fermions in 3+1d**:
Given a UV symmetry group `G_UV` with normal on-site `U(1)_{V,UV}` (`u1V.range.Normal`), time
reversal `θ_UV ∈ G_UV` mapping to `thetaBar`, and RG homomorphism `ρBar : G_UV →* GIRBar` mapping
`U(1)_{V,UV}` faithfully to `U(1)_{V,IR}`, suppose every unitary element `g ∈ G_UV` falls into
either Case 1 (internal anomaly-free or `U(1)_V`- and `Θ`-commuting crystalline anomaly-free) or
Case 2 (finite-order on-site normalizer element obeying the Chern insulator pump quantization
`eq:gaugequant`). Then the nonzero `U(1)_V`- and `Θ`-invariant Dirac mass
`M₁ = sym2Mass ![1, 0, 0, 0, 0, 0]` is preserved by the entire emanant symmetry group `ρBar(G_UV)`:
the single 3+1d Dirac fermion is necessarily **fine-tuned**. -/
theorem theorem_1_single_dirac_finetuned {G_UV : Type*} [Group G_UV]
    (u1V : Circle →* G_UV) [u1V.range.Normal] (θ_UV : G_UV) (ρBar : G_UV →* GIRBar)
    (hu1V : ∀ z : Circle, ρBar (u1V z) = u1VToGIRBar z)
    (hθ : ρBar θ_UV = thetaBar)
    (hunit_cases : ∀ g : G_UV, girBarTRSign (ρBar g) = 1 →
      (∃ (q : ℝ) (β : Circle), ρBar g = u2ToGIRBar (u1AHom (Circle.exp (-q)) * u1VHom β) ∧
        ∀ (A zT : SmoothForm 𝓘(ℝ, Fin 5 → ℝ) (Fin 5 → ℝ) ℝ 1)
          (trRR : SmoothForm 𝓘(ℝ, Fin 5 → ℝ) (Fin 5 → ℝ) ℝ 4),
          internalUVAnomalyForm 𝓘(ℝ, Fin 5 → ℝ) q A zT trRR = 0) ∨
      ((∀ z : Circle, g * u1V z * g⁻¹ = u1V z) ∧ thetaBar * ρBar g * thetaBar⁻¹ = ρBar g ∧
        ∀ qc : ℕ,
          ((qc = 0 ∧ (ρBar g = u2ToGIRBar 1 ∨ ρBar g = u2ToGIRBar (-1))) ∨
           (qc = 1 ∧ (ρBar g = u2ToGIRBar z2RMat ∨ ρBar g = u2ToGIRBar (-z2RMat)))) →
          (∀ (A zT : SmoothForm 𝓘(ℝ, Fin 5 → ℝ) (Fin 5 → ℝ) ℝ 1),
            crystalUVAnomalyForm 𝓘(ℝ, Fin 5 → ℝ) (qc : ℝ) A zT = 0) ∨
          (∃ N : ℕ, 0 < N ∧ (qc : ℝ) * (N : ℝ) / (4 * Real.pi) = 0) ∨
          (∃ m : ℤ, (qc : ℝ) * Real.pi = m * (2 * Real.pi))) ∨
      (∃ (U : Matrix.unitaryGroup (Fin 2) ℂ) (N : ℕ),
        ρBar g = u2ToGIRBar U ∧ 2 ≤ N ∧ U ^ N = 1 ∧
        ∀ d : ℕ, 2 ≤ d → d ∣ N →
          (∃ r : ℕ, ∀ α β : ℝ, unitaryMassAct (U ^ r) (diracVortexMass α β) =
            diracVortexMass α (β + 2 * Real.pi / d)) →
          ∃ k : ℤ, ∀ (dβ A_V : SmoothForm 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) ℝ 1),
            (((d : ℤ) * k : ℤ) : ℝ) • vortexPumpBoundaryForm 𝓘(ℝ, Fin 4 → ℝ) dβ A_V =
              vortexPumpBoundaryForm 𝓘(ℝ, Fin 4 → ℝ) dβ A_V)) :
    ∃ m : Fin 6 → ℝ, m ≠ 0 ∧
      (∀ z : Circle, girBarMassAct (u1VToGIRBar z) (sym2Mass m) = sym2Mass m) ∧
      girBarMassAct thetaBar (sym2Mass m) = sym2Mass m ∧
      ∀ g : G_UV, girBarMassAct (ρBar g) (sym2Mass m) = sym2Mass m := by
  have hnorm : ρBar.range ≤ Subgroup.normalizer (Set.range u1VToGIRBar : Set GIRBar) := by
    rw [normalizer_u1V_in_GIRBar_pin2]
    exact case2_image_le_normalizer u1V ρBar hu1V
  have hunit_inv : ∀ g : G_UV, girBarTRSign (ρBar g) = 1 →
      girBarMassAct (ρBar g) (sym2Mass canonicalTRDiracMass) = sym2Mass canonicalTRDiracMass := by
    intro g hunit
    rcases hunit_cases g hunit with ⟨q, β, heq, han⟩ | ⟨hgcomm, hTRcomm, han⟩ |
      ⟨U, N, heq, hN2, hord, hpump⟩
    · rw [heq]; exact case1_obstruction_a_internal q β han
    · rcases eq_u2ToGIRBar_or_thetaBar_mul_u2ToGIRBar (ρBar g) with ⟨U, hU⟩ | ⟨U, hU⟩
      · have hcent : U ∈ Subgroup.centralizer (Set.range u1VHom) := by
          rintro _ ⟨z, rfl⟩
          have hcomm := congrArg ρBar (hgcomm z)
          rw [map_mul, map_mul, map_inv, hu1V, hU, u1VToGIRBar_apply, ← map_inv, ← map_mul,
            ← map_mul] at hcomm
          exact (mul_inv_eq_iff_eq_mul.mp (u2ToGIRBar_injective hcomm)).symm
        have hstar : u2StarAut U = U := by
          apply u2ToGIRBar_injective; rw [← thetaBar_conj_u2, ← hU, hTRcomm, hU]
        obtain ⟨α, β, rfl⟩ := (mem_centralizer_u1V_iff_exists U).mp hcent
        rcases (case1_crystal_tr_rigidity hstar).2.2 with h1 | h1 | h1 | h1
        · have hU' : ρBar g = u2ToGIRBar 1 := h1 ▸ hU
          rw [hU', girBarMassAct_u2, unitaryMassAct_one]
        · have hU' : ρBar g = u2ToGIRBar (-1) := h1 ▸ hU
          rw [hU', girBarMassAct_u2, unitaryMassAct_neg_one]
        · exfalso
          have hU' : ρBar g = u2ToGIRBar z2RMat := h1 ▸ hU
          have h0 := case1_crystal_qc_eq_zero (Or.inr rfl) (han 1 (Or.inr ⟨rfl, Or.inl hU'⟩))
          omega
        · exfalso
          have hU' : ρBar g = u2ToGIRBar (-z2RMat) := h1 ▸ hU
          have h0 := case1_crystal_qc_eq_zero (Or.inr rfl) (han 1 (Or.inr ⟨rfl, Or.inr hU'⟩))
          omega
      · rw [hU, map_mul, girBarTRSign_u2ToGIRBar, mul_one] at hunit
        exact absurd hunit girBarTRSign_thetaBar_ne_one
    · have hUnorm :
          U ∈ Subgroup.normalizer (Set.range u1VHom : Set (Matrix.unitaryGroup (Fin 2) ℂ)) := by
        have hmem : u2ToGIRBar U ∈ Subgroup.normalizer (Set.range u1VToGIRBar : Set GIRBar) :=
          heq ▸ hnorm ⟨g, rfl⟩
        rw [Subgroup.mem_set_normalizer_iff] at hmem ⊢
        intro V
        have him : ∀ W : Matrix.unitaryGroup (Fin 2) ℂ,
            u2ToGIRBar W ∈ Set.range u1VToGIRBar ↔ W ∈ Set.range u1VHom := fun W =>
          ⟨fun ⟨z, hz⟩ => ⟨z, u2ToGIRBar_injective hz⟩, fun ⟨z, hz⟩ => ⟨z, congrArg u2ToGIRBar hz⟩⟩
        simpa [← map_inv, ← map_mul, him] using hmem (u2ToGIRBar V)
      rw [heq, girBarMassAct_u2]
      exact (case2_finite_order_onsite_no_protection hN2 hord hUnorm hpump).2
  refine ⟨canonicalTRDiracMass, canonicalTRDiracMass_ne_zero, canonicalTRDiracMass_u1V_invariant,
    canonicalTRDiracMass_thetaBar_invariant, fun g => ?_⟩
  by_cases hunit : girBarTRSign (ρBar g) = 1
  · exact hunit_inv g hunit
  · obtain ⟨u, hu, hgu⟩ := anti_factor_of_thetaUV ρBar hθ hunit
    rw [hgu, girBarMassAct_mul, hunit_inv u hu, canonicalTRDiracMass_thetaBar_invariant]

/-- Concrete non-vacuity witness for `theorem_1_single_dirac_finetuned` on the genuine UV symmetry
group `G_UV = (U(1)_V ⋊ ℤ₄^T) ⧸ ℤ₂` inside `G_IR_bar`, verifying all hypotheses of Theorem 1
including `θ_UV ∈ G_UV` and exact vanishing of `internalUVAnomalyForm` at `q = 0`. -/
theorem theorem_1_nonvacuous_witness :
    let G_UV := u1VToGIRBar.range ⊔ Subgroup.zpowers thetaBar
    let u1V : Circle →* G_UV :=
      u1VToGIRBar.codRestrict G_UV fun z => Subgroup.mem_sup_left ⟨z, rfl⟩
    let θ_UV : G_UV := ⟨thetaBar, Subgroup.mem_sup_right (Subgroup.mem_zpowers _)⟩
    let ρBar : G_UV →* GIRBar := G_UV.subtype
    u1V.range.Normal ∧
      (∀ z : Circle, ρBar (u1V z) = u1VToGIRBar z) ∧
      ρBar θ_UV = thetaBar ∧
      (∀ g : G_UV, girBarTRSign (ρBar g) = 1 →
        ∃ β : Circle, ρBar g = u2ToGIRBar (u1AHom (Circle.exp (-0)) * u1VHom β) ∧
          ∀ (A zT : SmoothForm 𝓘(ℝ, Fin 5 → ℝ) (Fin 5 → ℝ) ℝ 1)
            (trRR : SmoothForm 𝓘(ℝ, Fin 5 → ℝ) (Fin 5 → ℝ) ℝ 4),
            internalUVAnomalyForm 𝓘(ℝ, Fin 5 → ℝ) 0 A zT trRR = 0) ∧
      (∃ m : Fin 6 → ℝ, m ≠ 0 ∧
        (∀ z : Circle, girBarMassAct (u1VToGIRBar z) (sym2Mass m) = sym2Mass m) ∧
        girBarMassAct thetaBar (sym2Mass m) = sym2Mass m ∧
        ∀ g : G_UV, girBarMassAct (ρBar g) (sym2Mass m) = sym2Mass m) := by
  intro G_UV u1V θ_UV ρBar
  have hnorm : u1V.range.Normal := by
    refine ⟨fun x hx g => ?_⟩
    obtain ⟨z, rfl⟩ := hx
    have hle : G_UV ≤ Subgroup.normalizer (Set.range u1VToGIRBar : Set GIRBar) := by
      refine sup_le ?_ (Subgroup.zpowers_le.mpr eq805_thetaBar_mem_normalizer)
      rintro _ ⟨w, rfl⟩
      rw [Subgroup.mem_set_normalizer_iff]
      intro y
      refine ⟨fun ⟨u, hu⟩ => ⟨w * u * w⁻¹, by rw [← hu, map_mul, map_mul, map_inv]⟩,
        fun ⟨u, hu⟩ => ⟨w⁻¹ * u * w, ?_⟩⟩
      have h1 := congrArg (fun t => (u1VToGIRBar w)⁻¹ * t * u1VToGIRBar w) hu
      have h2 : (u1VToGIRBar w)⁻¹ * (u1VToGIRBar w * y * (u1VToGIRBar w)⁻¹) * u1VToGIRBar w = y :=
        by group
      rw [h2, ← map_inv, ← map_mul, ← map_mul] at h1
      exact h1
    obtain ⟨w, hw⟩ := (Subgroup.mem_set_normalizer_iff.mp (hle g.2) (u1VToGIRBar z)).mp ⟨z, rfl⟩
    exact ⟨w, Subtype.ext hw⟩
  have hcase : ∀ g : G_UV, girBarTRSign (ρBar g) = 1 →
      ∃ β : Circle, ρBar g = u2ToGIRBar (u1AHom (Circle.exp (-0)) * u1VHom β) ∧
        ∀ (A zT : SmoothForm 𝓘(ℝ, Fin 5 → ℝ) (Fin 5 → ℝ) ℝ 1)
          (trRR : SmoothForm 𝓘(ℝ, Fin 5 → ℝ) (Fin 5 → ℝ) ℝ 4),
          internalUVAnomalyForm 𝓘(ℝ, Fin 5 → ℝ) 0 A zT trRR = 0 := by
    intro g hunit
    have hg : (g : GIRBar) ∈ u1VToGIRBar.range ⊔ Subgroup.zpowers thetaBar := g.2
    have hdecomp : ∀ x ∈ u1VToGIRBar.range ⊔ Subgroup.zpowers thetaBar,
        ∃ (z : Circle) (k : ℤ), x = u1VToGIRBar z * thetaBar ^ k := by
      have hcomm_th : ∀ z : Circle, thetaBar * u1VToGIRBar z = u1VToGIRBar z⁻¹ * thetaBar := by
        intro z
        have h := thetaBar_conj_u1VToGIRBar z
        calc thetaBar * u1VToGIRBar z
            = (thetaBar * u1VToGIRBar z * thetaBar⁻¹) * thetaBar := by group
          _ = u1VToGIRBar z⁻¹ * thetaBar := by rw [h]
      have hcomm_zpow : ∀ (k : ℤ) (z : Circle),
          ∃ w : Circle, thetaBar ^ k * u1VToGIRBar z = u1VToGIRBar w * thetaBar ^ k := by
        intro k z
        rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · refine ⟨z, ?_⟩
          rw [show m + m = 2 * m by ring, _root_.zpow_mul, zpow_ofNat, thetaBar_sq_eq_u1V,
            ← map_zpow, ← map_mul, ← map_mul, mul_comm]
        · refine ⟨z⁻¹, ?_⟩
          rw [_root_.zpow_add, _root_.zpow_mul, zpow_ofNat, zpow_one, thetaBar_sq_eq_u1V,
            ← map_zpow, mul_assoc, hcomm_th, ← mul_assoc, ← map_mul, mul_comm _ z⁻¹, map_mul,
            mul_assoc]
      intro x hx
      rw [Subgroup.sup_eq_closure] at hx
      refine Subgroup.closure_induction ?_ ⟨1, 0, by simp⟩ ?_ ?_ hx
      · rintro y (⟨z, rfl⟩ | ⟨k, rfl⟩)
        · exact ⟨z, 0, by simp⟩
        · exact ⟨1, k, by simp⟩
      · rintro _ _ _ _ ⟨z₁, k₁, rfl⟩ ⟨z₂, k₂, rfl⟩
        obtain ⟨w, hw⟩ := hcomm_zpow k₁ z₂
        refine ⟨z₁ * w, k₁ + k₂, ?_⟩
        rw [_root_.zpow_add, map_mul]
        calc u1VToGIRBar z₁ * thetaBar ^ k₁ * (u1VToGIRBar z₂ * thetaBar ^ k₂)
            = u1VToGIRBar z₁ * (thetaBar ^ k₁ * u1VToGIRBar z₂) * thetaBar ^ k₂ := by group
          _ = u1VToGIRBar z₁ * (u1VToGIRBar w * thetaBar ^ k₁) * thetaBar ^ k₂ := by rw [hw]
          _ = u1VToGIRBar z₁ * u1VToGIRBar w * (thetaBar ^ k₁ * thetaBar ^ k₂) := by group
      · rintro _ _ ⟨z, k, rfl⟩
        obtain ⟨w, hw⟩ := hcomm_zpow (-k) z⁻¹
        refine ⟨w, -k, ?_⟩
        rw [_root_.mul_inv_rev, ← _root_.zpow_neg, ← map_inv, hw]
    obtain ⟨z, k, hzk⟩ := hdecomp g hg
    have hzk : u1VToGIRBar z * thetaBar ^ k = (g : GIRBar) := hzk.symm
    have hk : k % 2 = 0 := by
      have hs : girBarTRSign (thetaBar ^ k) = 1 := by
        have h1 : girBarTRSign (u1VToGIRBar z * thetaBar ^ k) = 1 := by
          simpa [ρBar, hzk] using hunit
        rw [map_mul, u1VToGIRBar_apply, girBarTRSign_u2ToGIRBar, one_mul] at h1
        exact h1
      rcases Int.emod_two_eq_zero_or_one k with h0 | h1
      · exact h0
      · exfalso
        have hk2 : k = 2 * (k / 2) + 1 := by omega
        rw [hk2, _root_.zpow_add, _root_.zpow_mul, zpow_ofNat, zpow_one, thetaBar_sq, ← map_zpow,
          map_mul, girBarTRSign_u2ToGIRBar, one_mul] at hs
        exact girBarTRSign_thetaBar_ne_one hs
    have hk2 : k = 2 * (k / 2) := by omega
    rw [hk2, _root_.zpow_mul, zpow_ofNat, thetaBar_sq_eq_u1V, ← map_zpow, ← map_mul] at hzk
    refine ⟨z * (-1 : Circle) ^ (k / 2), ?_, (internalUVAnomalyForm_eq_zero_iff 0).mpr rfl⟩
    simp [ρBar, ← hzk, u1VToGIRBar_apply]
  refine ⟨hnorm, fun _ => rfl, rfl, hcase, ?_⟩
  exact theorem_1_single_dirac_finetuned u1V θ_UV ρBar (fun _ => rfl) rfl
    (fun g hu => Or.inl <| let ⟨β, hβ, han⟩ := hcase g hu; ⟨0, β, hβ, han⟩)

end Case2AndTheorem1

end Papers.arxiv_2508_19329
