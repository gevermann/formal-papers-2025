module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zsolt Páles and Paweł Pasteczka,
"Hölder- and Minkowski-type inequalities for generalized quasi-arithmetic means",
arXiv:2511.05411 (v1), https://arxiv.org/abs/2511.05411.
Original paper copyright (c) 2025 Zsolt Páles and Paweł Pasteczka, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2511_05411/README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2511_05411.MainInequality

import Papers.arxiv_2511_05411.Continuity
import TauCeti.Analysis.Convex.Midpoint

/-!
# Minkowski- and Hölder-Type Inequalities for Generalized Quasi-Arithmetic Means

Four-way characterizations of Minkowski- and Hölder-type multivariable inequalities for unweighted
and weighted generalized quasi-arithmetic means on $(0, \infty)$, together with a general
continuous-surjective $\varphi = \Phi$ specialization and intended-domain benchmark witnesses,
formalized in Lean with standard axioms for Zsolt Páles and Paweł Pasteczka, *"Hölder- and
Minkowski-type inequalities for generalized quasi-arithmetic means"* (`arXiv:2511.05411v1`).

For $k > 1$, nonempty open intervals $I_0, I_1, \dots, I_k \subseteq \mathbb{R}$, strictly
increasing generators $f_0 \colon I_0 \to \mathbb{R}$ and $f_j \colon I_j \to \mathbb{R}$, and any
continuous, separately strictly monotone, surjective operation
$\varphi \colon \prod_{j=1}^k I_j \to I_0$, we establish
(`genQuasiArithMean_surjective_comp_tfae`) the four-way equivalence between:

1. the unweighted $n$-variable generalized quasi-arithmetic mean inequality for all $n \ge 1$;
2. the weighted $n$-variable generalized quasi-arithmetic mean inequality for all $n \ge 1$ and
   weights $w \in \Lambda_n$;
3. the unweighted two-variable generalized quasi-arithmetic mean inequality; and
4. continuity of $f_0$ and every $f_j$ together with concavity of
   $u \mapsto f_0(\varphi(f_1^{-1}(u_1), \dots, f_k^{-1}(u_k)))$ on $\prod_{j=1}^k f_j(I_j)$.

Specializing $\varphi$ to `posSumMap` and `posProdMap` on $(0, \infty)^k$ yields the
Minkowski- and Hölder-type characterizations (`minkowski_genQuasiArithMean_tfae` and
`holder_genQuasiArithMean_tfae`), accompanied by $k = 1$ jump-generator counterexamples and
explicit quadratic Minkowski and Cauchy–Schwarz witnesses.

## Main declarations

- `genQuasiArithMean_surjective_comp_tfae`: general four-way equivalence for a continuous,
  separately strictly monotone, surjective operation $\varphi \colon \prod_j I_j \to I_0$ when
  $1 < k$.
- `minkowskiPsi`, `minkowskiPsi_def`, `minkowskiPsi_apply_range`: transformed sum
  functional $\Psi(u) = f_0(\sum_j f_j^{-1}(u_j))$ on $\mathbb{R}^k$.
- `minkowski_genQuasiArithMean_tfae`: four-way characterization of Minkowski-type generalized
  quasi-arithmetic mean inequalities on $(0, \infty)$ for $1 < k$.
- `cor_mink_k_eq_one_counterexample`: for $k = 1$ and $f_0 = f_1 = \text{`posJumpGen`}$,
  the unweighted, weighted, and two-point sum inequalities hold with equality on $(0, \infty)$ while
  $f_0$ and $f_1$ are discontinuous.
- `minkowski_sq_witness`: non-degenerate $k = 2$ quadratic Minkowski witness
  ($f_0(x) = f_j(x) = x^2$ on $(0, \infty)$) satisfying strict monotonicity, continuity, concavity
  of `minkowskiPsi`, and the unweighted and weighted Minkowski inequalities.
- `holderPsi`, `holderPsi_def`, `holderPsi_apply_range`: transformed product
  functional $\Psi(u) = f_0(\prod_j f_j^{-1}(u_j))$ on $\mathbb{R}^k$.
- `holder_genQuasiArithMean_tfae`: four-way characterization of Hölder-type generalized
  quasi-arithmetic mean inequalities on $(0, \infty)$ for $1 < k$.
- `cor_hold_k_eq_one_counterexample`: for $k = 1$ and $f_0 = f_1 = \text{`posJumpGen`}$,
  the unweighted, weighted, and two-point product inequalities hold with equality on $(0, \infty)$
  while $f_0$ and $f_1$ are discontinuous.
- `holder_cauchy_schwarz_witness`: non-degenerate $k = 2$ Cauchy–Schwarz witness
  ($f_0(x) = x$ and $f_j(x) = x^2$ on $(0, \infty)$, with
  $\text{`holderPsi`}(u_0, u_1) = \sqrt{u_0}\sqrt{u_1}$) satisfying all four equivalent
  assertions of `holder_genQuasiArithMean_tfae`.

## Source correspondence

- `PalPas25-HolMin.tex` (`arXiv:2511.05411v1`):
  - Section 3, `\Cor{Mink}` (`\label{CMink}`, lines 523–559) and `\Eq{phi}`:
    `genQuasiArithMean_surjective_comp_tfae`, `minkowskiPsi`, and
    `minkowski_genQuasiArithMean_tfae`.
  - Section 3, `\Cor{Höld}` (`\label{CHöld}`, lines 563–587):
    `holderPsi` and `holder_genQuasiArithMean_tfae`.

## Formalization Notes

- Both `\Cor{Mink}` (`\label{CMink}`, line 523) and `\Cor{Höld}` (`\label{CHöld}`, line 563) state
  $k \in \mathbb{N}$ ($\{1, 2, \dots\}$) and deduce continuity in `(c) ⇒ (d)` by invoking
  `\Thm{cont}` (`\label{Tcont}`, line 558), which requires $k \ge 2$. When $k = 1$, both coordinate
  addition and coordinate multiplication on $(0, \infty)^1$ reduce to the identity, so taking
  $f_0 = f_1 = \text{`posJumpGen`}$ satisfies assertions `(a)`, `(b)`, and `(c)` with equality
  while $f_0$ and $f_1$ are discontinuous (`cor_mink_k_eq_one_counterexample`,
  `cor_hold_k_eq_one_counterexample`). Imposing $1 < k$ restores the full four-way equivalence
  in both corollaries.
-/

@[expose] public section

namespace Papers.arxiv_2511_05411

open Filter Finset Real Set Topology
open scoped Matrix

/-! ### 1. General Continuous-Surjective $\varphi = \Phi$ Specialization -/

section SurjectiveComposition

private lemma tfae_four {p₁ p₂ p₃ p₄ : Prop} (h₁₂ : p₁ → p₂) (h₂₃ : p₂ → p₃)
    (h₃₄ : p₃ → p₄) (h₄₁ : p₄ → p₁) :
    List.TFAE [p₁, p₂, p₃, p₄] := by
  have h₂ : p₂ ↔ p₁ := ⟨fun h ↦ h₄₁ (h₃₄ (h₂₃ h)), h₁₂⟩
  have h₃ : p₃ ↔ p₁ := ⟨fun h ↦ h₄₁ (h₃₄ h), fun h ↦ h₂₃ (h₁₂ h)⟩
  have h₄ : p₄ ↔ p₁ := ⟨h₄₁, fun h ↦ h₃₄ (h₂₃ (h₁₂ h))⟩
  exact List.tfae_of_forall (b := p₁) (by simp [h₂, h₃, h₄])

private lemma fin_two_vec_eq {α : Type*} (z : Fin 2 → α) : (fun i ↦ z i) = ![z 0, z 1] := by
  ext i
  fin_cases i <;> rfl

private lemma cons_apply_eq {α β : Type*} (g : α → β) (a b : α) :
    (fun i : Fin 2 ↦ g (![a, b] i)) = ![g a, g b] := by
  ext i
  fin_cases i <;> rfl

/-- Four-way characterization of multivariable generalized quasi-arithmetic mean inequalities for
$1 < k$, strictly increasing generators $f_0 \colon I_0 \to \mathbb{R}$ and
$f_j \colon I_j \to \mathbb{R}$ on nonempty open intervals, and a continuous, separately strictly
monotone, surjective operation $\varphi \colon \prod_j I_j \to I_0$: unweighted $n$-variable
inequality, weighted $n$-variable inequality, unweighted two-variable inequality, and continuity of
$f_0$ and all $f_j$ together with concavity of
$u \mapsto f_0(\varphi(j \mapsto f_j^{-1}(u_j)))$ on $\prod_j \mathrm{range}(f_j)$. -/
theorem genQuasiArithMean_surjective_comp_tfae {k : ℕ} (hk : 1 < k)
    {I₀ : Set ℝ} [Nonempty I₀] [I₀.OrdConnected] (hI₀ : IsOpen I₀)
    {I : Fin k → Set ℝ} [∀ j, Nonempty (I j)] [∀ j, (I j).OrdConnected]
    (hI : ∀ j, IsOpen (I j))
    {f₀ : I₀ → ℝ} (hf₀ : StrictMono f₀)
    {f : ∀ j, I j → ℝ} (hf : ∀ j, StrictMono (f j))
    {φ : (∀ j, I j) → I₀} (hφ_mono : IsSeparatelyStrictMono φ)
    (hφ_cont : Continuous φ) (hφ_surj : Function.Surjective φ) :
    List.TFAE
      [∀ n : ℕ, 0 < n → ∀ x : Fin n → ∀ j, I j,
        (genQuasiArithMean f₀ n (fun i ↦ φ (x i)) : ℝ) ≤
          (φ (fun j ↦ genQuasiArithMean (f j) n (fun i ↦ x i j)) : ℝ),
       ∀ n : ℕ, 0 < n → ∀ (x : Fin n → ∀ j, I j) (w : Fin n → ℝ), w ∈ weightCone n →
        (weightedGenQuasiArithMean f₀ n (fun i ↦ φ (x i)) w : ℝ) ≤
          (φ (fun j ↦ weightedGenQuasiArithMean (f j) n (fun i ↦ x i j) w) : ℝ),
       ∀ x y : ∀ j, I j,
        (genQuasiArithMean f₀ 2 ![φ x, φ y] : ℝ) ≤
          (φ (fun j ↦ genQuasiArithMean (f j) 2 ![x j, y j]) : ℝ),
       Continuous f₀ ∧ (∀ j : Fin k, Continuous (f j)) ∧
        ConcaveOn ℝ (Set.univ.pi fun j ↦ Set.range (f j))
          (fun u ↦ f₀ (φ (fun j ↦ Function.invFun (f j) (u j))))] := by
  let Φ : (∀ j, I j) → ℝ := fun z ↦ (φ z : ℝ)
  have hΦ_usc : UpperSemicontinuous Φ := (continuous_subtype_val.comp hφ_cont).upperSemicontinuous
  refine tfae_four
    (genQuasiArithMean_comp_le_iff_weighted hf₀ hf φ hΦ_usc).mp ?_ ?_ ?_
  · intro hb x y
    have h2 := hb 2 zero_lt_two ![x, y] (fun _ ↦ (1 : ℝ))
      (const_mem_weightCone zero_lt_two zero_lt_one)
    have hxj : ∀ j : Fin k, (fun i : Fin 2 ↦ ![x, y] i j) = ![x j, y j] :=
      fun j ↦ cons_apply_eq (fun z ↦ z j) x y
    simpa only [cons_apply_eq, hxj, weightedGenQuasiArithMean_const_one _ zero_lt_two] using h2
  · intro hc
    have hineq₂ : ∀ z : Fin 2 → ∀ j, I j,
        genQuasiArithMean f₀ 2 (fun i ↦ φ (z i)) ≤
          φ (fun j ↦ genQuasiArithMean (f j) 2 (fun i ↦ z i j)) := by
      intro z
      have hz₀ : (fun i : Fin 2 ↦ φ (z i)) = ![φ (z 0), φ (z 1)] := fin_two_vec_eq _
      have hzj : ∀ j : Fin k, (fun i : Fin 2 ↦ z i j) = ![z 0 j, z 1 j] :=
        fun j ↦ fin_two_vec_eq _
      simpa only [hz₀, hzj, ← Subtype.coe_le_coe] using hc (z 0) (z 1)
    obtain ⟨hf_cont, hf₀_range, -, -⟩ :=
      continuous_of_genQuasiArithMean_comp_le_of_isSeparatelyContinuous hk hI₀ hI hf₀ hf
        hφ_mono (Continuous.isSeparatelyContinuous hφ_cont) one_lt_two hineq₂
    have hf₀_cont : Continuous f₀ :=
      continuous_iff_continuousAt.mpr fun y ↦ hf₀_range y (hφ_surj y)
    let D : Set (Fin k → ℝ) := Set.univ.pi fun j ↦ Set.range (f j)
    let Ψ : (Fin k → ℝ) → ℝ := fun u ↦ f₀ (φ (fun j ↦ Function.invFun (f j) (u j)))
    have hD_conv : Convex ℝ D := convex_pi fun j _ ↦
      Continuous.convexHull_range_eq_range (hf_cont j) ▸ convex_convexHull ℝ (Set.range (f j))
    have hΨ_cont : ContinuousOn Ψ D := by
      have hgen_cont : ContinuousOn (fun u : Fin k → ℝ ↦ fun j : Fin k ↦ genInv (f j) (u j)) D :=
        continuousOn_pi.mpr fun j ↦
          (Continuous.convexHull_range_eq_range (hf_cont j) ▸ continuousOn_genInv (hf j)).comp
            (continuous_apply j).continuousOn fun u hu ↦ hu j trivial
      refine ((hf₀_cont.comp hφ_cont).comp_continuousOn hgen_cont).congr fun u hu ↦ ?_
      dsimp only [Ψ, Function.comp_apply]
      congr 2
      funext j
      exact (genInv_eq_invFun (hf j) (hu j trivial)).symm
    refine ⟨hf₀_cont, hf_cont, ?_⟩
    refine neg_convexOn_iff.mp
      (TauCeti.convexOn_of_midpoint hD_conv hΨ_cont.neg.upperSemicontinuousOn fun u hu v hv ↦ ?_)
    choose x hx using fun j : Fin k ↦ hu j trivial
    choose y hy using fun j : Fin k ↦ hv j trivial
    have hΨu : Ψ u = f₀ (φ x) := by
      dsimp only [Ψ]
      congr 2
      funext j
      rw [← hx j, Function.leftInverse_invFun (hf j).injective (x j)]
    have hΨv : Ψ v = f₀ (φ y) := by
      dsimp only [Ψ]
      congr 2
      funext j
      rw [← hy j, Function.leftInverse_invFun (hf j).injective (y j)]
    have hΨmid : Ψ (midpoint ℝ u v) =
        f₀ (φ (fun j ↦ genQuasiArithMean (f j) 2 ![x j, y j])) := by
      dsimp only [Ψ]
      congr 2
      funext j
      rw [genQuasiArithMean_eq_invFun (hf j) (hf_cont j) zero_lt_two ![x j, y j]]
      congr 1
      simp only [midpoint_eq_smul_add, invOf_eq_inv, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat, hx j, hy j]
      ring
    have hmean₀ : f₀ (genQuasiArithMean f₀ 2 ![φ x, φ y]) = (f₀ (φ x) + f₀ (φ y)) / 2 := by
      simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat] using
        apply_genQuasiArithMean_of_continuous hf₀ hf₀_cont zero_lt_two ![φ x, φ y]
    have hle : (Ψ u + Ψ v) / 2 ≤ Ψ (midpoint ℝ u v) := by
      rw [hΨu, hΨv, ← hmean₀, hΨmid]
      exact hf₀.monotone (Subtype.coe_le_coe.mp (hc x y))
    simp only [Pi.neg_apply]
    linarith
  · rintro ⟨hf₀_cont, hf_cont, hΨ_conc⟩
    let D : Set (Fin k → ℝ) := Set.univ.pi fun j ↦ Set.range (f j)
    let Ψ : (Fin k → ℝ) → ℝ := fun u ↦ f₀ (φ (fun j ↦ Function.invFun (f j) (u j)))
    have hD_eq : (Set.univ.pi fun j ↦ convexHull ℝ (Set.range (f j))) = D := by
      ext u
      simp [D, Continuous.convexHull_range_eq_range (hf_cont _)]
    have hΨ_apply : ∀ z : ∀ j, I j, Ψ (fun j ↦ f j (z j)) = f₀ (φ z) := by
      intro z
      dsimp only [Ψ]
      congr 2
      funext j
      exact Function.leftInverse_invFun (hf j).injective (z j)
    have hΨ_mono : IsSeparatelyMonoOn Ψ D := by
      rw [isSeparatelyMonoOn_iff]
      intro u hu v hv j hne hle
      refine hf₀.monotone (hφ_mono.isSeparatelyMono _ _ j (fun j' hj' ↦ ?_) ?_)
      · rw [hne j' hj']
      · rw [← genInv_eq_invFun (hf j) (hu j trivial), ← genInv_eq_invFun (hf j) (hv j trivial)]
        exact monotoneOn_genInv (hf j)
          (subset_convexHull ℝ (Set.range (f j)) (hu j trivial))
          (subset_convexHull ℝ (Set.range (f j)) (hv j trivial)) hle
    exact genQuasiArithMean_comp_le_of_exists_concaveOn hI hf₀ hf φ hΦ_usc
      (dense_preimageContinuitySet_subtype (zero_lt_one.trans hk) hI hf₀.monotone hφ_mono)
      ⟨Ψ, hD_eq.symm ▸ hΨ_conc, hD_eq.symm ▸ hΨ_mono,
        fun z ↦ (hΨ_apply z).ge, fun t ↦ (hΨ_apply t.1).le⟩

end SurjectiveComposition

/-! ### 2. Minkowski-Type Generalized Quasi-Arithmetic Mean Inequality -/

section MinkowskiInequality

/-- Transformed sum functional $\Psi(u) = f_0(\sum_{j=1}^k f_j^{-1}(u_j))$ associated with the
Minkowski-type generalized quasi-arithmetic mean inequality on $(0, \infty)$. -/
noncomputable def minkowskiPsi {k : ℕ} (hk : 0 < k) (f₀ : Set.Ioi (0 : ℝ) → ℝ)
    (f : Fin k → Set.Ioi (0 : ℝ) → ℝ) (u : Fin k → ℝ) : ℝ :=
  f₀ (posSumMap k hk (fun j ↦ Function.invFun (f j) (u j)))

/-- Explicit definitional unfolding of `minkowskiPsi`. -/
theorem minkowskiPsi_def {k : ℕ} (hk : 0 < k) (f₀ : Set.Ioi (0 : ℝ) → ℝ)
    (f : Fin k → Set.Ioi (0 : ℝ) → ℝ) (u : Fin k → ℝ) :
    minkowskiPsi hk f₀ f u = f₀ (posSumMap k hk (fun j ↦ Function.invFun (f j) (u j))) := rfl

@[simp]
theorem minkowskiPsi_apply_range {k : ℕ} (hk : 0 < k) (f₀ : Set.Ioi (0 : ℝ) → ℝ)
    {f : Fin k → Set.Ioi (0 : ℝ) → ℝ} (hf : ∀ j, StrictMono (f j))
    (x : Fin k → Set.Ioi (0 : ℝ)) :
    minkowskiPsi hk f₀ f (fun j ↦ f j (x j)) = f₀ (posSumMap k hk x) := by
  rw [minkowskiPsi_def]
  congr 2
  funext j
  exact Function.leftInverse_invFun (hf j).injective (x j)

/-- Four-way characterization of Minkowski-type inequalities for generalized quasi-arithmetic means
on $(0, \infty)$ when $1 < k$ and $f_0, f_1, \dots, f_k \colon (0, \infty) \to \mathbb{R}$ are
strictly increasing: unweighted $n$-variable sum inequality, weighted $n$-variable sum inequality,
unweighted two-variable sum inequality, and continuity of $f_0, f_1, \dots, f_k$ together with
concavity of `minkowskiPsi` on $\prod_j \mathrm{range}(f_j)$. -/
theorem minkowski_genQuasiArithMean_tfae {k : ℕ} (hk : 1 < k)
    {f₀ : Set.Ioi (0 : ℝ) → ℝ} (hf₀ : StrictMono f₀)
    {f : Fin k → Set.Ioi (0 : ℝ) → ℝ} (hf : ∀ j, StrictMono (f j)) :
    List.TFAE
      [∀ n : ℕ, 0 < n → ∀ x : Fin n → Fin k → Set.Ioi (0 : ℝ),
        (genQuasiArithMean f₀ n (fun i ↦ posSumMap k (zero_lt_one.trans hk) (x i)) : ℝ) ≤
          ∑ j : Fin k, (genQuasiArithMean (f j) n (fun i ↦ x i j) : ℝ),
       ∀ n : ℕ, 0 < n → ∀ (x : Fin n → Fin k → Set.Ioi (0 : ℝ)) (w : Fin n → ℝ),
        w ∈ weightCone n →
          (weightedGenQuasiArithMean f₀ n
            (fun i ↦ posSumMap k (zero_lt_one.trans hk) (x i)) w : ℝ) ≤
            ∑ j : Fin k, (weightedGenQuasiArithMean (f j) n (fun i ↦ x i j) w : ℝ),
       ∀ x y : Fin k → Set.Ioi (0 : ℝ),
        (genQuasiArithMean f₀ 2
          ![posSumMap k (zero_lt_one.trans hk) x, posSumMap k (zero_lt_one.trans hk) y] : ℝ) ≤
          ∑ j : Fin k, (genQuasiArithMean (f j) 2 ![x j, y j] : ℝ),
       Continuous f₀ ∧ (∀ j : Fin k, Continuous (f j)) ∧
        ConcaveOn ℝ (Set.univ.pi fun j ↦ Set.range (f j))
          (minkowskiPsi (zero_lt_one.trans hk) f₀ f)] :=
  genQuasiArithMean_surjective_comp_tfae hk isOpen_Ioi (fun _ ↦ isOpen_Ioi) hf₀ hf
    (isSeparatelyStrictMono_posSumMap (zero_lt_one.trans hk))
    (continuous_posSumMap (zero_lt_one.trans hk))
    (surjective_posSumMap (zero_lt_one.trans hk))

private lemma not_continuous_posJumpGen : ¬ Continuous posJumpGen :=
  fun hc ↦ not_continuousAt_posJumpGen_two hc.continuousAt

private lemma posSumMap_one_eq (z : Fin 1 → Set.Ioi (0 : ℝ)) :
    posSumMap 1 zero_lt_one z = z 0 :=
  Subtype.ext (by simp [coe_posSumMap])

/-- Sharpness of $1 < k$ in `minkowski_genQuasiArithMean_tfae`: for $k = 1$, taking
$f_0 = f_1 = \text{`posJumpGen`}$ on $(0, \infty)$ satisfies strict monotonicity and the
unweighted, weighted, and two-variable Minkowski-type inequalities (all with equality), yet neither
$f_0$ nor $f_1$ is continuous. -/
theorem cor_mink_k_eq_one_counterexample :
    let f₀ : Set.Ioi (0 : ℝ) → ℝ := posJumpGen
    let f : Fin 1 → Set.Ioi (0 : ℝ) → ℝ := fun _ ↦ posJumpGen
    StrictMono f₀ ∧ (∀ j, StrictMono (f j)) ∧
      (∀ n : ℕ, 0 < n → ∀ x : Fin n → Fin 1 → Set.Ioi (0 : ℝ),
        (genQuasiArithMean f₀ n (fun i ↦ posSumMap 1 zero_lt_one (x i)) : ℝ) ≤
          ∑ j : Fin 1, (genQuasiArithMean (f j) n (fun i ↦ x i j) : ℝ)) ∧
      (∀ n : ℕ, 0 < n → ∀ (x : Fin n → Fin 1 → Set.Ioi (0 : ℝ)) (w : Fin n → ℝ),
        w ∈ weightCone n →
          (weightedGenQuasiArithMean f₀ n (fun i ↦ posSumMap 1 zero_lt_one (x i)) w : ℝ) ≤
            ∑ j : Fin 1, (weightedGenQuasiArithMean (f j) n (fun i ↦ x i j) w : ℝ)) ∧
      (∀ x y : Fin 1 → Set.Ioi (0 : ℝ),
        (genQuasiArithMean f₀ 2 ![posSumMap 1 zero_lt_one x, posSumMap 1 zero_lt_one y] : ℝ) ≤
          ∑ j : Fin 1, (genQuasiArithMean (f j) 2 ![x j, y j] : ℝ)) ∧
      ¬ Continuous f₀ ∧ ¬ Continuous (f 0) := by
  refine ⟨strictMono_posJumpGen, fun _ ↦ strictMono_posJumpGen, ?_, ?_, ?_,
    not_continuous_posJumpGen, not_continuous_posJumpGen⟩
  · intro n _ x
    simp [posSumMap_one_eq]
  · intro n _ x w _
    simp [posSumMap_one_eq]
  · intro x y
    simp [posSumMap_one_eq]

private lemma strictMono_sq_Ioi : StrictMono (fun x : Set.Ioi (0 : ℝ) ↦ (x : ℝ) ^ 2) :=
  fun x _ hxy ↦ pow_lt_pow_left₀ (Subtype.coe_lt_coe.mp hxy) x.2.le (by decide)

private lemma continuous_sq_Ioi : Continuous (fun x : Set.Ioi (0 : ℝ) ↦ (x : ℝ) ^ 2) :=
  continuous_subtype_val.pow 2

private lemma range_sq_Ioi :
    Set.range (fun x : Set.Ioi (0 : ℝ) ↦ (x : ℝ) ^ 2) = Set.Ioi (0 : ℝ) := by
  ext u
  simp only [Set.mem_range, Set.mem_Ioi]
  refine ⟨?_, fun hu ↦ ⟨⟨sqrt u, sqrt_pos.mpr hu⟩, sq_sqrt hu.le⟩⟩
  rintro ⟨x, rfl⟩
  exact sq_pos_of_pos x.2

private lemma invFun_sq_Ioi {u : ℝ} (hu : 0 < u) :
    Function.invFun (fun x : Set.Ioi (0 : ℝ) ↦ (x : ℝ) ^ 2) u = ⟨sqrt u, sqrt_pos.mpr hu⟩ := by
  have hsq : ((⟨sqrt u, sqrt_pos.mpr hu⟩ : Set.Ioi (0 : ℝ)) : ℝ) ^ 2 = u := sq_sqrt hu.le
  simpa only [hsq] using
    Function.leftInverse_invFun strictMono_sq_Ioi.injective ⟨sqrt u, sqrt_pos.mpr hu⟩

private lemma concaveOn_sqrt_mul_pos :
    ConcaveOn ℝ (Set.univ.pi fun _ : Fin 2 ↦ Set.Ioi (0 : ℝ))
      (fun u : Fin 2 → ℝ ↦ √(u 0) * √(u 1)) := by
  refine ⟨convex_pi fun _ _ ↦ convex_Ioi 0, fun u hu v hv a b ha hb _ ↦ ?_⟩
  have hu0 : 0 ≤ u 0 := (hu 0 trivial).le
  have hu1 : 0 ≤ u 1 := (hu 1 trivial).le
  have hv0 : 0 ≤ v 0 := (hv 0 trivial).le
  have hv1 : 0 ≤ v 1 := (hv 1 trivial).le
  dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hlhs : 0 ≤ a * (√(u 0) * √(u 1)) + b * (√(v 0) * √(v 1)) := by positivity
  have hrhs : 0 ≤ √(a * u 0 + b * v 0) * √(a * u 1 + b * v 1) := by positivity
  refine (sq_le_sq₀ hlhs hrhs).mp ?_
  have hsq_rhs : (√(a * u 0 + b * v 0) * √(a * u 1 + b * v 1)) ^ 2 =
      (a * (√(u 0)) ^ 2 + b * (√(v 0)) ^ 2) * (a * (√(u 1)) ^ 2 + b * (√(v 1)) ^ 2) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt hu0, Real.sq_sqrt hv0, Real.sq_sqrt hu1, Real.sq_sqrt hv1]
  have hdiff :
      (a * (√(u 0)) ^ 2 + b * (√(v 0)) ^ 2) * (a * (√(u 1)) ^ 2 + b * (√(v 1)) ^ 2) -
        (a * (√(u 0) * √(u 1)) + b * (√(v 0) * √(v 1))) ^ 2 =
      a * b * (√(u 0) * √(v 1) - √(v 0) * √(u 1)) ^ 2 := by ring
  have hnonneg : 0 ≤ a * b * (√(u 0) * √(v 1) - √(v 0) * √(u 1)) ^ 2 := by positivity
  linarith

/-- Intended-domain $k = 2$ quadratic Minkowski witness on $(0, \infty)$: taking
$f_0(x) = x^2$ and $f_j(x) = x^2$ satisfies strict monotonicity, continuity, concavity of
`minkowskiPsi` (with $\Psi(u_0, u_1) = (\sqrt{u_0} + \sqrt{u_1})^2$ on $(0, \infty)^2$), and
the unweighted, weighted, and two-variable quadratic Minkowski inequalities. -/
theorem minkowski_sq_witness :
    let f₀ : Set.Ioi (0 : ℝ) → ℝ := fun x ↦ (x : ℝ) ^ 2
    let f : Fin 2 → Set.Ioi (0 : ℝ) → ℝ := fun _ x ↦ (x : ℝ) ^ 2
    StrictMono f₀ ∧ (∀ j, StrictMono (f j)) ∧
      Continuous f₀ ∧ (∀ j, Continuous (f j)) ∧
      (∀ u ∈ Set.univ.pi (fun _ : Fin 2 ↦ Set.Ioi (0 : ℝ)),
        minkowskiPsi zero_lt_two f₀ f u = (√(u 0) + √(u 1)) ^ 2) ∧
      ConcaveOn ℝ (Set.univ.pi fun j ↦ Set.range (f j)) (minkowskiPsi zero_lt_two f₀ f) ∧
      (∀ n : ℕ, 0 < n → ∀ x : Fin n → Fin 2 → Set.Ioi (0 : ℝ),
        (genQuasiArithMean f₀ n (fun i ↦ posSumMap 2 zero_lt_two (x i)) : ℝ) ≤
          ∑ j : Fin 2, (genQuasiArithMean (f j) n (fun i ↦ x i j) : ℝ)) ∧
      (∀ n : ℕ, 0 < n → ∀ (x : Fin n → Fin 2 → Set.Ioi (0 : ℝ)) (w : Fin n → ℝ),
        w ∈ weightCone n →
          (weightedGenQuasiArithMean f₀ n (fun i ↦ posSumMap 2 zero_lt_two (x i)) w : ℝ) ≤
            ∑ j : Fin 2, (weightedGenQuasiArithMean (f j) n (fun i ↦ x i j) w : ℝ)) ∧
      (∀ x y : Fin 2 → Set.Ioi (0 : ℝ),
        (genQuasiArithMean f₀ 2 ![posSumMap 2 zero_lt_two x, posSumMap 2 zero_lt_two y] : ℝ) ≤
          ∑ j : Fin 2, (genQuasiArithMean (f j) 2 ![x j, y j] : ℝ)) := by
  let f₀ : Set.Ioi (0 : ℝ) → ℝ := fun x ↦ (x : ℝ) ^ 2
  let f : Fin 2 → Set.Ioi (0 : ℝ) → ℝ := fun _ x ↦ (x : ℝ) ^ 2
  let S : Set (Fin 2 → ℝ) := Set.univ.pi fun _ : Fin 2 ↦ Set.Ioi (0 : ℝ)
  have hS_conv : Convex ℝ S := convex_pi fun _ _ ↦ convex_Ioi 0
  have hrange_pi : (Set.univ.pi fun j ↦ Set.range (f j)) = S := by
    ext u
    simp [f, S, range_sq_Ioi]
  have hΨ_eq : ∀ u ∈ S, minkowskiPsi zero_lt_two f₀ f u = (√(u 0) + √(u 1)) ^ 2 := by
    intro u hu
    rw [minkowskiPsi_def]
    dsimp only [f₀]
    rw [coe_posSumMap, Fin.sum_univ_two, invFun_sq_Ioi (hu 0 trivial),
      invFun_sq_Ioi (hu 1 trivial)]
  have hconc_lin : ConcaveOn ℝ S (fun u : Fin 2 → ℝ ↦ u 0 + u 1) :=
    ⟨hS_conv, fun _ _ _ _ _ _ _ _ _ ↦ by
      dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith⟩
  have hconc_model : ConcaveOn ℝ S (fun u : Fin 2 → ℝ ↦ u 0 + u 1 + 2 * (√(u 0) * √(u 1))) :=
    hconc_lin.add (concaveOn_sqrt_mul_pos.smul zero_le_two)
  have hconc :
      ConcaveOn ℝ (Set.univ.pi fun j ↦ Set.range (f j)) (minkowskiPsi zero_lt_two f₀ f) := by
    rw [hrange_pi]
    refine hconc_model.congr fun u hu ↦ ?_
    rw [hΨ_eq u hu, add_sq, Real.sq_sqrt (hu 0 trivial).le, Real.sq_sqrt (hu 1 trivial).le]
    ring
  have htfae := minkowski_genQuasiArithMean_tfae (f₀ := f₀) (f := f) one_lt_two strictMono_sq_Ioi
    (fun _ : Fin 2 ↦ strictMono_sq_Ioi)
  have hd : Continuous f₀ ∧ (∀ j : Fin 2, Continuous (f j)) ∧
      ConcaveOn ℝ (Set.univ.pi fun j ↦ Set.range (f j)) (minkowskiPsi zero_lt_two f₀ f) :=
    ⟨continuous_sq_Ioi, fun _ ↦ continuous_sq_Ioi, hconc⟩
  exact ⟨strictMono_sq_Ioi, fun _ ↦ strictMono_sq_Ioi, continuous_sq_Ioi,
    fun _ ↦ continuous_sq_Ioi, hΨ_eq, hconc,
    (htfae.out 4 1).mp hd, (htfae.out 4 2).mp hd, (htfae.out 4 3).mp hd⟩

end MinkowskiInequality

/-! ### 3. Hölder-Type Generalized Quasi-Arithmetic Mean Inequality -/

section HolderInequality

/-- Transformed product functional $\Psi(u) = f_0(\prod_{j=1}^k f_j^{-1}(u_j))$ associated with the
Hölder-type generalized quasi-arithmetic mean inequality on $(0, \infty)$. -/
noncomputable def holderPsi {k : ℕ} (f₀ : Set.Ioi (0 : ℝ) → ℝ)
    (f : Fin k → Set.Ioi (0 : ℝ) → ℝ) (u : Fin k → ℝ) : ℝ :=
  f₀ (posProdMap k (fun j ↦ Function.invFun (f j) (u j)))

/-- Explicit definitional unfolding of `holderPsi`. -/
theorem holderPsi_def {k : ℕ} (f₀ : Set.Ioi (0 : ℝ) → ℝ)
    (f : Fin k → Set.Ioi (0 : ℝ) → ℝ) (u : Fin k → ℝ) :
    holderPsi f₀ f u = f₀ (posProdMap k (fun j ↦ Function.invFun (f j) (u j))) := rfl

@[simp]
theorem holderPsi_apply_range {k : ℕ} (f₀ : Set.Ioi (0 : ℝ) → ℝ)
    {f : Fin k → Set.Ioi (0 : ℝ) → ℝ} (hf : ∀ j, StrictMono (f j))
    (x : Fin k → Set.Ioi (0 : ℝ)) :
    holderPsi f₀ f (fun j ↦ f j (x j)) = f₀ (posProdMap k x) := by
  rw [holderPsi_def]
  congr 2
  funext j
  exact Function.leftInverse_invFun (hf j).injective (x j)

/-- Four-way characterization of Hölder-type inequalities for generalized quasi-arithmetic means on
$(0, \infty)$ when $1 < k$ and $f_0, f_1, \dots, f_k \colon (0, \infty) \to \mathbb{R}$ are strictly
increasing: unweighted $n$-variable product inequality, weighted $n$-variable product inequality,
unweighted two-variable product inequality, and continuity of $f_0, f_1, \dots, f_k$ together with
concavity of `holderPsi` on $\prod_j \mathrm{range}(f_j)$. -/
theorem holder_genQuasiArithMean_tfae {k : ℕ} (hk : 1 < k)
    {f₀ : Set.Ioi (0 : ℝ) → ℝ} (hf₀ : StrictMono f₀)
    {f : Fin k → Set.Ioi (0 : ℝ) → ℝ} (hf : ∀ j, StrictMono (f j)) :
    List.TFAE
      [∀ n : ℕ, 0 < n → ∀ x : Fin n → Fin k → Set.Ioi (0 : ℝ),
        (genQuasiArithMean f₀ n (fun i ↦ posProdMap k (x i)) : ℝ) ≤
          ∏ j : Fin k, (genQuasiArithMean (f j) n (fun i ↦ x i j) : ℝ),
       ∀ n : ℕ, 0 < n → ∀ (x : Fin n → Fin k → Set.Ioi (0 : ℝ)) (w : Fin n → ℝ),
        w ∈ weightCone n →
          (weightedGenQuasiArithMean f₀ n (fun i ↦ posProdMap k (x i)) w : ℝ) ≤
            ∏ j : Fin k, (weightedGenQuasiArithMean (f j) n (fun i ↦ x i j) w : ℝ),
       ∀ x y : Fin k → Set.Ioi (0 : ℝ),
        (genQuasiArithMean f₀ 2 ![posProdMap k x, posProdMap k y] : ℝ) ≤
          ∏ j : Fin k, (genQuasiArithMean (f j) 2 ![x j, y j] : ℝ),
       Continuous f₀ ∧ (∀ j : Fin k, Continuous (f j)) ∧
        ConcaveOn ℝ (Set.univ.pi fun j ↦ Set.range (f j)) (holderPsi f₀ f)] :=
  genQuasiArithMean_surjective_comp_tfae hk isOpen_Ioi (fun _ ↦ isOpen_Ioi) hf₀ hf
    (isSeparatelyStrictMono_posProdMap k)
    (continuous_posProdMap k)
    (surjective_posProdMap (zero_lt_one.trans hk))

private lemma posProdMap_one_eq (z : Fin 1 → Set.Ioi (0 : ℝ)) :
    posProdMap 1 z = z 0 :=
  Subtype.ext (by simp [coe_posProdMap])

/-- Sharpness of $1 < k$ in `holder_genQuasiArithMean_tfae`: for $k = 1$, taking
$f_0 = f_1 = \text{`posJumpGen`}$ on $(0, \infty)$ satisfies strict monotonicity and the
unweighted, weighted, and two-variable Hölder-type inequalities (all with equality), yet neither
$f_0$ nor $f_1$ is continuous. -/
theorem cor_hold_k_eq_one_counterexample :
    let f₀ : Set.Ioi (0 : ℝ) → ℝ := posJumpGen
    let f : Fin 1 → Set.Ioi (0 : ℝ) → ℝ := fun _ ↦ posJumpGen
    StrictMono f₀ ∧ (∀ j, StrictMono (f j)) ∧
      (∀ n : ℕ, 0 < n → ∀ x : Fin n → Fin 1 → Set.Ioi (0 : ℝ),
        (genQuasiArithMean f₀ n (fun i ↦ posProdMap 1 (x i)) : ℝ) ≤
          ∏ j : Fin 1, (genQuasiArithMean (f j) n (fun i ↦ x i j) : ℝ)) ∧
      (∀ n : ℕ, 0 < n → ∀ (x : Fin n → Fin 1 → Set.Ioi (0 : ℝ)) (w : Fin n → ℝ),
        w ∈ weightCone n →
          (weightedGenQuasiArithMean f₀ n (fun i ↦ posProdMap 1 (x i)) w : ℝ) ≤
            ∏ j : Fin 1, (weightedGenQuasiArithMean (f j) n (fun i ↦ x i j) w : ℝ)) ∧
      (∀ x y : Fin 1 → Set.Ioi (0 : ℝ),
        (genQuasiArithMean f₀ 2 ![posProdMap 1 x, posProdMap 1 y] : ℝ) ≤
          ∏ j : Fin 1, (genQuasiArithMean (f j) 2 ![x j, y j] : ℝ)) ∧
      ¬ Continuous f₀ ∧ ¬ Continuous (f 0) := by
  refine ⟨strictMono_posJumpGen, fun _ ↦ strictMono_posJumpGen, ?_, ?_, ?_,
    not_continuous_posJumpGen, not_continuous_posJumpGen⟩
  · intro n _ x
    simp [posProdMap_one_eq]
  · intro n _ x w _
    simp [posProdMap_one_eq]
  · intro x y
    simp [posProdMap_one_eq]

/-- Intended-domain $k = 2$ Cauchy–Schwarz witness on $(0, \infty)$: taking $f_0(x) = x$ and
$f_j(x) = x^2$ satisfies strict monotonicity, continuity, concavity of `holderPsi` (with
$\Psi(u_0, u_1) = \sqrt{u_0}\sqrt{u_1}$ on $(0, \infty)^2$), and the unweighted, weighted, and
two-variable Cauchy–Schwarz inequalities. -/
theorem holder_cauchy_schwarz_witness :
    let f₀ : Set.Ioi (0 : ℝ) → ℝ := fun x ↦ (x : ℝ)
    let f : Fin 2 → Set.Ioi (0 : ℝ) → ℝ := fun _ x ↦ (x : ℝ) ^ 2
    StrictMono f₀ ∧ (∀ j, StrictMono (f j)) ∧
      Continuous f₀ ∧ (∀ j, Continuous (f j)) ∧
      (∀ u ∈ Set.univ.pi (fun _ : Fin 2 ↦ Set.Ioi (0 : ℝ)),
        holderPsi f₀ f u = √(u 0) * √(u 1)) ∧
      ConcaveOn ℝ (Set.univ.pi fun j ↦ Set.range (f j)) (holderPsi f₀ f) ∧
      (∀ n : ℕ, 0 < n → ∀ x : Fin n → Fin 2 → Set.Ioi (0 : ℝ),
        (genQuasiArithMean f₀ n (fun i ↦ posProdMap 2 (x i)) : ℝ) ≤
          ∏ j : Fin 2, (genQuasiArithMean (f j) n (fun i ↦ x i j) : ℝ)) ∧
      (∀ n : ℕ, 0 < n → ∀ (x : Fin n → Fin 2 → Set.Ioi (0 : ℝ)) (w : Fin n → ℝ),
        w ∈ weightCone n →
          (weightedGenQuasiArithMean f₀ n (fun i ↦ posProdMap 2 (x i)) w : ℝ) ≤
            ∏ j : Fin 2, (weightedGenQuasiArithMean (f j) n (fun i ↦ x i j) w : ℝ)) ∧
      (∀ x y : Fin 2 → Set.Ioi (0 : ℝ),
        (genQuasiArithMean f₀ 2 ![posProdMap 2 x, posProdMap 2 y] : ℝ) ≤
          ∏ j : Fin 2, (genQuasiArithMean (f j) 2 ![x j, y j] : ℝ)) := by
  let f₀ : Set.Ioi (0 : ℝ) → ℝ := fun x ↦ (x : ℝ)
  let f : Fin 2 → Set.Ioi (0 : ℝ) → ℝ := fun _ x ↦ (x : ℝ) ^ 2
  let S : Set (Fin 2 → ℝ) := Set.univ.pi fun _ : Fin 2 ↦ Set.Ioi (0 : ℝ)
  have hf₀_mono : StrictMono f₀ := fun _ _ h ↦ h
  have hrange_pi : (Set.univ.pi fun j ↦ Set.range (f j)) = S := by
    ext u
    simp [f, S, range_sq_Ioi]
  have hΨ_eq : ∀ u ∈ S, holderPsi f₀ f u = √(u 0) * √(u 1) := by
    intro u hu
    rw [holderPsi_def]
    dsimp only [f₀]
    rw [coe_posProdMap, Fin.prod_univ_two, invFun_sq_Ioi (hu 0 trivial),
      invFun_sq_Ioi (hu 1 trivial)]
  have hconc : ConcaveOn ℝ (Set.univ.pi fun j ↦ Set.range (f j)) (holderPsi f₀ f) := by
    rw [hrange_pi]
    exact concaveOn_sqrt_mul_pos.congr fun u hu ↦ (hΨ_eq u hu).symm
  have htfae := holder_genQuasiArithMean_tfae (f₀ := f₀) (f := f) one_lt_two hf₀_mono
    (fun _ : Fin 2 ↦ strictMono_sq_Ioi)
  have hd : Continuous f₀ ∧ (∀ j : Fin 2, Continuous (f j)) ∧
      ConcaveOn ℝ (Set.univ.pi fun j ↦ Set.range (f j)) (holderPsi f₀ f) :=
    ⟨continuous_subtype_val, fun _ ↦ continuous_sq_Ioi, hconc⟩
  exact ⟨hf₀_mono, fun _ ↦ strictMono_sq_Ioi, continuous_subtype_val,
    fun _ ↦ continuous_sq_Ioi, hΨ_eq, hconc,
    (htfae.out 4 1).mp hd, (htfae.out 4 2).mp hd, (htfae.out 4 3).mp hd⟩

end HolderInequality

end Papers.arxiv_2511_05411
