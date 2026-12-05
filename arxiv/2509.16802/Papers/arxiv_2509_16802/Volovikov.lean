module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Dupre la Tour, Kaito Fujii,
   "Discrepancy And Fair Division For Non-Additive Valuations", arXiv:2509.16802,
   https://arxiv.org/abs/2509.16802. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16802.Barycentric
public import Papers.arxiv_2509_16802.WordComplex
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Volovikov's Theorem on Bounded-Multiplicity Word Complexes

Proves Volovikov's equivariant zero theorem on the bounded-multiplicity word semi-simplicial set
`wordSimplicialSet G D r` for elementary abelian `p`-groups `G = Fin ν → ZMod p`:

- `exists_equivMap_bar`: every free `G`-semi-simplicial set admits a `G`-equivariant classifying
  map into `barSimplicialSet G`.
- `volovikov_wordComplex_two`: for `p = 2` and `D = m + 1` (`D + 1 ≤ |G| * r`), any continuous
  face-compatible `G`-equivariant map into `Fin (m + 1) → ℝ` with nontrivial characters has a
  common zero.
- `volovikov_wordComplex_odd`: for an odd prime `p` and `D = 2 * (m + 1)` (`D + 1 ≤ |G| * r`),
  any continuous face-compatible `G`-equivariant map into `Fin (m + 1) → ℂ` with nontrivial
  characters has a common zero.
-/

public section

namespace Papers.arxiv_2509_16802

open scoped BigOperators

/-! ### 1. Equivariant Classifying Map into `barSimplicialSet G` -/

private def orbitSetoid {G : Type} [AddCommGroup G] {Y : SemiSimplicialSet}
    (aY : FreeGAction G Y) : Setoid (Y.Simplex 0) where
  r v₁ v₂ := ∃ g : G, aY.act g v₁ = v₂
  iseqv :=
    { refl := fun v ↦ ⟨0, aY.act_zero v⟩
      symm := fun {v₁ v₂} ⟨g, hg⟩ ↦
        ⟨-g, by rw [← hg, ← aY.act_add, neg_add_cancel, aY.act_zero]⟩
      trans := fun {v₁ v₂ v₃} ⟨g, hg⟩ ⟨h, hh⟩ ↦
        ⟨h + g, by rw [aY.act_add, hg, hh]⟩ }

/-- Every free `G`-semi-simplicial set admits a `G`-equivariant map into `barSimplicialSet G`. -/
theorem exists_equivMap_bar {G : Type} [AddCommGroup G] {Y : SemiSimplicialSet}
    (aY : FreeGAction G Y) :
    Nonempty (EquivSemiSimplicialMap aY (barFreeGAction G)) := by
  classical
  let s := orbitSetoid aY
  let rep : Y.Simplex 0 → Y.Simplex 0 := fun v ↦ Quotient.out (Quotient.mk s v)
  have hrep_rel : ∀ v : Y.Simplex 0, ∃ g : G, aY.act g (rep v) = v := fun v ↦
    @Quotient.exact _ s (rep v) v (Quotient.out_eq (Quotient.mk s v))
  let ψ₀ : Y.Simplex 0 → G := fun v ↦ Classical.choose (hrep_rel v)
  have hψ₀ : ∀ v : Y.Simplex 0, aY.act (ψ₀ v) (rep v) = v := fun v ↦
    Classical.choose_spec (hrep_rel v)
  have hrep_act : ∀ (g : G) (v : Y.Simplex 0), rep (aY.act g v) = rep v := by
    intro g v
    dsimp only [rep]
    congr 1
    exact Quotient.sound ⟨-g, by rw [← aY.act_add, neg_add_cancel, aY.act_zero]⟩
  have hψ₀_act : ∀ (g : G) (v : Y.Simplex 0), ψ₀ (aY.act g v) = g + ψ₀ v := by
    intro g v
    have h1 : aY.act (ψ₀ (aY.act g v)) (rep v) = aY.act (g + ψ₀ v) (rep v) := by
      calc aY.act (ψ₀ (aY.act g v)) (rep v)
          = aY.act (ψ₀ (aY.act g v)) (rep (aY.act g v)) := by rw [hrep_act]
        _ = aY.act g v := hψ₀ (aY.act g v)
        _ = aY.act g (aY.act (ψ₀ v) (rep v)) := by rw [hψ₀]
        _ = aY.act (g + ψ₀ v) (rep v) := (aY.act_add g (ψ₀ v) (rep v)).symm
    have h2 : aY.act (ψ₀ (aY.act g v) - (g + ψ₀ v)) (rep v) = rep v := by
      rw [sub_eq_add_neg, add_comm, aY.act_add, h1, ← aY.act_add, neg_add_cancel, aY.act_zero]
    exact sub_eq_zero.mp (aY.act_free h2)
  refine ⟨{
    toFun := fun {q} σ i ↦ ψ₀ (Y.map (vertexEmb i) σ)
    map_eq := fun {p q} α σ ↦ by
      funext i
      change ψ₀ (Y.map (vertexEmb i) (Y.map α σ)) = ψ₀ (Y.map (vertexEmb (α i)) σ)
      rw [← Y.map_comp]
      have hemb : (vertexEmb i).trans α = vertexEmb (α i) :=
        RelEmbedding.ext fun _ ↦ rfl
      rw [hemb]
    equivariant := fun {q} g σ ↦ by
      funext i
      change ψ₀ (Y.map (vertexEmb i) (aY.act g σ)) = g + ψ₀ (Y.map (vertexEmb i) σ)
      rw [← aY.act_map, hψ₀_act] }⟩

/-! ### 2. Compactness and Uniform Oscillation Control on `wordSimplicialSet` -/

private def constBoundedWord {G : Type} [Zero G] [DecidableEq G] (D r : ℕ) (hr : 1 ≤ r) :
    (wordSimplicialSet G D r).Simplex 0 where
  le_dim := Nat.zero_le D
  word _ := 0
  count_le g := by
    change (Finset.univ.filter fun _ : Fin 1 ↦ (0 : G) = g).card ≤ r
    have hle : (Finset.univ.filter fun _ : Fin 1 ↦ (0 : G) = g).card ≤
        (Finset.univ : Finset (Fin 1)).card := Finset.card_filter_le _ _
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    omega

private theorem probSimplex_nonempty (k : ℕ) : (probSimplex (k + 1)).Nonempty := by
  refine ⟨fun i ↦ if i = 0 then 1 else 0, fun i ↦ by dsimp only; split_ifs <;> norm_num, ?_⟩
  simp

private theorem exists_pos_lower_bound {G : Type} [Finite G] [DecidableEq G] [Zero G]
    {E : Type*} [NormedAddCommGroup E] {D r M : ℕ} (hr : 1 ≤ r) (hM : 0 < M)
    (F : ∀ q : ℕ, (wordSimplicialSet G D r).Simplex q → (Fin (q + 1) → ℝ) → (Fin M → E))
    (hcont : ∀ (q : ℕ) (σ : (wordSimplicialSet G D r).Simplex q),
      ContinuousOn (F q σ) (probSimplex (q + 1)))
    (hnz : ∀ (q : ℕ) (σ : (wordSimplicialSet G D r).Simplex q) (t : Fin (q + 1) → ℝ),
      t ∈ probSimplex (q + 1) → ∃ j : Fin M, F q σ t j ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (q : ℕ) (σ : (wordSimplicialSet G D r).Simplex q) (t : Fin (q + 1) → ℝ),
        t ∈ probSimplex (q + 1) → ∃ j : Fin M, ε ≤ ‖F q σ t j‖ := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : ∀ q : Fin (D + 1), Fintype ((wordSimplicialSet G D r).Simplex q.val) :=
    fun q ↦ Fintype.ofInjective (fun σ : BoundedWord G D r q.val ↦ σ.word)
      (fun _ _ h ↦ BoundedWord.ext h)
  let S := (q : Fin (D + 1)) × (wordSimplicialSet G D r).Simplex q.val
  have hS_ne : (Finset.univ : Finset S).Nonempty :=
    ⟨⟨⟨0, Nat.succ_pos D⟩, constBoundedWord D r hr⟩, Finset.mem_univ _⟩
  have hmin : ∀ x : S,
      ∃ c : ℝ, 0 < c ∧
        ∀ t ∈ probSimplex (x.1.val + 1), c ≤ ∑ j : Fin M, ‖F x.1.val x.2 t j‖ := by
    intro ⟨q, σ⟩
    have hcontSum :
        ContinuousOn (fun t ↦ ∑ j : Fin M, ‖F q.val σ t j‖) (probSimplex (q.val + 1)) := by
      have hterm : ∀ j : Fin M,
          ContinuousOn (fun t ↦ ‖F q.val σ t j‖) (probSimplex (q.val + 1)) :=
        fun j ↦ ((continuous_apply j).comp_continuousOn (hcont q.val σ)).norm
      exact Finset.induction_on (Finset.univ : Finset (Fin M))
        (by simpa using (continuousOn_const : ContinuousOn (fun _ ↦ (0 : ℝ)) _))
        (fun a s ha ih ↦ by
          refine ((hterm a).add ih).congr fun t _ ↦ ?_
          simp [Finset.sum_insert ha])
    obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
      (isCompact_probSimplex (q.val + 1)).exists_isMinOn (probSimplex_nonempty q.val) hcontSum
    obtain ⟨j₀, hj₀⟩ := hnz q.val σ t₀ ht₀_mem
    have hpos : 0 < ∑ j : Fin M, ‖F q.val σ t₀ j‖ := by
      have h1 : 0 < ‖F q.val σ t₀ j₀‖ := norm_pos_iff.mpr hj₀
      have h2 : ‖F q.val σ t₀ j₀‖ ≤ ∑ j : Fin M, ‖F q.val σ t₀ j‖ :=
        Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j₀)
      linarith
    exact ⟨∑ j : Fin M, ‖F q.val σ t₀ j‖, hpos, fun t ht ↦ ht₀_min ht⟩
  let c : S → ℝ := fun x ↦ Classical.choose (hmin x)
  have hc_pos : ∀ x : S, 0 < c x := fun x ↦ (Classical.choose_spec (hmin x)).1
  have hc_le : ∀ (x : S) (t : Fin (x.1.val + 1) → ℝ),
      t ∈ probSimplex (x.1.val + 1) → c x ≤ ∑ j : Fin M, ‖F x.1.val x.2 t j‖ :=
    fun x ↦ (Classical.choose_spec (hmin x)).2
  let c₀ : ℝ := (Finset.univ : Finset S).inf' hS_ne c
  have hc₀_pos : 0 < c₀ := (Finset.lt_inf'_iff hS_ne).mpr fun x _ ↦ hc_pos x
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  refine ⟨c₀ / (M : ℝ), div_pos hc₀_pos hM_pos, fun q σ t ht ↦ ?_⟩
  let x : S := ⟨⟨q, Nat.lt_succ_of_le σ.le_dim⟩, σ⟩
  have hsum_ge : c₀ ≤ ∑ j : Fin M, ‖F q σ t j‖ :=
    le_trans (Finset.inf'_le c (Finset.mem_univ x)) (hc_le x t ht)
  by_contra hall
  push Not at hall
  have hlt : ∑ j : Fin M, ‖F q σ t j‖ < ∑ _j : Fin M, c₀ / (M : ℝ) := by
    have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ hall j
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ _ (ne_of_gt hM_pos)] at hlt
  linarith

private theorem dist_le_l1 {k : ℕ} (t₁ t₂ : Fin k → ℝ) :
    dist t₁ t₂ ≤ ∑ i : Fin k, |t₁ i - t₂ i| := by
  rw [dist_pi_le_iff (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  intro i
  rw [Real.dist_eq]
  exact Finset.single_le_sum (f := fun a ↦ |t₁ a - t₂ a|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)

private theorem exists_sdIter_oscillation {G : Type} [Finite G] [DecidableEq G] [Zero G]
    {E : Type*} [NormedAddCommGroup E] {D r M : ℕ} (hr : 1 ≤ r)
    (F : ∀ q : ℕ, (wordSimplicialSet G D r).Simplex q → (Fin (q + 1) → ℝ) → (Fin M → E))
    (hcont : ∀ (q : ℕ) (σ : (wordSimplicialSet G D r).Simplex q),
      ContinuousOn (F q σ) (probSimplex (q + 1)))
    {η : ℝ} (hη : 0 < η) :
    ∃ m : ℕ,
      ∀ {q : ℕ} (τ : (sdIter m (wordSimplicialSet G D r)).Simplex q)
        (i₁ i₂ : Fin (q + 1)) (j : Fin M),
        ‖F (carrierDeg m τ) (carrierSimplex m τ) (vertexCoords m τ i₁) j -
          F (carrierDeg m τ) (carrierSimplex m τ) (vertexCoords m τ i₂) j‖ < η := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : ∀ q : Fin (D + 1), Fintype ((wordSimplicialSet G D r).Simplex q.val) :=
    fun q ↦ Fintype.ofInjective (fun σ : BoundedWord G D r q.val ↦ σ.word)
      (fun _ _ h ↦ BoundedWord.ext h)
  let S := (q : Fin (D + 1)) × (wordSimplicialSet G D r).Simplex q.val
  have hS_ne : (Finset.univ : Finset S).Nonempty :=
    ⟨⟨⟨0, Nat.succ_pos D⟩, constBoundedWord D r hr⟩, Finset.mem_univ _⟩
  have huc : ∀ x : S,
      ∃ δ : ℝ, 0 < δ ∧
        ∀ t₁ ∈ probSimplex (x.1.val + 1), ∀ t₂ ∈ probSimplex (x.1.val + 1),
          dist t₁ t₂ < δ → ∀ j : Fin M, ‖F x.1.val x.2 t₁ j - F x.1.val x.2 t₂ j‖ < η := by
    intro ⟨q, σ⟩
    have hU := Metric.uniformContinuousOn_iff.mp
      ((isCompact_probSimplex (q.val + 1)).uniformContinuousOn_of_continuous (hcont q.val σ))
    obtain ⟨δ, hδ_pos, hδ⟩ := hU η hη
    refine ⟨δ, hδ_pos, fun t₁ ht₁ t₂ ht₂ hdist j ↦ ?_⟩
    have hlt := hδ t₁ ht₁ t₂ ht₂ hdist
    rw [dist_pi_lt_iff hη] at hlt
    simpa [dist_eq_norm] using hlt j
  let δ : S → ℝ := fun x ↦ Classical.choose (huc x)
  have hδ_pos : ∀ x : S, 0 < δ x := fun x ↦ (Classical.choose_spec (huc x)).1
  have hδ_spec : ∀ x : S, ∀ t₁ ∈ probSimplex (x.1.val + 1), ∀ t₂ ∈ probSimplex (x.1.val + 1),
      dist t₁ t₂ < δ x → ∀ j : Fin M, ‖F x.1.val x.2 t₁ j - F x.1.val x.2 t₂ j‖ < η :=
    fun x ↦ (Classical.choose_spec (huc x)).2
  let δ₀ : ℝ := (Finset.univ : Finset S).inf' hS_ne δ
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hS_ne).mpr fun x _ ↦ hδ_pos x
  have hratio_lt : (D : ℝ) / ((D : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity : (0 : ℝ) < (D : ℝ) + 1)]
    linarith
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hδ₀_pos two_pos) hratio_lt
  refine ⟨m, fun {q} τ i₁ i₂ j ↦ ?_⟩
  have hD : ∀ (k : ℕ), (wordSimplicialSet G D r).Simplex k → k ≤ D := fun _ σ ↦ σ.le_dim
  have hcdeg : carrierDeg m τ ≤ D := carrierDeg_le hD m τ
  let x : S := ⟨⟨carrierDeg m τ, Nat.lt_succ_of_le hcdeg⟩, carrierSimplex m τ⟩
  have hdist : dist (vertexCoords m τ i₁) (vertexCoords m τ i₂) < δ x := by
    have h1 := dist_le_l1 (vertexCoords m τ i₁) (vertexCoords m τ i₂)
    have h2 := vertexCoords_l1_dist_le hD m τ i₁ i₂
    have h3 : 2 * ((D : ℝ) / ((D : ℝ) + 1)) ^ m < δ₀ := by linarith
    have h4 : δ₀ ≤ δ x := Finset.inf'_le δ (Finset.mem_univ x)
    linarith
  exact hδ_spec x (vertexCoords m τ i₁) (vertexCoords_mem_probSimplex m τ i₁)
    (vertexCoords m τ i₂) (vertexCoords_mem_probSimplex m τ i₂) hdist j

/-! ### 3. Volovikov's Theorem for `p = 2` -/

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

/-- **Volovikov's theorem (`p = 2`)** on `wordSimplicialSet (Fin ν → ZMod 2) (m + 1) r`:
if `(m + 1) + 1 ≤ 2^ν * r`, then any continuous face-compatible equivariant map into
`Fin (m + 1) → ℝ` with nonzero characters `α j` has a common zero. -/
theorem volovikov_wordComplex_two {ν m r : ℕ} (hr : 1 ≤ r)
    (hcap : (m + 1) + 1 ≤ Fintype.card (Fin ν → ZMod 2) * r)
    (α : Fin (m + 1) → (Fin ν → ZMod 2)) (hα : ∀ j, α j ≠ 0)
    (F : ∀ q : ℕ, (wordSimplicialSet (Fin ν → ZMod 2) (m + 1) r).Simplex q →
      (Fin (q + 1) → ℝ) → (Fin (m + 1) → ℝ))
    (hcont : ∀ (q : ℕ) (σ : (wordSimplicialSet (Fin ν → ZMod 2) (m + 1) r).Simplex q),
      ContinuousOn (F q σ) (probSimplex (q + 1)))
    (hcompat : ∀ {p q : ℕ} (β : Fin (p + 1) ↪o Fin (q + 1))
      (σ : (wordSimplicialSet (Fin ν → ZMod 2) (m + 1) r).Simplex q) (t : Fin (p + 1) → ℝ),
      t ∈ probSimplex (p + 1) → F p ((wordSimplicialSet _ _ _).map β σ) t = F q σ (pushSimplex β t))
    (hequiv : ∀ (q : ℕ) (g : Fin ν → ZMod 2)
      (σ : (wordSimplicialSet (Fin ν → ZMod 2) (m + 1) r).Simplex q)
      (t : Fin (q + 1) → ℝ) (j : Fin (m + 1)),
      F q ((wordFreeGAction (Fin ν → ZMod 2) (m + 1) r).act g σ) t j =
        (if zmodDot (α j) g = 0 then (1 : ℝ) else -1) * F q σ t j) :
    ∃ (q : ℕ) (σ : (wordSimplicialSet (Fin ν → ZMod 2) (m + 1) r).Simplex q)
      (t : Fin (q + 1) → ℝ), t ∈ probSimplex (q + 1) ∧ ∀ j : Fin (m + 1), F q σ t j = 0 := by
  classical
  by_contra hno
  have hnz : ∀ (q : ℕ) (σ : (wordSimplicialSet (Fin ν → ZMod 2) (m + 1) r).Simplex q)
      (t : Fin (q + 1) → ℝ), t ∈ probSimplex (q + 1) → ∃ j : Fin (m + 1), F q σ t j ≠ 0 := by
    intro q σ t ht
    by_contra hall
    push Not at hall
    exact hno ⟨q, σ, t, ht, hall⟩
  obtain ⟨ε, hε_pos, hε⟩ := exists_pos_lower_bound hr (Nat.succ_pos m) F hcont hnz
  obtain ⟨m_sd, hm_sd⟩ := exists_sdIter_oscillation hr F hcont (half_pos hε_pos)
  let G := Fin ν → ZMod 2
  let X := wordSimplicialSet G (m + 1) r
  let aX := wordFreeGAction G (m + 1) r
  let Y := sdIter m_sd X
  let aY := sdIterFreeGAction m_sd aX
  obtain ⟨Ψ⟩ := exists_equivMap_bar aY
  let evalV : Y.Simplex 0 → Fin (m + 1) → ℝ := fun v ↦
    F (carrierDeg m_sd v) (carrierSimplex m_sd v) (vertexCoords m_sd v 0)
  have hevalV_act : ∀ (g : G) (v : Y.Simplex 0) (j : Fin (m + 1)),
      evalV (aY.act g v) j = (if zmodDot (α j) g = 0 then (1 : ℝ) else -1) * evalV v j := by
    intro g v j
    have h1 := congrFun (eval_faceCompat_act aX F m_sd g v 0) j
    exact h1.trans (hequiv _ g _ _ j)
  have hevalV_abs_act : ∀ (g : G) (v : Y.Simplex 0) (j : Fin (m + 1)),
      |evalV (aY.act g v) j| = |evalV v j| := by
    intro g v j
    rw [hevalV_act, abs_mul]
    split_ifs <;> simp
  have hevalV_osc : ∀ {q : ℕ} (τ : Y.Simplex q) (i₁ i₂ : Fin (q + 1)) (j : Fin (m + 1)),
      |evalV (Y.map (vertexEmb i₁) τ) j - evalV (Y.map (vertexEmb i₂) τ) j| < ε / 2 := by
    intro q τ i₁ i₂ j
    have h1 := congrFun (eval_faceCompat_vertex F hcompat m_sd τ i₁) j
    have h2 := congrFun (eval_faceCompat_vertex F hcompat m_sd τ i₂) j
    dsimp only [evalV]
    rw [h1, h2]
    simpa [Real.norm_eq_abs] using hm_sd τ i₁ i₂ j
  let U : Fin (m + 1) → ∀ q : ℕ, Set (Y.Simplex q) :=
    fun j q ↦ { τ | ∀ i : Fin (q + 1), ε / 2 ≤ |evalV (Y.map (vertexEmb i) τ) j| }
  have hsub : ∀ (j : Fin (m + 1)) {p q : ℕ} (β : Fin (p + 1) ↪o Fin (q + 1)) (τ : Y.Simplex q),
      τ ∈ U j q → Y.map β τ ∈ U j p := by
    intro j p q β τ hτ i
    have hemb : (vertexEmb i).trans β = vertexEmb (β i) := RelEmbedding.ext fun _ ↦ rfl
    change ε / 2 ≤ |evalV (Y.map (vertexEmb i) (Y.map β τ)) j|
    rw [← Y.map_comp, hemb]
    exact hτ (β i)
  have hcov : ∀ (q : ℕ) (τ : Y.Simplex q), ∃ j : Fin (m + 1), τ ∈ U j q := by
    intro q τ
    let v₀ := Y.map (vertexEmb 0) τ
    obtain ⟨j, hj⟩ := hε (carrierDeg m_sd v₀) (carrierSimplex m_sd v₀) (vertexCoords m_sd v₀ 0)
      (vertexCoords_mem_probSimplex m_sd v₀ 0)
    refine ⟨j, fun i ↦ ?_⟩
    have hosc := hevalV_osc τ 0 i j
    have hv₀ : ε ≤ |evalV v₀ j| := by simpa [Real.norm_eq_abs, evalV] using hj
    have htri : |evalV v₀ j| - |evalV (Y.map (vertexEmb i) τ) j| ≤
        |evalV v₀ j - evalV (Y.map (vertexEmb i) τ) j| := abs_sub_abs_le_abs_sub _ _
    linarith
  let φs : Fin (m + 1) → SCochain Y (ZMod 2) 1 :=
    fun j ↦ pullbackSCochain Ψ.toSemiSimplicialMap (barCocycleOne 2 ν (α j))
  let h : Fin (m + 1) → SCochain Y (ZMod 2) 0 := fun j v ↦
    if evalV v j = 0 then 0
    else (if 0 < evalV v j then (0 : ZMod 2) else 1) - zmodDot (α j) (Ψ.toFun v 0)
  have hh_inv : ∀ j, IsGInvariantSCochain aY (h j) := by
    intro j g v
    dsimp only [h]
    by_cases hz : evalV v j = 0
    · have hz' : evalV (aY.act g v) j = 0 := by rw [hevalV_act, hz, mul_zero]
      rw [ite_eq_left hz', ite_eq_left hz]
    · have hz' : evalV (aY.act g v) j ≠ 0 := by
        intro h0
        have := hevalV_abs_act g v j
        rw [h0, abs_zero] at this
        exact hz (abs_eq_zero.mp this.symm)
      rw [ite_eq_right hz', ite_eq_right hz]
      have hψ : Ψ.toFun (aY.act g v) 0 = g + Ψ.toFun v 0 := by
        have := congrFun (Ψ.equivariant g v) 0
        exact this
      rw [hψ, zmodDot_add, hevalV_act]
      rcases zmod2_eq_zero_or_one (zmodDot (α j) g) with hg0 | hg1
      · rw [hg0, ite_eq_left rfl, one_mul, zero_add]
      · have hne : (1 : ZMod 2) ≠ 0 := one_ne_zero
        rw [hg1, ite_eq_right hne, neg_one_mul]
        by_cases hpos : 0 < evalV v j
        · have hneg : ¬ (0 < -evalV v j) := by linarith
          rw [ite_eq_left hpos, ite_eq_right hneg]
          have hchar : ∀ x : ZMod 2, (1 : ZMod 2) - (1 + x) = 0 - x := by
            intro x; fin_cases x <;> decide
          exact hchar _
        · have hneg : 0 < -evalV v j := by
            have hle := not_lt.mp hpos
            have hlt := lt_of_le_of_ne hle hz
            linarith
          rw [ite_eq_right hpos, ite_eq_left hneg]
          have hchar : ∀ x : ZMod 2, (0 : ZMod 2) - (1 + x) = 1 - x := by
            intro x; fin_cases x <;> decide
          exact hchar _
  let ψs : Fin (m + 1) → SCochain Y (ZMod 2) 1 := fun j ↦ φs j - sCobdry (h j)
  have hvan : ∀ (j : Fin (m + 1)) (e : Y.Simplex 1), e ∈ U j 1 → ψs j e = 0 := by
    intro j e he
    have hf0 : Y.face 0 e = Y.map (vertexEmb 1) e := by
      change Y.map (Fin.succAboveOrderEmb 0) e = Y.map (vertexEmb 1) e
      congr 1; exact RelEmbedding.ext fun k ↦ by fin_cases k; rfl
    have hf1 : Y.face 1 e = Y.map (vertexEmb 0) e := by
      change Y.map (Fin.succAboveOrderEmb 1) e = Y.map (vertexEmb 0) e
      congr 1; exact RelEmbedding.ext fun k ↦ by fin_cases k; rfl
    have hge0 : ε / 2 ≤ |evalV (Y.map (vertexEmb 0) e) j| := he 0
    have hge1 : ε / 2 ≤ |evalV (Y.map (vertexEmb 1) e) j| := he 1
    have hosc : |evalV (Y.map (vertexEmb 0) e) j - evalV (Y.map (vertexEmb 1) e) j| < ε / 2 :=
      hevalV_osc e 0 1 j
    have hnz0 : evalV (Y.map (vertexEmb 0) e) j ≠ 0 := fun h0 ↦ by
      rw [h0, abs_zero] at hge0; linarith
    have hnz1 : evalV (Y.map (vertexEmb 1) e) j ≠ 0 := fun h0 ↦ by
      rw [h0, abs_zero] at hge1; linarith
    have hsign : (0 < evalV (Y.map (vertexEmb 1) e) j) ↔ (0 < evalV (Y.map (vertexEmb 0) e) j) := by
      set a := evalV (Y.map (vertexEmb 0) e) j
      set b := evalV (Y.map (vertexEmb 1) e) j
      constructor
      · intro hb
        by_contra ha
        have ha' : a ≤ 0 := not_lt.mp ha
        have hab : |a - b| = b - a := by rw [abs_of_neg (by linarith)]; ring
        have hb' : |b| = b := abs_of_pos hb
        linarith
      · intro ha
        by_contra hb
        have hb' : b ≤ 0 := not_lt.mp hb
        have hab : |a - b| = a - b := abs_of_pos (by linarith)
        have ha' : |a| = a := abs_of_pos ha
        linarith
    have hψ0 : Ψ.toFun (Y.map (vertexEmb 0) e) 0 = Ψ.toFun e 0 := by
      have := congrFun (Ψ.map_eq (vertexEmb 0) e) 0; exact this
    have hψ1 : Ψ.toFun (Y.map (vertexEmb 1) e) 0 = Ψ.toFun e 1 := by
      have := congrFun (Ψ.map_eq (vertexEmb 1) e) 0; exact this
    have hscob : sCobdry (h j) e = h j (Y.map (vertexEmb 1) e) - h j (Y.map (vertexEmb 0) e) := by
      rw [sCobdry_zero_apply, hf0, hf1]
    have hφ_eq : φs j e = zmodDot (α j) (Ψ.toFun e 1 - Ψ.toFun e 0) := rfl
    have hsign_eq : (if 0 < evalV (Y.map (vertexEmb 1) e) j then (0 : ZMod 2) else 1) =
        (if 0 < evalV (Y.map (vertexEmb 0) e) j then (0 : ZMod 2) else 1) := by
      by_cases hp : 0 < evalV (Y.map (vertexEmb 0) e) j
      · rw [ite_eq_left hp, ite_eq_left (hsign.mpr hp)]
      · rw [ite_eq_right hp, ite_eq_right (fun h1 ↦ hp (hsign.mp h1))]
    change φs j e - sCobdry (h j) e = 0
    rw [hscob, hφ_eq, zmodDot_sub]
    simp only [h, ite_eq_right hnz0, ite_eq_right hnz1, hψ0, hψ1, hsign_eq]
    have hchar2 : ∀ a b : ZMod 2, a - b - (b - a) = 0 := by
      intro a b; fin_cases a <;> fin_cases b <;> decide
    have hsimp :
        (if 0 < evalV (Y.map (vertexEmb 0) e) j then (0 : ZMod 2) else 1) -
          zmodDot (α j) (Ψ.toFun e 1) -
        ((if 0 < evalV (Y.map (vertexEmb 0) e) j then (0 : ZMod 2) else 1) -
          zmodDot (α j) (Ψ.toFun e 0)) =
        zmodDot (α j) (Ψ.toFun e 0) - zmodDot (α j) (Ψ.toFun e 1) := by ring
    rw [hsimp]
    exact hchar2 _ _
  have hcup0 : sCupPow 1 ψs = 0 := sCupPow_eq_zero_of_cover 1 U hsub ψs hvan hcov
  obtain ⟨H, hHinv, hHeq⟩ := exists_sCobdry_sCupPow_sub aY 0 m φs ψs
    (fun j ↦ by
      rw [show φs j = pullbackSCochain Ψ.toSemiSimplicialMap (barCocycleOne 2 ν (α j)) from rfl,
        ← pullbackSCochain_sCobdry, sCobdry_barCocycleOne]; rfl)
    (fun j ↦ isGInvariant_pullback Ψ (isGInvariant_barCocycleOne 2 ν (α j)))
    (fun j ↦ ⟨h j, hh_inv j, rfl⟩)
  rw [hcup0] at hHeq
  have hcob : pullbackSCochain Ψ.toSemiSimplicialMap
      (sCupPow 1 (fun j ↦ barCocycleOne 2 ν (α j))) = sCobdry H := by
    rw [pullbackSCochain_sCupPow]
    exact sub_eq_zero.mp hHeq.symm
  exact not_coboundary_pullback_sCupPow_two
    (x0 := constBoundedWord (m + 1) r hr)
    (fun c hc ↦ wordSimplicialSet_exact_zero (by omega) hcap c hc)
    (fun q hq c hc ↦ wordSimplicialSet_exact_succ hq hcap c hc)
    (subdivIterChain aX m_sd) Ψ α hα H hHinv hcob

/-! ### 4. Sector Lifting and Volovikov's Theorem for Odd Primes `p` -/

private noncomputable def sectorIdx (p : ℕ) (z : ℂ) : ℤ :=
  ⌊(p : ℝ) * Complex.arg z / (2 * Real.pi)⌋

private noncomputable def sector (p : ℕ) (z : ℂ) : ZMod p :=
  (sectorIdx p z : ZMod p)

private def smallStep {p : ℕ} (a b : ZMod p) : ℤ :=
  if b = a then 0 else if b = a + 1 then 1 else if b = a - 1 then -1 else 0

private theorem sector_mul_exp (p : ℕ) [Fact p.Prime] (a : ZMod p) {z : ℂ} (hz : z ≠ 0) :
    sector p (Complex.exp ((2 * Real.pi * (a.val : ℝ) / (p : ℝ)) * Complex.I) * z) =
      sector p z + a := by
  set θ : ℝ := 2 * Real.pi * (a.val : ℝ) / (p : ℝ)
  have hθ_eq : (2 * (Real.pi : ℂ) * ((a.val : ℝ) : ℂ) / ((p : ℝ) : ℂ)) * Complex.I =
      (θ : ℂ) * Complex.I := by
    dsimp only [θ]; push_cast; rfl
  have hω_ne : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hangle : (Complex.arg (Complex.exp ((θ : ℂ) * Complex.I) * z) : Real.Angle) =
      (Complex.arg z + θ : ℝ) := by
    rw [Complex.arg_mul_coe_angle hω_ne hz]
    have hω_arg : (Complex.arg (Complex.exp ((θ : ℂ) * Complex.I)) : Real.Angle) =
        (θ : Real.Angle) := by
      have hexp : Complex.exp ((θ : ℂ) * Complex.I) =
          ((1 : ℝ) : ℂ) * (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) := by
        rw [Complex.exp_mul_I]; push_cast; ring
      rw [hexp]
      have hsub := Complex.arg_mul_cos_add_sin_mul_I_sub zero_lt_one θ
      rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub]
      exact ⟨⌊(Real.pi - θ) / (2 * Real.pi)⌋, hsub⟩
    rw [hω_arg, Real.Angle.coe_add, add_comm]
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hangle
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hscaled : (p : ℝ) * Complex.arg (Complex.exp ((θ : ℂ) * Complex.I) * z) / (2 * Real.pi) =
      (p : ℝ) * Complex.arg z / (2 * Real.pi) + (((a.val : ℤ) + (p : ℤ) * k : ℤ) : ℝ) := by
    have harg : Complex.arg (Complex.exp ((θ : ℂ) * Complex.I) * z) =
        Complex.arg z + θ + 2 * Real.pi * (k : ℝ) := by linarith
    rw [harg]
    dsimp only [θ]
    push_cast
    field_simp
    ring
  unfold sector sectorIdx
  rw [hθ_eq, hscaled, Int.floor_add_intCast]
  push_cast
  simp

private theorem abs_arg_lt_of_norm_sub_one_lt {w : ℂ} {p : ℕ} (hp : 3 ≤ p)
    (hw : ‖w - 1‖ < 1 / (2 * (p : ℝ))) :
    |Complex.arg w| < 1 / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hre_bound : |w.re - 1| ≤ ‖w - 1‖ := by
    simpa [Complex.sub_re, Complex.one_re] using Complex.abs_re_le_norm (w - 1)
  have him_bound : |w.im| ≤ ‖w - 1‖ := by
    simpa [Complex.sub_im, Complex.one_im] using Complex.abs_im_le_norm (w - 1)
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp
  have h12p : 1 / (2 * (p : ℝ)) ≤ 1 / 6 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hwre_gt : (5 : ℝ) / 6 < w.re := by
    have := (abs_lt.mp (lt_of_le_of_lt hre_bound hw)).1
    linarith
  have hw_pos : 0 < w.re := by linarith
  have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hw_pos; linarith
  have hcos_pos : 0 < Real.cos (Complex.arg w) := by
    rw [Complex.cos_arg hw_ne]
    exact div_pos hw_pos (norm_pos_iff.mpr hw_ne)
  have harg_lo : -(Real.pi / 2) < Complex.arg w := by
    by_contra hle
    have hle' : Complex.arg w ≤ -(Real.pi / 2) := not_lt.mp hle
    have hgt := Complex.neg_pi_lt_arg w
    have hcos_le : Real.cos (-Complex.arg w) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [Real.pi_pos])
    rw [Real.cos_neg] at hcos_le
    linarith
  have harg_hi : Complex.arg w < Real.pi / 2 := by
    by_contra hle
    have hle' : Real.pi / 2 ≤ Complex.arg w := not_lt.mp hle
    have hlepi := Complex.arg_le_pi w
    have hcos_le : Real.cos (Complex.arg w) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hle' (by linarith [Real.pi_pos])
    linarith
  have harg_eq : Complex.arg w = Real.arctan (w.im / w.re) := by
    rw [← Complex.tan_arg w, Real.arctan_tan harg_lo harg_hi]
  have habs_atan : |Real.arctan (w.im / w.re)| ≤ |w.im / w.re| := by
    rcases le_total 0 (w.im / w.re) with hnn | hnp
    · rw [abs_of_nonneg (Real.arctan_nonneg.mpr hnn), abs_of_nonneg hnn]
      exact Real.arctan_le_self hnn
    · have hnn' : 0 ≤ -(w.im / w.re) := by linarith
      rw [abs_of_nonpos (Real.arctan_le_zero.mpr hnp), abs_of_nonpos hnp, ← Real.arctan_neg]
      exact Real.arctan_le_self hnn'
  have hquot : |w.im / w.re| < 1 / (p : ℝ) := by
    rw [abs_div, abs_of_pos hw_pos, div_lt_div_iff₀ hw_pos hp_pos]
    have him_lt : |w.im| < 1 / (2 * (p : ℝ)) := lt_of_le_of_lt him_bound hw
    have hmul : |w.im| * (p : ℝ) < 1 / 2 := by
      have := mul_lt_mul_of_pos_right him_lt hp_pos
      have heq : 1 / (2 * (p : ℝ)) * (p : ℝ) = 1 / 2 := by field_simp
      linarith
    linarith
  rw [harg_eq]
  exact lt_of_le_of_lt habs_atan hquot

private theorem smallStep_eq_sub_of_close {p : ℕ} (hp : 3 ≤ p) {ε : ℝ} (hε : 0 < ε)
    {z₁ z₂ : ℂ} (hz₁ : ε / 2 ≤ ‖z₁‖) (hosc : ‖z₂ - z₁‖ < ε / (4 * (p : ℝ))) :
    ∃ K : ℤ,
      |(p : ℝ) * Complex.arg z₂ / (2 * Real.pi) - (p : ℝ) * Complex.arg z₁ / (2 * Real.pi) -
        (p : ℝ) * (K : ℝ)| < 1 / 3 ∧
      smallStep (sector p z₁) (sector p z₂) = sectorIdx p z₂ - sectorIdx p z₁ - (p : ℤ) * K := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hz₁_pos : 0 < ‖z₁‖ := by linarith
  have hz₁_ne : z₁ ≠ 0 := norm_pos_iff.mp hz₁_pos
  have hz₂_pos : 0 < ‖z₂‖ := by
    have htri : ‖z₁‖ - ‖z₂‖ ≤ ‖z₁ - z₂‖ := abs_sub_le_iff.mp (abs_norm_sub_norm_le z₁ z₂) |>.1
    have hnorm : ‖z₁ - z₂‖ = ‖z₂ - z₁‖ := norm_sub_rev z₁ z₂
    have h4p : ε / (4 * (p : ℝ)) < ε / 2 := by
      rw [div_lt_div_iff₀ (by positivity) two_pos]
      have : (3 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp
      nlinarith
    linarith
  have hz₂_ne : z₂ ≠ 0 := norm_pos_iff.mp hz₂_pos
  have hw_lt : ‖z₂ / z₁ - 1‖ < 1 / (2 * (p : ℝ)) := by
    have hsub : z₂ / z₁ - 1 = (z₂ - z₁) / z₁ := by field_simp
    rw [hsub, norm_div, div_lt_div_iff₀ hz₁_pos (by positivity)]
    have h1 : ‖z₂ - z₁‖ * (2 * (p : ℝ)) < ε / 2 := by
      have := mul_lt_mul_of_pos_right hosc (by positivity : (0 : ℝ) < 2 * (p : ℝ))
      have heq : ε / (4 * (p : ℝ)) * (2 * (p : ℝ)) = ε / 2 := by field_simp; ring
      linarith
    linarith
  have harg_lt : |Complex.arg (z₂ / z₁)| < 1 / (p : ℝ) := abs_arg_lt_of_norm_sub_one_lt hp hw_lt
  have hangle : (Complex.arg z₂ - Complex.arg z₁ : ℝ) = (Complex.arg (z₂ / z₁) : Real.Angle) := by
    rw [Complex.arg_div_coe_angle hz₂_ne hz₁_ne, Real.Angle.coe_sub]
  obtain ⟨K, hK⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hangle
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hdiff_eq :
      (p : ℝ) * Complex.arg z₂ / (2 * Real.pi) - (p : ℝ) * Complex.arg z₁ / (2 * Real.pi) -
        (p : ℝ) * (K : ℝ) =
      (p : ℝ) * Complex.arg (z₂ / z₁) / (2 * Real.pi) := by
    have harg :
        Complex.arg z₂ - Complex.arg z₁ - 2 * Real.pi * (K : ℝ) = Complex.arg (z₂ / z₁) := by
      linarith
    have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := ne_of_gt h2pi_pos
    field_simp
    linarith
  have hθ_lt : |(p : ℝ) * Complex.arg (z₂ / z₁) / (2 * Real.pi)| < 1 / 3 := by
    rw [abs_div, abs_mul, abs_of_pos hp_pos, abs_of_pos h2pi_pos,
      div_lt_div_iff₀ h2pi_pos (by norm_num)]
    have h1 : (p : ℝ) * |Complex.arg (z₂ / z₁)| < 1 := by
      have := mul_lt_mul_of_pos_left harg_lt hp_pos
      have heq : (p : ℝ) * (1 / (p : ℝ)) = 1 := by field_simp
      linarith
    have hpi := Real.pi_gt_three
    linarith
  refine ⟨K, hdiff_eq ▸ hθ_lt, ?_⟩
  set m₁ := sectorIdx p z₁
  set m₂ := sectorIdx p z₂
  set x₁ := (p : ℝ) * Complex.arg z₁ / (2 * Real.pi)
  set x₂ := (p : ℝ) * Complex.arg z₂ / (2 * Real.pi)
  have hm₁_le : (m₁ : ℝ) ≤ x₁ := Int.floor_le x₁
  have hm₁_lt : x₁ < (m₁ : ℝ) + 1 := Int.lt_floor_add_one x₁
  have hm₂_le : (m₂ : ℝ) ≤ x₂ := Int.floor_le x₂
  have hm₂_lt : x₂ < (m₂ : ℝ) + 1 := Int.lt_floor_add_one x₂
  have hθ_abs := abs_lt.mp (hdiff_eq ▸ hθ_lt)
  have hreal_lo : (-4 : ℝ) / 3 < ((m₂ - m₁ - (p : ℤ) * K : ℤ) : ℝ) := by
    push_cast; linarith
  have hreal_hi : ((m₂ - m₁ - (p : ℤ) * K : ℤ) : ℝ) < (4 : ℝ) / 3 := by
    push_cast; linarith
  have hint_lo : -1 ≤ m₂ - m₁ - (p : ℤ) * K := by
    have hlt : (-2 : ℤ) < m₂ - m₁ - (p : ℤ) * K :=
      Int.cast_lt (R := ℝ).mp (by push_cast; linarith)
    omega
  have hint_hi : m₂ - m₁ - (p : ℤ) * K ≤ 1 := by
    have hlt : m₂ - m₁ - (p : ℤ) * K < (2 : ℤ) :=
      Int.cast_lt (R := ℝ).mp (by push_cast; linarith)
    omega
  have hp_ne1 : (1 : ZMod p) ≠ 0 := by
    intro h1
    have hdvd := (ZMod.natCast_eq_zero_iff 1 p).mp (by simpa using h1)
    have hle := Nat.le_of_dvd one_pos hdvd
    omega
  have hp_ne2 : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hmod : sector p z₂ - sector p z₁ = ((m₂ - m₁ - (p : ℤ) * K : ℤ) : ZMod p) := by
    unfold sector
    push_cast
    simp [m₁, m₂]
  have hcases : m₂ - m₁ - (p : ℤ) * K = 0 ∨ m₂ - m₁ - (p : ℤ) * K = 1 ∨
      m₂ - m₁ - (p : ℤ) * K = -1 := by omega
  rcases hcases with h0 | h1 | hneg1
  · rw [h0] at hmod ⊢
    have heq : sector p z₂ = sector p z₁ := sub_eq_zero.mp (by simpa using hmod)
    unfold smallStep
    rw [ite_eq_left heq]
  · rw [h1] at hmod ⊢
    have heq : sector p z₂ = sector p z₁ + 1 := eq_add_of_sub_eq' (by simpa using hmod)
    have hne0 : sector p z₂ ≠ sector p z₁ := by
      rw [heq]; intro h; apply hp_ne1; linear_combination h
    unfold smallStep
    rw [ite_eq_right hne0, ite_eq_left heq]
  · rw [hneg1] at hmod ⊢
    have heq : sector p z₂ = sector p z₁ - 1 := by
      have : sector p z₂ - sector p z₁ = -1 := by simpa using hmod
      linear_combination this
    have hne0 : sector p z₂ ≠ sector p z₁ := by
      rw [heq]; intro h; apply hp_ne1; linear_combination -h
    have hne1 : sector p z₂ ≠ sector p z₁ + 1 := by
      rw [heq]; intro h; apply hp_ne2; linear_combination -h
    unfold smallStep
    rw [ite_eq_right hne0, ite_eq_right hne1, ite_eq_left heq]

private theorem smallStep_cocycle {p : ℕ} (hp : 3 ≤ p) {ε : ℝ} (hε : 0 < ε)
    {z₀ z₁ z₂ : ℂ} (hz₀ : ε / 2 ≤ ‖z₀‖) (hz₁ : ε / 2 ≤ ‖z₁‖)
    (h01 : ‖z₁ - z₀‖ < ε / (4 * (p : ℝ))) (h12 : ‖z₂ - z₁‖ < ε / (4 * (p : ℝ)))
    (h02 : ‖z₂ - z₀‖ < ε / (4 * (p : ℝ))) :
    smallStep (sector p z₀) (sector p z₁) + smallStep (sector p z₁) (sector p z₂) =
      smallStep (sector p z₀) (sector p z₂) := by
  obtain ⟨K01, hθ01, hs01⟩ := smallStep_eq_sub_of_close hp hε hz₀ h01
  obtain ⟨K12, hθ12, hs12⟩ := smallStep_eq_sub_of_close hp hε hz₁ h12
  obtain ⟨K02, hθ02, hs02⟩ := smallStep_eq_sub_of_close hp hε hz₀ h02
  have hsum : |(p : ℝ) * ((K01 + K12 - K02 : ℤ) : ℝ)| < 1 := by
    have h1 := abs_lt.mp hθ01
    have h2 := abs_lt.mp hθ12
    have h3 := abs_lt.mp hθ02
    rw [abs_lt]
    push_cast
    constructor <;> linarith
  have hKeq : K01 + K12 = K02 := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    rw [abs_mul, abs_of_pos hp_pos] at hsum
    have hlt1 : |((K01 + K12 - K02 : ℤ) : ℝ)| < 1 := by
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp
      nlinarith [abs_nonneg ((K01 + K12 - K02 : ℤ) : ℝ)]
    have habs : |K01 + K12 - K02| < 1 := by exact_mod_cast hlt1
    have hpair := abs_lt.mp habs
    omega
  rw [hs01, hs12, hs02, ← hKeq]
  ring

private theorem smallStep_add_eq_self {p : ℕ} (c a b : ZMod p) :
    smallStep (a + c) (b + c) = smallStep a b := by
  unfold smallStep
  have h0 : (b + c = a + c) ↔ (b = a) := ⟨add_right_cancel, fun h ↦ h ▸ rfl⟩
  have h1 : (b + c = a + c + 1) ↔ (b = a + 1) := by
    rw [show a + c + 1 = (a + 1) + c by ring]
    exact ⟨add_right_cancel, fun h ↦ h ▸ rfl⟩
  have h2 : (b + c = a + c - 1) ↔ (b = a - 1) := by
    rw [show a + c - 1 = (a - 1) + c by ring]
    exact ⟨add_right_cancel, fun h ↦ h ▸ rfl⟩
  simp only [h0, h1, h2]

private theorem smallStep_cast_eq_sub {p : ℕ} (hp : 3 ≤ p) {a b : ZMod p}
    (hclose : b = a ∨ b = a + 1 ∨ b = a - 1) :
    ((smallStep a b : ℤ) : ZMod p) = b - a := by
  have hp_ne1 : (1 : ZMod p) ≠ 0 := by
    intro h1
    have hdvd := (ZMod.natCast_eq_zero_iff 1 p).mp (by simpa using h1)
    have hle := Nat.le_of_dvd one_pos hdvd
    omega
  have hp_ne2 : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    omega
  rcases hclose with rfl | rfl | rfl
  · simp [smallStep]
  · have hne : a + 1 ≠ a := fun h ↦ hp_ne1 (by linear_combination h)
    simp [smallStep, hne]
  · have hne0 : a - 1 ≠ a := fun h ↦ hp_ne1 (by linear_combination -h)
    have hne1 : a - 1 ≠ a + 1 := fun h ↦ hp_ne2 (by linear_combination -h)
    simp [smallStep, hne0, hne1]

/-- **Volovikov's theorem (odd prime `p`)** on `wordSimplicialSet (Fin ν → ZMod p) (2 * (m + 1)) r`:
if `2 * (m + 1) + 1 ≤ p^ν * r`, then any continuous face-compatible equivariant map into
`Fin (m + 1) → ℂ` with nonzero characters `α j` has a common zero. -/
theorem volovikov_wordComplex_odd (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) {ν m r : ℕ} (hr : 1 ≤ r)
    (hcap : 2 * (m + 1) + 1 ≤ Fintype.card (Fin ν → ZMod p) * r)
    (α : Fin (m + 1) → (Fin ν → ZMod p)) (hα : ∀ j, α j ≠ 0)
    (F : ∀ q : ℕ, (wordSimplicialSet (Fin ν → ZMod p) (2 * (m + 1)) r).Simplex q →
      (Fin (q + 1) → ℝ) → (Fin (m + 1) → ℂ))
    (hcont : ∀ (q : ℕ) (σ : (wordSimplicialSet (Fin ν → ZMod p) (2 * (m + 1)) r).Simplex q),
      ContinuousOn (F q σ) (probSimplex (q + 1)))
    (hcompat : ∀ {p' q : ℕ} (β : Fin (p' + 1) ↪o Fin (q + 1))
      (σ : (wordSimplicialSet (Fin ν → ZMod p) (2 * (m + 1)) r).Simplex q)
      (t : Fin (p' + 1) → ℝ),
      t ∈ probSimplex (p' + 1) →
      F p' ((wordSimplicialSet _ _ _).map β σ) t = F q σ (pushSimplex β t))
    (hequiv : ∀ (q : ℕ) (g : Fin ν → ZMod p)
      (σ : (wordSimplicialSet (Fin ν → ZMod p) (2 * (m + 1)) r).Simplex q)
      (t : Fin (q + 1) → ℝ) (j : Fin (m + 1)),
      F q ((wordFreeGAction (Fin ν → ZMod p) (2 * (m + 1)) r).act g σ) t j =
        Complex.exp ((2 * Real.pi * ((zmodDot (α j) g).val : ℝ) / (p : ℝ)) * Complex.I) *
          F q σ t j) :
    ∃ (q : ℕ) (σ : (wordSimplicialSet (Fin ν → ZMod p) (2 * (m + 1)) r).Simplex q)
      (t : Fin (q + 1) → ℝ), t ∈ probSimplex (q + 1) ∧ ∀ j : Fin (m + 1), F q σ t j = 0 := by
  classical
  have hp3 : 3 ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    omega
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  by_contra hno
  have hnz : ∀ (q : ℕ) (σ : (wordSimplicialSet (Fin ν → ZMod p) (2 * (m + 1)) r).Simplex q)
      (t : Fin (q + 1) → ℝ), t ∈ probSimplex (q + 1) → ∃ j : Fin (m + 1), F q σ t j ≠ 0 := by
    intro q σ t ht
    by_contra hall
    push Not at hall
    exact hno ⟨q, σ, t, ht, hall⟩
  obtain ⟨ε, hε_pos, hε⟩ := exists_pos_lower_bound hr (Nat.succ_pos m) F hcont hnz
  have hη_pos : 0 < ε / (4 * (p : ℝ)) := by positivity
  obtain ⟨m_sd, hm_sd⟩ := exists_sdIter_oscillation hr F hcont hη_pos
  let G := Fin ν → ZMod p
  let X := wordSimplicialSet G (2 * (m + 1)) r
  let aX := wordFreeGAction G (2 * (m + 1)) r
  let Y := sdIter m_sd X
  let aY := sdIterFreeGAction m_sd aX
  obtain ⟨Ψ⟩ := exists_equivMap_bar aY
  let evalV : Y.Simplex 0 → Fin (m + 1) → ℂ := fun v ↦
    F (carrierDeg m_sd v) (carrierSimplex m_sd v) (vertexCoords m_sd v 0)
  have hevalV_act : ∀ (g : G) (v : Y.Simplex 0) (j : Fin (m + 1)),
      evalV (aY.act g v) j =
        Complex.exp ((2 * Real.pi * ((zmodDot (α j) g).val : ℝ) / (p : ℝ)) * Complex.I) *
          evalV v j := by
    intro g v j
    have h1 := congrFun (eval_faceCompat_act aX F m_sd g v 0) j
    exact h1.trans (hequiv _ g _ _ j)
  have hevalV_norm_act : ∀ (g : G) (v : Y.Simplex 0) (j : Fin (m + 1)),
      ‖evalV (aY.act g v) j‖ = ‖evalV v j‖ := by
    intro g v j
    rw [hevalV_act, norm_mul]
    have h1 : ‖Complex.exp ((2 * Real.pi * ((zmodDot (α j) g).val : ℝ) / (p : ℝ)) * Complex.I)‖ =
        1 := by
      have := Complex.norm_exp_ofReal_mul_I (2 * Real.pi * ((zmodDot (α j) g).val : ℝ) / (p : ℝ))
      simpa using this
    rw [h1, one_mul]
  have hevalV_osc : ∀ {q : ℕ} (τ : Y.Simplex q) (i₁ i₂ : Fin (q + 1)) (j : Fin (m + 1)),
      ‖evalV (Y.map (vertexEmb i₁) τ) j - evalV (Y.map (vertexEmb i₂) τ) j‖ <
        ε / (4 * (p : ℝ)) := by
    intro q τ i₁ i₂ j
    have h1 := congrFun (eval_faceCompat_vertex F hcompat m_sd τ i₁) j
    have h2 := congrFun (eval_faceCompat_vertex F hcompat m_sd τ i₂) j
    dsimp only [evalV]
    rw [h1, h2]
    exact hm_sd τ i₁ i₂ j
  let U : Fin (m + 1) → ∀ q : ℕ, Set (Y.Simplex q) :=
    fun j q ↦ { τ | ∀ i : Fin (q + 1), ε / 2 ≤ ‖evalV (Y.map (vertexEmb i) τ) j‖ }
  have hsub : ∀ (j : Fin (m + 1)) {p' q : ℕ} (β : Fin (p' + 1) ↪o Fin (q + 1)) (τ : Y.Simplex q),
      τ ∈ U j q → Y.map β τ ∈ U j p' := by
    intro j p' q β τ hτ i
    have hemb : (vertexEmb i).trans β = vertexEmb (β i) := RelEmbedding.ext fun _ ↦ rfl
    change ε / 2 ≤ ‖evalV (Y.map (vertexEmb i) (Y.map β τ)) j‖
    rw [← Y.map_comp, hemb]
    exact hτ (β i)
  have hcov : ∀ (q : ℕ) (τ : Y.Simplex q), ∃ j : Fin (m + 1), τ ∈ U j q := by
    intro q τ
    let v₀ := Y.map (vertexEmb 0) τ
    obtain ⟨j, hj⟩ := hε (carrierDeg m_sd v₀) (carrierSimplex m_sd v₀) (vertexCoords m_sd v₀ 0)
      (vertexCoords_mem_probSimplex m_sd v₀ 0)
    refine ⟨j, fun i ↦ ?_⟩
    have hosc := hevalV_osc τ 0 i j
    have htri : ‖evalV v₀ j‖ - ‖evalV (Y.map (vertexEmb i) τ) j‖ ≤
        ‖evalV v₀ j - evalV (Y.map (vertexEmb i) τ) j‖ :=
      (abs_sub_le_iff.mp (abs_norm_sub_norm_le _ _)).1
    have h4p : ε / (4 * (p : ℝ)) < ε / 2 := by
      rw [div_lt_div_iff₀ (by positivity) two_pos]
      have : (3 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp3
      nlinarith
    linarith
  let cV : Fin (m + 1) → Y.Simplex 0 → ZMod p :=
    fun j v ↦ sector p (evalV v j) - zmodDot (α j) (Ψ.toFun v 0)
  have hcV_inv : ∀ (j : Fin (m + 1)) (g : G) (v : Y.Simplex 0),
      evalV v j ≠ 0 → cV j (aY.act g v) = cV j v := by
    intro j g v hne
    dsimp only [cV]
    have hψ : Ψ.toFun (aY.act g v) 0 = g + Ψ.toFun v 0 := congrFun (Ψ.equivariant g v) 0
    rw [hevalV_act, sector_mul_exp p (zmodDot (α j) g) hne, hψ, zmodDot_add]
    ring
  let Nval : Fin (m + 1) → Y.Simplex 1 → ℤ := fun j e ↦
    let v₀ := Y.map (vertexEmb 0) e
    let v₁ := Y.map (vertexEmb 1) e
    ((zmodDot (α j) (Ψ.toFun e 1 - Ψ.toFun e 0)).val : ℤ) -
      smallStep (sector p (evalV v₀ j)) (sector p (evalV v₁ j)) +
      ((cV j v₁).val : ℤ) - ((cV j v₀).val : ℤ)
  let h : Fin (m + 1) → SCochain Y (ZMod p) 1 := fun j e ↦
    if evalV (Y.map (vertexEmb 0) e) j ≠ 0 ∧ evalV (Y.map (vertexEmb 1) e) j ≠ 0 then
      ((Nval j e / (p : ℤ) : ℤ) : ZMod p)
    else 0
  have hh_inv : ∀ j, IsGInvariantSCochain aY (h j) := by
    intro j g e
    dsimp only [h]
    have hv0 : Y.map (vertexEmb 0) (aY.act g e) = aY.act g (Y.map (vertexEmb 0) e) :=
      (aY.act_map g (vertexEmb 0) e).symm
    have hv1 : Y.map (vertexEmb 1) (aY.act g e) = aY.act g (Y.map (vertexEmb 1) e) :=
      (aY.act_map g (vertexEmb 1) e).symm
    have hnz_iff :
        (evalV (Y.map (vertexEmb 0) (aY.act g e)) j ≠ 0 ∧
          evalV (Y.map (vertexEmb 1) (aY.act g e)) j ≠ 0) ↔
        (evalV (Y.map (vertexEmb 0) e) j ≠ 0 ∧ evalV (Y.map (vertexEmb 1) e) j ≠ 0) := by
      rw [hv0, hv1]
      have h0 : evalV (aY.act g (Y.map (vertexEmb 0) e)) j ≠ 0 ↔
          evalV (Y.map (vertexEmb 0) e) j ≠ 0 := by
        rw [← norm_ne_zero_iff, hevalV_norm_act, norm_ne_zero_iff]
      have h1 : evalV (aY.act g (Y.map (vertexEmb 1) e)) j ≠ 0 ↔
          evalV (Y.map (vertexEmb 1) e) j ≠ 0 := by
        rw [← norm_ne_zero_iff, hevalV_norm_act, norm_ne_zero_iff]
      exact and_congr h0 h1
    by_cases hcond : evalV (Y.map (vertexEmb 0) e) j ≠ 0 ∧ evalV (Y.map (vertexEmb 1) e) j ≠ 0
    · rw [ite_eq_left (hnz_iff.mpr hcond), ite_eq_left hcond]
      congr 2
      dsimp only [Nval]
      rw [hv0, hv1, hcV_inv j g _ hcond.1, hcV_inv j g _ hcond.2,
        hevalV_act, hevalV_act,
        sector_mul_exp p (zmodDot (α j) g) hcond.1,
        sector_mul_exp p (zmodDot (α j) g) hcond.2,
        smallStep_add_eq_self]
      have hdiff : Ψ.toFun (aY.act g e) 1 - Ψ.toFun (aY.act g e) 0 =
          Ψ.toFun e 1 - Ψ.toFun e 0 := by
        have h1 : Ψ.toFun (aY.act g e) 1 = g + Ψ.toFun e 1 := congrFun (Ψ.equivariant g e) 1
        have h0 : Ψ.toFun (aY.act g e) 0 = g + Ψ.toFun e 0 := congrFun (Ψ.equivariant g e) 0
        rw [h1, h0]
        abel
      rw [hdiff]
    · rw [ite_eq_right (fun hc ↦ hcond (hnz_iff.mp hc)), ite_eq_right hcond]
  let φs : Fin (m + 1) → SCochain Y (ZMod p) 2 :=
    fun j ↦ pullbackSCochain Ψ.toSemiSimplicialMap (barBocksteinTwo p ν (α j))
  let ψs : Fin (m + 1) → SCochain Y (ZMod p) 2 := fun j ↦ φs j - sCobdry (h j)
  have hvan : ∀ (j : Fin (m + 1)) (σ : Y.Simplex 2), σ ∈ U j 2 → ψs j σ = 0 := by
    intro j σ hσ
    set v₀ := Y.map (vertexEmb 0) σ
    set v₁ := Y.map (vertexEmb 1) σ
    set v₂ := Y.map (vertexEmb 2) σ
    set e₀ := Y.face 0 σ
    set e₁ := Y.face 1 σ
    set e₂ := Y.face 2 σ
    have hge0 : ε / 2 ≤ ‖evalV v₀ j‖ := hσ 0
    have hge1 : ε / 2 ≤ ‖evalV v₁ j‖ := hσ 1
    have hge2 : ε / 2 ≤ ‖evalV v₂ j‖ := hσ 2
    have hnz0 : evalV v₀ j ≠ 0 := norm_pos_iff.mp (by linarith)
    have hnz1 : evalV v₁ j ≠ 0 := norm_pos_iff.mp (by linarith)
    have hnz2 : evalV v₂ j ≠ 0 := norm_pos_iff.mp (by linarith)
    have he0_0 : Y.map (vertexEmb 0) e₀ = v₁ := by
      change Y.map (vertexEmb 0) (Y.map (Fin.succAboveOrderEmb 0) σ) = Y.map (vertexEmb 1) σ
      rw [← Y.map_comp]; congr 1
    have he0_1 : Y.map (vertexEmb 1) e₀ = v₂ := by
      change Y.map (vertexEmb 1) (Y.map (Fin.succAboveOrderEmb 0) σ) = Y.map (vertexEmb 2) σ
      rw [← Y.map_comp]; congr 1
    have he1_0 : Y.map (vertexEmb 0) e₁ = v₀ := by
      change Y.map (vertexEmb 0) (Y.map (Fin.succAboveOrderEmb 1) σ) = Y.map (vertexEmb 0) σ
      rw [← Y.map_comp]; congr 1
    have he1_1 : Y.map (vertexEmb 1) e₁ = v₂ := by
      change Y.map (vertexEmb 1) (Y.map (Fin.succAboveOrderEmb 1) σ) = Y.map (vertexEmb 2) σ
      rw [← Y.map_comp]; congr 1
    have he2_0 : Y.map (vertexEmb 0) e₂ = v₀ := by
      change Y.map (vertexEmb 0) (Y.map (Fin.succAboveOrderEmb 2) σ) = Y.map (vertexEmb 0) σ
      rw [← Y.map_comp]; congr 1
    have he2_1 : Y.map (vertexEmb 1) e₂ = v₁ := by
      change Y.map (vertexEmb 1) (Y.map (Fin.succAboveOrderEmb 2) σ) = Y.map (vertexEmb 1) σ
      rw [← Y.map_comp]; congr 1
    have hψ_e0_0 : Ψ.toFun e₀ 0 = Ψ.toFun σ 1 := congrFun (Ψ.map_eq (Fin.succAboveOrderEmb 0) σ) 0
    have hψ_e0_1 : Ψ.toFun e₀ 1 = Ψ.toFun σ 2 := congrFun (Ψ.map_eq (Fin.succAboveOrderEmb 0) σ) 1
    have hψ_e1_0 : Ψ.toFun e₁ 0 = Ψ.toFun σ 0 := congrFun (Ψ.map_eq (Fin.succAboveOrderEmb 1) σ) 0
    have hψ_e1_1 : Ψ.toFun e₁ 1 = Ψ.toFun σ 2 := congrFun (Ψ.map_eq (Fin.succAboveOrderEmb 1) σ) 1
    have hψ_e2_0 : Ψ.toFun e₂ 0 = Ψ.toFun σ 0 := congrFun (Ψ.map_eq (Fin.succAboveOrderEmb 2) σ) 0
    have hψ_e2_1 : Ψ.toFun e₂ 1 = Ψ.toFun σ 1 := congrFun (Ψ.map_eq (Fin.succAboveOrderEmb 2) σ) 1
    have hdvd : ∀ (e : Y.Simplex 1) (a b : Fin 3),
        Y.map (vertexEmb 0) e = Y.map (vertexEmb a) σ →
        Y.map (vertexEmb 1) e = Y.map (vertexEmb b) σ →
        (p : ℤ) ∣ Nval j e := by
      intro e a b ha hb
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      dsimp only [Nval]
      rw [ha, hb]
      have hclose : sector p (evalV (Y.map (vertexEmb b) σ) j) =
            sector p (evalV (Y.map (vertexEmb a) σ) j) ∨
          sector p (evalV (Y.map (vertexEmb b) σ) j) =
            sector p (evalV (Y.map (vertexEmb a) σ) j) + 1 ∨
          sector p (evalV (Y.map (vertexEmb b) σ) j) =
            sector p (evalV (Y.map (vertexEmb a) σ) j) - 1 := by
        obtain ⟨K, _, hss⟩ := smallStep_eq_sub_of_close hp3 hε_pos (hσ a) (hevalV_osc σ b a j)
        have hstep : smallStep (sector p (evalV (Y.map (vertexEmb a) σ) j))
            (sector p (evalV (Y.map (vertexEmb b) σ) j)) ∈ ({-1, 0, 1} : Set ℤ) := by
          unfold smallStep; split_ifs <;> simp
        have hmod : sector p (evalV (Y.map (vertexEmb b) σ) j) -
            sector p (evalV (Y.map (vertexEmb a) σ) j) =
            ((sectorIdx p (evalV (Y.map (vertexEmb b) σ) j) -
              sectorIdx p (evalV (Y.map (vertexEmb a) σ) j) - (p : ℤ) * K : ℤ) : ZMod p) := by
          unfold sector; push_cast; simp
        rw [← hss] at hmod
        rcases hstep with h1 | h0 | hm1
        · rw [h1] at hmod; right; right; linear_combination hmod
        · rw [h0] at hmod; left; linear_combination hmod
        · rw [hm1] at hmod; right; left; linear_combination hmod
      have hψa : Ψ.toFun (Y.map (vertexEmb a) σ) 0 = Ψ.toFun e 0 := by
        rw [← ha]; exact congrFun (Ψ.map_eq (vertexEmb 0) e) 0
      have hψb : Ψ.toFun (Y.map (vertexEmb b) σ) 0 = Ψ.toFun e 1 := by
        rw [← hb]; exact congrFun (Ψ.map_eq (vertexEmb 1) e) 0
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
        smallStep_cast_eq_sub hp3 hclose]
      dsimp only [cV]
      rw [hψa, hψb, zmodDot_sub]
      ring
    have hdvd0 : (p : ℤ) ∣ Nval j e₀ := hdvd e₀ 1 2 he0_0 he0_1
    have hdvd1 : (p : ℤ) ∣ Nval j e₁ := hdvd e₁ 0 2 he1_0 he1_1
    have hdvd2 : (p : ℤ) ∣ Nval j e₂ := hdvd e₂ 0 1 he2_0 he2_1
    have hcoc_step := smallStep_cocycle hp3 hε_pos hge0 hge1
      (hevalV_osc σ 1 0 j) (hevalV_osc σ 2 1 j) (hevalV_osc σ 2 0 j)
    set x01 := zmodDot (α j) (Ψ.toFun σ 1 - Ψ.toFun σ 0)
    set x12 := zmodDot (α j) (Ψ.toFun σ 2 - Ψ.toFun σ 1)
    set x02 := zmodDot (α j) (Ψ.toFun σ 2 - Ψ.toFun σ 0)
    have hx02 : x01 + x12 = x02 := by
      simp only [x01, x12, x02]
      rw [← zmodDot_add]
      congr 1
      abel
    have hcarry := int_mul_zmod_carry x01 x12
    rw [hx02] at hcarry
    have hNsum : Nval j e₀ - Nval j e₁ + Nval j e₂ =
        (p : ℤ) * (((x01.val + x12.val) / p : ℕ) : ℤ) := by
      dsimp only [Nval]
      rw [he0_0, he0_1, he1_0, he1_1, he2_0, he2_1, hψ_e0_0, hψ_e0_1, hψ_e1_0, hψ_e1_1,
        hψ_e2_0, hψ_e2_1]
      linarith
    have hdiv_eq : Nval j e₀ / (p : ℤ) - Nval j e₁ / (p : ℤ) + Nval j e₂ / (p : ℤ) =
        (((x01.val + x12.val) / p : ℕ) : ℤ) := by
      have hpZ : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
      apply mul_left_cancel₀ hpZ
      have hm0 := Int.mul_ediv_cancel' hdvd0
      have hm1 := Int.mul_ediv_cancel' hdvd1
      have hm2 := Int.mul_ediv_cancel' hdvd2
      linarith
    have hscob : sCobdry (h j) σ = h j e₀ - h j e₁ + h j e₂ := by
      rw [sCobdry_one_apply]
    simp only [ψs, Pi.sub_apply, hscob, h, he0_0, he0_1, he1_0, he1_1, he2_0, he2_1,
      ite_eq_left (And.intro hnz1 hnz2), ite_eq_left (And.intro hnz0 hnz2),
      ite_eq_left (And.intro hnz0 hnz1)]
    have hcast := congrArg (Int.cast (R := ZMod p)) hdiv_eq
    simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast] at hcast
    rw [hcast]
    change ((((x01.val + x12.val) / p : ℕ) : ZMod p) -
      (((x01.val + x12.val) / p : ℕ) : ZMod p)) = 0
    exact sub_self _
  have hcup0 : sCupPow 2 ψs = 0 := sCupPow_eq_zero_of_cover 2 U hsub ψs hvan hcov
  obtain ⟨H, hHinv, hHeq⟩ := exists_sCobdry_sCupPow_sub aY 1 m φs ψs
    (fun j ↦ by
      rw [show φs j = pullbackSCochain Ψ.toSemiSimplicialMap (barBocksteinTwo p ν (α j)) from rfl,
        ← pullbackSCochain_sCobdry, sCobdry_barBocksteinTwo]; rfl)
    (fun j ↦ isGInvariant_pullback Ψ (isGInvariant_barBocksteinTwo p ν (α j)))
    (fun j ↦ ⟨h j, hh_inv j, rfl⟩)
  rw [hcup0] at hHeq
  have hcob : pullbackSCochain Ψ.toSemiSimplicialMap
      (sCupPow 2 (fun j ↦ barBocksteinTwo p ν (α j))) = sCobdry H := by
    rw [pullbackSCochain_sCupPow]
    exact sub_eq_zero.mp hHeq.symm
  exact not_coboundary_pullback_sCupPow_odd p hp
    (x0 := constBoundedWord (2 * (m + 1)) r hr)
    (fun c hc ↦ wordSimplicialSet_exact_zero (by omega) hcap c hc)
    (fun q hq c hc ↦ wordSimplicialSet_exact_succ hq hcap c hc)
    (subdivIterChain aX m_sd) Ψ α hα H hHinv hcob

end Papers.arxiv_2509_16802
