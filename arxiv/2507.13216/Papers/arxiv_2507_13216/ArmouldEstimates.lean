module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Fauvet, Frédéric Menous, David
   Sauzin, "Explicit linearization of multi-dimensional germs and vector fields through Ecalle's
   tree expansions", arXiv:2507.13216, https://arxiv.org/abs/2507.13216v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13216.VanishingCuts
public import Papers.arxiv_2507_13216.AnalyticEstimatesAux
import all Papers.arxiv_2507_13216.AdmissibleCuts
import all Papers.arxiv_2507_13216.Defs
import all Papers.arxiv_2507_13216.TreeDefs
import all Papers.arxiv_2507_13216.TreePosets

/-!
# Counting Lemma and Bruno Armould Estimates

This module formalizes §6.1–§6.3 of Fauvet–Menous–Sauzin (`arXiv:2507.13216`): the small-divisor
counting lemma (`lem:counting`) on non-vanishing forests `NV(𝒩)` and the exponential armould
bounds for vector fields (`thm:estimvf`) and diffeomorphisms (`thm:estimq`) under the Bruno
condition.

## Main declarations

- `countingSetDiff`, `countingSetVF`: small-divisor vertex counting sets $W_k(F)$ and
  $\tilde{W}_k(F)$.
- `card_countingSetDiff_mul_le`, `card_countingSetVF_mul_le`, `lem_counting_diff`,
  `lem_counting_vf`: cardinality bounds `#W_k(F) ≤ |‖F‖| / (k + 1)` and
  `#\tilde{W}_k(F) ≤ |‖F‖| / (k + 1)` for `F ∈ NV(𝒩)` (`lem:counting`).
- `thm_estimvf`: Bruno armould estimate `‖\tilde{S}^F(λ)‖ ≤ exp(γ + B_{v.f.}(λ))^{|‖F‖|}` for
  vector fields (`thm:estimvf`).
- `thm_estimq_of_exp`, `thm_estimq`: Bruno armould estimate
  `‖S^F(q)‖ ≤ exp(γ + B(q))^{|‖F‖|}` for diffeomorphisms (`thm:estimq`).

## Source correspondence

Compiled source: `FMS_ArbolinMulti_2025_07_17.tex`.

- §6.1 (`\label{lem:counting}`, `L4322–4494`): `countingSetDiff`, `countingSetVF`,
  `card_countingSetDiff_mul_le`, `card_countingSetVF_mul_le`, `lem_counting_diff`,
  `lem_counting_vf`.
- §6.2 (`\label{thm:estimvf}`, `L4503–4723`): `thm_estimvf`.
- §6.3 (`\label{thm:estimq}`, `L4780–4877`): `thm_estimq_of_exp`, `thm_estimq`.

## Formalization Notes

In the proof of `thm:estimq` (`L4854`, `L4866`), the source text writes `\Omega_{v.f.}(k)` in
place of `\Omega(k)` when defining `L_k` and `L_k` in place of `L_{k+1}` in the display sum.
The theorem statement itself is unaffected and proved directly using `brunoLogSeqDiff lam (k + 1)`.
-/

namespace Papers.arxiv_2507_13216

public section

/-! ### §6.1 Counting sets and unified counting lemma (`lem:counting`) -/

/-- Small-divisor counting set `W_k(F)` for diffeomorphisms (`§6.1`, `lem:counting`). -/
noncomputable def countingSetDiff {ν : ℕ} (lam : Fin ν → ℂ) (F : NForest ν) (k : ℕ) :
    Finset (NForest.Vertex F) := by
  classical
  exact if k = 0 then Finset.univ
    else Finset.univ.filter fun σ ↦
      distInt (cDotZ lam (NForest.subtreeWeight σ)) < omegaDiffViaLam lam k / (k + 2 : ℝ)

theorem countingSetDiff_def {ν : ℕ} (lam : Fin ν → ℂ) (F : NForest ν) (k : ℕ) :
    countingSetDiff lam F k =
      if k = 0 then Finset.univ
      else @Finset.filter (NForest.Vertex F)
        (fun σ ↦
          distInt (cDotZ lam (NForest.subtreeWeight σ)) < omegaDiffViaLam lam k / (k + 2 : ℝ))
        (Classical.decPred _) Finset.univ := by
  rfl

@[simp]
theorem countingSetDiff_zero {ν : ℕ} (lam : Fin ν → ℂ) (F : NForest ν) :
    countingSetDiff lam F 0 = Finset.univ := by
  classical
  simp [countingSetDiff]

theorem mem_countingSetDiff_iff_of_ne_zero {ν : ℕ} {lam : Fin ν → ℂ} {F : NForest ν}
    {k : ℕ} (hk : k ≠ 0) {σ : NForest.Vertex F} :
    σ ∈ countingSetDiff lam F k ↔
      distInt (cDotZ lam (NForest.subtreeWeight σ)) < omegaDiffViaLam lam k / (k + 2 : ℝ) := by
  classical
  simp [countingSetDiff, hk]

/-- Small-divisor counting set `\tilde{W}_k(F)` for vector fields (`§6.1`, `lem:counting`). -/
noncomputable def countingSetVF {ν : ℕ} (lam : Fin ν → ℂ) (F : NForest ν) (k : ℕ) :
    Finset (NForest.Vertex F) := by
  classical
  exact if k = 0 then Finset.univ
    else Finset.univ.filter fun σ ↦
      ‖cDotZ lam (NForest.subtreeWeight σ)‖ < omegaVF lam k / (k + 2 : ℝ)

theorem countingSetVF_def {ν : ℕ} (lam : Fin ν → ℂ) (F : NForest ν) (k : ℕ) :
    countingSetVF lam F k =
      if k = 0 then Finset.univ
      else @Finset.filter (NForest.Vertex F)
        (fun σ ↦ ‖cDotZ lam (NForest.subtreeWeight σ)‖ < omegaVF lam k / (k + 2 : ℝ))
        (Classical.decPred _) Finset.univ := by
  rfl

@[simp]
theorem countingSetVF_zero {ν : ℕ} (lam : Fin ν → ℂ) (F : NForest ν) :
    countingSetVF lam F 0 = Finset.univ := by
  classical
  simp [countingSetVF]

theorem mem_countingSetVF_iff_of_ne_zero {ν : ℕ} {lam : Fin ν → ℂ} {F : NForest ν}
    {k : ℕ} (hk : k ≠ 0) {σ : NForest.Vertex F} :
    σ ∈ countingSetVF lam F k ↔
      ‖cDotZ lam (NForest.subtreeWeight σ)‖ < omegaVF lam k / (k + 2 : ℝ) := by
  classical
  simp [countingSetVF, hk]

private lemma option_get_congr'' {α : Type*} {o₁ o₂ : Option α} (h : o₁ = o₂)
    (h₁ : o₁.isSome) (h₂ : o₂.isSome) : o₁.get h₁ = o₂.get h₂ := by
  subst h; rfl

private lemma cDotZ_add {ν : ℕ} (lam : Fin ν → ℂ) (u v : Fin ν → ℤ) :
    cDotZ lam (u + v) = cDotZ lam u + cDotZ lam v := by
  simp only [cDotZ_def, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]

private lemma cDotZ_sub {ν : ℕ} (lam : Fin ν → ℂ) (u v : Fin ν → ℤ) :
    cDotZ lam (u - v) = cDotZ lam u - cDotZ lam v := by
  simp only [cDotZ_def, Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]

private lemma cDotZ_sum {ν : ℕ} {ι : Type*} (lam : Fin ν → ℂ) (s : Finset ι)
    (f : ι → Fin ν → ℤ) :
    cDotZ lam (∑ i ∈ s, f i) = ∑ i ∈ s, cDotZ lam (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [cDotZ_def]
  | insert a t hat ih => rw [Finset.sum_insert hat, cDotZ_add, ih, Finset.sum_insert hat]

private lemma seminorm_sub_sum_le {ι : Type*} {φ : ℂ → ℝ}
    (hneg : ∀ z, φ (-z) = φ z) (hadd : ∀ z w, φ (z + w) ≤ φ z + φ w)
    (z : ℂ) (s : Finset ι) (g : ι → ℂ) :
    φ (z - ∑ i ∈ s, g i) ≤ φ z + ∑ i ∈ s, φ (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    have hEq : z - (g a + ∑ i ∈ t, g i) = (z - ∑ i ∈ t, g i) + (-g a) := by ring
    rw [hEq]
    linarith [hadd (z - ∑ i ∈ t, g i) (-g a), hneg (g a)]

private lemma distInt_neg (z : ℂ) : distInt (-z) = distInt z := by
  rw [distInt_def, distInt_def]
  refine le_antisymm ?_ ?_
  · refine (Metric.le_infDist (Set.range_nonempty (Int.cast : ℤ → ℂ))).mpr ?_
    rintro _ ⟨m, rfl⟩
    have hle := Metric.infDist_le_dist_of_mem (x := -z)
      (Set.mem_range_self (f := Int.cast) (-m))
    have hdist : dist (-z) ((-m : ℤ) : ℂ) = dist z (m : ℂ) := by
      rw [dist_eq_norm, dist_eq_norm, Int.cast_neg]
      have : -z - -(m : ℂ) = -(z - (m : ℂ)) := by ring
      rw [this, norm_neg]
    rwa [hdist] at hle
  · refine (Metric.le_infDist (Set.range_nonempty (Int.cast : ℤ → ℂ))).mpr ?_
    rintro _ ⟨m, rfl⟩
    have hle := Metric.infDist_le_dist_of_mem (x := z)
      (Set.mem_range_self (f := Int.cast) (-m))
    have hdist : dist z ((-m : ℤ) : ℂ) = dist (-z) (m : ℂ) := by
      rw [dist_eq_norm, dist_eq_norm, Int.cast_neg]
      have : z - -(m : ℂ) = -(-z - (m : ℂ)) := by ring
      rw [this, norm_neg]
    rwa [hdist] at hle

private lemma distInt_add_le (z w : ℂ) : distInt (z + w) ≤ distInt z + distInt w := by
  rw [distInt_eq_norm_sub_round z, distInt_eq_norm_sub_round w, distInt_def]
  have hle := Metric.infDist_le_dist_of_mem (x := z + w)
    (Set.mem_range_self (f := Int.cast) (round z.re + round w.re))
  have heq : z + w - ((round z.re + round w.re : ℤ) : ℂ) =
      (z - (round z.re : ℂ)) + (w - (round w.re : ℂ)) := by push_cast; ring
  rw [dist_eq_norm, heq] at hle
  exact hle.trans (norm_add_le _ _)

private noncomputable def genCountingSet {ν : ℕ} (lam : Fin ν → ℂ) (φ : ℂ → ℝ) (Om : ℕ → ℝ)
    (F : NForest ν) (k : ℕ) : Finset (NForest.Vertex F) := by
  classical
  exact if k = 0 then Finset.univ
    else Finset.univ.filter fun σ ↦ φ (cDotZ lam (NForest.subtreeWeight σ)) < Om k / (k + 2 : ℝ)

private lemma mem_genCountingSet_iff_of_ne_zero {ν : ℕ} {lam : Fin ν → ℂ} {φ : ℂ → ℝ}
    {Om : ℕ → ℝ} {F : NForest ν} {k : ℕ} (hk : k ≠ 0) {σ : NForest.Vertex F} :
    σ ∈ genCountingSet lam φ Om F k ↔
      φ (cDotZ lam (NForest.subtreeWeight σ)) < Om k / (k + 2 : ℝ) := by
  classical
  simp [genCountingSet, hk]

private lemma absWeight_prod_finset {ν : ℕ} {ι : Type*} (s : Finset ι) (f : ι → NForest ν) :
    (∏ i ∈ s, f i).absWeight = ∑ i ∈ s, (f i).absWeight := by
  classical
  induction s using Finset.induction with
  | empty => simp [NForest.absWeight_one]
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat, NForest.absWeight_mul, ih]

private lemma absWeight_eq_sum_sortedTrees {ν : ℕ} (F : NForest ν) :
    F.absWeight =
      ∑ i : Fin F.sortedTrees.length, (NForest.singleton (F.sortedTrees[i])).absWeight := by
  conv_lhs => rw [← NForest.prod_singleton_sortedTrees F]
  exact absWeight_prod_finset Finset.univ _

private noncomputable def treeToSingletonVertex {ν : ℕ} (T : NTree ν) :
    NTree.Vertex T ≃ NForest.Vertex (NForest.singleton T) where
  toFun v := ⟨0 :: v.path, by rw [NForest.subtreeAt?_singleton_zero]; exact v.valid⟩
  invFun σ :=
    ⟨σ.path.tail, by
      have hne := NForest.vertex_path_ne_nil σ
      cases hp : σ.path with
      | nil => exact absurd hp hne
      | cons k q =>
        have hv := σ.valid
        rw [hp, NForest.valid_cons_iff] at hv
        have hk0 : k = 0 := by have := hv.1; simp at this; omega
        subst hk0
        have hv' := σ.valid
        rw [hp, NForest.subtreeAt?_singleton_zero] at hv'
        simpa using hv'⟩
  left_inv v := by apply NTree.Vertex.ext; rfl
  right_inv σ := by
    apply NForest.Vertex.ext
    have hne := NForest.vertex_path_ne_nil σ
    cases hp : σ.path with
    | nil => exact absurd hp hne
    | cons k q =>
      have hv := σ.valid
      rw [hp, NForest.valid_cons_iff] at hv
      have hk0 : k = 0 := by have := hv.1; simp at this; omega
      simp [hp, hk0]

private lemma subtreeWeight_treeToSingletonVertex {ν : ℕ} (T : NTree ν) (v : NTree.Vertex T) :
    NForest.subtreeWeight (treeToSingletonVertex T v) = NTree.subtreeWeight v := by
  simp only [NForest.subtreeWeight_def, NTree.subtreeWeight_def, NForest.vertexSubtree_def,
    NTree.vertexSubtree_def, treeToSingletonVertex, Equiv.coe_fn_mk]
  congr 1
  exact option_get_congr'' (NForest.subtreeAt?_singleton_zero T v.path) _ _

private noncomputable def forestToComponentsVertexEquiv {ν : ℕ} (F : NForest ν) :
    NForest.Vertex F ≃
      (i : Fin F.sortedTrees.length) × NForest.Vertex (NForest.singleton (F.sortedTrees[i])) :=
  (NForest.vertexEquiv F).trans
    (Equiv.sigmaCongrRight fun i ↦ treeToSingletonVertex (F.sortedTrees[i]))

private lemma subtreeWeight_forestToComponentsVertexEquiv_symm {ν : ℕ} (F : NForest ν)
    (i : Fin F.sortedTrees.length) (σ : NForest.Vertex (NForest.singleton (F.sortedTrees[i]))) :
    NForest.subtreeWeight ((forestToComponentsVertexEquiv F).symm ⟨i, σ⟩) =
      NForest.subtreeWeight σ := by
  simp only [forestToComponentsVertexEquiv, Equiv.symm_trans_apply, Equiv.sigmaCongrRight_symm,
    Equiv.sigmaCongrRight_apply, NForest.subtreeWeight_def,
    NForest.vertexSubtree_vertexEquiv_symm]
  have h := subtreeWeight_treeToSingletonVertex (F.sortedTrees[i])
    ((treeToSingletonVertex (F.sortedTrees[i])).symm σ)
  simp only [Equiv.apply_symm_apply] at h
  exact h.symm

private lemma attach_vertex_path_eq_zero_cons {ν : ℕ} {T : NTree ν}
    (σ : NForest.Vertex (NForest.singleton T)) :
    σ.path = 0 :: σ.path.tail := by
  have hne := NForest.vertex_path_ne_nil σ
  cases hp : σ.path with
  | nil => exact absurd hp hne
  | cons k q =>
    have hv := σ.valid
    rw [hp, NForest.valid_cons_iff] at hv
    have hk0 : k = 0 := by have := hv.1; simp at this; omega
    simp [hk0]

private noncomputable def attachVertexEquiv {ν : ℕ} (n : NIndex ν) (G : NForest ν) :
    NForest.Vertex (NForest.singleton (NTree.attach n G)) ≃ Unit ⊕ NForest.Vertex G where
  toFun σ :=
    if h : σ.path.tail = [] then Sum.inl ()
    else Sum.inr ⟨σ.path.tail, by
      have h0 := attach_vertex_path_eq_zero_cons σ
      have hv := σ.valid
      cases ht : σ.path.tail with
      | nil => exact absurd ht h
      | cons j q =>
        rw [h0, ht, NForest.subtreeAt?_singleton_zero, NForest.subtreeAt?_attach_cons] at hv
        exact hv⟩
  invFun
    | Sum.inl () => NForest.singletonRoot (NTree.attach n G)
    | Sum.inr μ =>
      ⟨0 :: μ.path, by
        cases hμ : μ.path with
        | nil => exact absurd hμ (NForest.vertex_path_ne_nil μ)
        | cons j q =>
          rw [NForest.subtreeAt?_singleton_zero, NForest.subtreeAt?_attach_cons, ← hμ]
          exact μ.valid⟩
  left_inv σ := by
    apply NForest.Vertex.ext
    have h0 := attach_vertex_path_eq_zero_cons σ
    by_cases h : σ.path.tail = []
    · simp only [h, ↓reduceDIte, NForest.path_singletonRoot]
      rw [h0, h]
    · simp only [h, ↓reduceDIte]
      exact h0.symm
  right_inv x := by
    cases x with
    | inl u =>
      cases u
      simp [NForest.path_singletonRoot]
    | inr μ =>
      have hne : μ.path ≠ [] := NForest.vertex_path_ne_nil μ
      simp [hne]

private lemma attachVertexEquiv_symm_inl {ν : ℕ} (n : NIndex ν) (G : NForest ν) :
    (attachVertexEquiv n G).symm (Sum.inl ()) = NForest.singletonRoot (NTree.attach n G) := rfl

private lemma path_attachVertexEquiv_symm_inr {ν : ℕ} (n : NIndex ν) (G : NForest ν)
    (μ : NForest.Vertex G) :
    ((attachVertexEquiv n G).symm (Sum.inr μ)).path = 0 :: μ.path := rfl

private lemma vertexSubtree_attachVertexEquiv_symm_inr {ν : ℕ} (n : NIndex ν) (G : NForest ν)
    (μ : NForest.Vertex G) :
    NForest.vertexSubtree ((attachVertexEquiv n G).symm (Sum.inr μ)) = NForest.vertexSubtree μ := by
  have hEq : (NForest.singleton (NTree.attach n G)).subtreeAt? (0 :: μ.path) =
      G.subtreeAt? μ.path := by
    cases hμ : μ.path with
    | nil => exact absurd hμ (NForest.vertex_path_ne_nil μ)
    | cons j q => rw [NForest.subtreeAt?_singleton_zero, NForest.subtreeAt?_attach_cons]
  simp only [NForest.vertexSubtree_def, path_attachVertexEquiv_symm_inr]
  exact option_get_congr'' hEq _ _

private lemma subtreeWeight_attachVertexEquiv_symm_inr {ν : ℕ} (n : NIndex ν) (G : NForest ν)
    (μ : NForest.Vertex G) :
    NForest.subtreeWeight ((attachVertexEquiv n G).symm (Sum.inr μ)) = NForest.subtreeWeight μ := by
  rw [NForest.subtreeWeight_def, NForest.subtreeWeight_def,
    vertexSubtree_attachVertexEquiv_symm_inr]

private lemma attachVertexEquiv_symm_inr_le_iff {ν : ℕ} (n : NIndex ν) (G : NForest ν)
    (μ₁ μ₂ : NForest.Vertex G) :
    (attachVertexEquiv n G).symm (Sum.inr μ₁) ≤ (attachVertexEquiv n G).symm (Sum.inr μ₂) ↔
      μ₁ ≤ μ₂ := by
  simp [NForest.vertex_le_iff, path_attachVertexEquiv_symm_inr]

private lemma attachVertexEquiv_symm_inr_ne_root {ν : ℕ} (n : NIndex ν) (G : NForest ν)
    (μ : NForest.Vertex G) :
    (attachVertexEquiv n G).symm (Sum.inr μ) ≠ NForest.singletonRoot (NTree.attach n G) := by
  intro h
  have hpath := congrArg NForest.Vertex.path h
  rw [path_attachVertexEquiv_symm_inr, NForest.path_singletonRoot] at hpath
  exact NForest.vertex_path_ne_nil μ (List.cons.inj hpath).2

private def finConsEquiv {m n : ℕ} (e : Fin m ≃ Fin n) : Fin (m + 1) ≃ Fin (n + 1) where
  toFun := Fin.cases 0 fun j ↦ (e j).succ
  invFun := Fin.cases 0 fun j ↦ (e.symm j).succ
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv i := by cases i using Fin.cases <;> simp

private lemma exists_equiv_of_perm {α : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∃ e : Fin l₁.length ≃ Fin l₂.length, ∀ i, l₂[e i] = l₁[i] := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | @cons x l₁ l₂ _ ih =>
    rcases ih with ⟨e, he⟩
    refine ⟨finConsEquiv e, fun i ↦ ?_⟩
    cases i using Fin.cases with
    | zero => rfl
    | succ j => simpa [finConsEquiv] using he j
  | swap x y l =>
    refine ⟨Equiv.swap (0 : Fin (y :: x :: l).length) 1, fun i ↦ ?_⟩
    rcases i with ⟨k, hk⟩
    match k with
    | 0 => simp [Equiv.swap_apply_left]
    | 1 => simp [Equiv.swap_apply_right]
    | k + 2 =>
      have h0 : (⟨k + 2, hk⟩ : Fin (y :: x :: l).length) ≠ 0 := by simp [Fin.ext_iff]
      have h1 : (⟨k + 2, hk⟩ : Fin (y :: x :: l).length) ≠ 1 := by simp [Fin.ext_iff]
      have hval : ((Equiv.swap (0 : Fin (y :: x :: l).length) 1) ⟨k + 2, hk⟩).1 = k + 2 :=
        congrArg Fin.val (Equiv.swap_apply_of_ne_of_ne h0 h1)
      simp [hval]
  | trans _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨e₁, he₁⟩
    rcases ih₂ with ⟨e₂, he₂⟩
    exact ⟨e₁.trans e₂, fun i ↦ by simp [he₂, he₁]⟩

private lemma exists_equiv_fin_of_multiset_eq {α β : Type*}
    (s : Finset α) (f : α → β) (l : List β) (h : Multiset.ofList l = s.val.map f) :
    ∃ e : s ≃ Fin l.length, ∀ x : s, l[e x] = f x.1 := by
  have hperm : (s.toList.map f).Perm l := by
    rw [← Multiset.coe_eq_coe, ← Multiset.map_coe, Finset.coe_toList, h]
  rcases exists_equiv_of_perm hperm with ⟨e₁, he₁⟩
  let g : Fin s.toList.length → s :=
    fun i ↦ ⟨s.toList[i], Finset.mem_toList.mp (List.getElem_mem i.2)⟩
  have hg_bij : Function.Bijective g := by
    constructor
    · intro i j hij
      have hval : s.toList[i] = s.toList[j] := congrArg Subtype.val hij
      exact Fin.ext ((s.nodup_toList.getElem_inj_iff).mp hval)
    · rintro ⟨x, hx⟩
      rcases List.mem_iff_getElem.mp (Finset.mem_toList.mpr hx) with ⟨k, hk, rfl⟩
      exact ⟨⟨k, hk⟩, rfl⟩
  let e₀ : s ≃ Fin s.toList.length := (Equiv.ofBijective g hg_bij).symm
  let e : s ≃ Fin l.length := e₀.trans ((finCongr (List.length_map f).symm).trans e₁)
  refine ⟨e, fun x ↦ ?_⟩
  have hgx : g (e₀ x) = x := (Equiv.ofBijective g hg_bij).apply_symm_apply x
  have hval : s.toList[e₀ x] = x.1 := congrArg Subtype.val hgx
  have hstep := he₁ (finCongr (List.length_map f).symm (e₀ x))
  simp only [e, Equiv.trans_apply, finCongr_apply] at hstep ⊢
  rw [hstep]
  simpa [List.getElem_map] using congrArg f hval

private lemma vertexSubtree_upperEquiv {ν : ℕ} {F : NForest ν} (σ : NForest.Vertex F)
    (v : NTree.Vertex (NForest.vertexSubtree σ)) :
    NForest.vertexSubtree ((NForest.upperEquiv σ v).1) = NTree.vertexSubtree v := by
  have hpath : ((NForest.upperEquiv σ v).1).path = σ.path ++ v.path := rfl
  have hEq : F.subtreeAt? ((NForest.upperEquiv σ v).1).path =
      (NForest.vertexSubtree σ).subtreeAt? v.path := by
    rw [hpath, NForest.subtreeAt?_append F (NForest.vertex_path_ne_nil σ) v.path,
      ← Option.some_get σ.valid, Option.bind_some]
    rfl
  rw [NForest.vertexSubtree_def, NTree.vertexSubtree_def]
  exact option_get_congr'' hEq _ _

private lemma vertexSubtree_cast {ν : ℕ} {T₁ T₂ : NTree ν} (h : T₁ = T₂)
    (v : NTree.Vertex T₁) : NTree.vertexSubtree (h ▸ v) = NTree.vertexSubtree v := by
  subst h; rfl

private lemma cast_vertex_injective {ν : ℕ} {T₁ T₂ : NTree ν} (h : T₁ = T₂)
    {v₁ v₂ : NTree.Vertex T₁}
    (hv : (h ▸ v₁ : NTree.Vertex T₂) = (h ▸ v₂ : NTree.Vertex T₂)) : v₁ = v₂ := by
  subst h; exact hv

private lemma sigma_snd_eq_of_eq {α : Type*} {P : α → Type*} {a : α} {x y : P a}
    (h : (⟨a, x⟩ : (i : α) × P i) = ⟨a, y⟩) : x = y :=
  eq_of_heq (Sigma.mk.inj_iff.mp h).2

private lemma upperEquiv_sigma_inj {ν : ℕ} {G P : NForest ν} {ι : Type*}
    (e : ι → Fin P.sortedTrees.length) (he : Function.Injective e)
    (vert : ι → NForest.Vertex G)
    (hT : ∀ s, P.sortedTrees[e s] = NForest.vertexSubtree (vert s))
    {s₁ s₂ : ι} {μ₁ μ₂ : NForest.Vertex G} (h₁ : vert s₁ ≤ μ₁) (h₂ : vert s₂ ≤ μ₂)
    (h : (⟨e s₁, (hT s₁).symm ▸ (NForest.upperEquiv (vert s₁)).symm ⟨μ₁, h₁⟩⟩ :
        (i : Fin P.sortedTrees.length) × NTree.Vertex (P.sortedTrees[i])) =
      ⟨e s₂, (hT s₂).symm ▸ (NForest.upperEquiv (vert s₂)).symm ⟨μ₂, h₂⟩⟩) :
    μ₁ = μ₂ := by
  have hs : s₁ = s₂ := he (congrArg Sigma.fst h)
  subst hs
  have hv := cast_vertex_injective (hT s₁).symm
    (sigma_snd_eq_of_eq (P := fun i : Fin P.sortedTrees.length ↦ NTree.Vertex (P.sortedTrees[i])) h)
  exact congrArg Subtype.val ((NForest.upperEquiv (vert s₁)).symm.injective hv)

private lemma card_countingSet_le_pruned_minimalCut {ν : ℕ} (lam : Fin ν → ℂ)
    (φ : ℂ → ℝ) (Om : ℕ → ℝ) (G : NForest ν) {k : ℕ} (hk : k ≠ 0) :
    let WG := genCountingSet lam φ Om G k
    let cG := NForest.minimalCut G WG
    WG.card ≤ (genCountingSet lam φ Om (NForest.prunedForest G cG) k).card := by
  classical
  intro WG cG
  set P := NForest.prunedForest G cG
  have hmult : Multiset.ofList P.sortedTrees = cG.support.val.map NForest.vertexSubtree := by
    rw [P.multiset_sortedTrees]
    change (NForest.prunedForest G cG).trees = _
    rw [NForest.prunedForest_def]
  obtain ⟨e, he⟩ :=
    exists_equiv_fin_of_multiset_eq cG.support NForest.vertexSubtree P.sortedTrees hmult
  have hmin : ∀ μ : WG, ∃ σ : cG.support, σ.1 ≤ μ.1 := fun μ ↦ by
    obtain ⟨σ, hσ, hle⟩ := NForest.exists_le_mem_minimalCut μ.2
    exact ⟨⟨σ, hσ⟩, hle⟩
  choose σOf hσOf using hmin
  let mapVert : WG → NForest.Vertex P := fun μ ↦
    let σ := σOf μ
    let v : NTree.Vertex (NForest.vertexSubtree σ.1) :=
      (NForest.upperEquiv σ.1).symm ⟨μ.1, hσOf μ⟩
    (NForest.vertexEquiv P).symm ⟨e σ, (he σ).symm ▸ v⟩
  have hsub : ∀ μ : WG, NForest.subtreeWeight (mapVert μ) = NForest.subtreeWeight μ.1 := by
    intro μ
    dsimp only [mapVert]
    rw [NForest.subtreeWeight_def, NForest.subtreeWeight_def,
      NForest.vertexSubtree_vertexEquiv_symm, vertexSubtree_cast]
    have hup := vertexSubtree_upperEquiv (σOf μ).1
      ((NForest.upperEquiv (σOf μ).1).symm ⟨μ.1, hσOf μ⟩)
    rw [OrderIso.apply_symm_apply] at hup
    rw [← hup]
  have hmem : ∀ μ : WG, mapVert μ ∈ genCountingSet lam φ Om P k := fun μ ↦ by
    rw [mem_genCountingSet_iff_of_ne_zero hk, hsub μ]
    exact (mem_genCountingSet_iff_of_ne_zero hk).mp μ.2
  have hinj : Function.Injective mapVert := fun μ₁ μ₂ hEq ↦
    Subtype.ext (upperEquiv_sigma_inj e e.injective Subtype.val he (hσOf μ₁) (hσOf μ₂)
      ((NForest.vertexEquiv P).symm.injective hEq))
  have hcard := Fintype.card_le_of_injective
    (fun μ : WG ↦ (⟨mapVert μ, hmem μ⟩ : genCountingSet lam φ Om P k))
    (fun _ _ h ↦ hinj (congrArg Subtype.val h))
  simpa using hcard

private lemma card_countingSet_le {ν : ℕ} (lam : Fin ν → ℂ) (φ : ℂ → ℝ) (Om : ℕ → ℝ)
    (hφ_neg : ∀ z, φ (-z) = φ z)
    (hφ_add : ∀ z w, φ (z + w) ≤ φ z + φ w)
    (hOm_pos : ∀ k, 0 < Om k)
    (hOm_le : ∀ (n : NIndex ν) (k : ℕ), n.absWeight ≤ k → Om k ≤ φ (cDotZ lam n))
    (F : NForest ν) (hF : NForest.NonVanishingForest F) (k : ℕ) :
    (genCountingSet lam φ Om F k).card * (k + 1) ≤ F.absWeight := by
  classical
  by_cases hk0 : k = 0
  · subst hk0
    simp only [genCountingSet, ↓reduceIte, Finset.card_univ, NForest.card_vertex, zero_add,
      mul_one]
    exact NForest.size_le_absWeight F
  · suffices hmain : ∀ s : ℕ, ∀ F : NForest ν, F.size = s → NForest.NonVanishingForest F →
        (genCountingSet lam φ Om F k).card * (k + 1) ≤ F.absWeight from hmain F.size F rfl hF
    intro s
    induction s using Nat.strongRecOn with
    | ind s ih =>
      intro F hFs hFnv
      by_cases hdeg0 : F.deg = 0
      · have hlen0 : F.sortedTrees.length = 0 := by rw [NForest.sortedTrees_length, hdeg0]
        have hsz0 : F.size = 0 := by
          rw [NForest.size_eq_sum_sortedTrees]
          exact Finset.sum_eq_zero fun i _ ↦ (by have := i.2; omega)
        have hcard0 : (genCountingSet lam φ Om F k).card = 0 := by
          have : (genCountingSet lam φ Om F k).card ≤ Fintype.card (NForest.Vertex F) :=
            Finset.card_le_univ _
          rw [NForest.card_vertex, hsz0] at this; omega
        simp [hcard0]
      · by_cases hdeg2 : 2 ≤ F.deg
        · let e := forestToComponentsVertexEquiv F
          have hcard : (genCountingSet lam φ Om F k).card =
              ∑ i : Fin F.sortedTrees.length,
                (genCountingSet lam φ Om (NForest.singleton (F.sortedTrees[i])) k).card := by
            let S := (Finset.univ : Finset (Fin F.sortedTrees.length)).sigma
              fun i ↦ genCountingSet lam φ Om (NForest.singleton (F.sortedTrees[i])) k
            have hS : S.card = ∑ i : Fin F.sortedTrees.length,
                (genCountingSet lam φ Om (NForest.singleton (F.sortedTrees[i])) k).card := by
              simp [S]
            rw [← hS]
            refine Finset.card_bij (fun σ _ ↦ e σ) ?_ ?_ ?_
            · intro σ hσ
              rw [Finset.mem_sigma]
              refine ⟨Finset.mem_univ _, ?_⟩
              rw [mem_genCountingSet_iff_of_ne_zero hk0] at hσ ⊢
              have hsub := subtreeWeight_forestToComponentsVertexEquiv_symm F (e σ).1 (e σ).2
              rw [Sigma.eta, Equiv.symm_apply_apply] at hsub
              rwa [← hsub]
            · intro _ _ _ _ h; exact e.injective h
            · intro x hx
              refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
              rw [Finset.mem_sigma] at hx
              rw [mem_genCountingSet_iff_of_ne_zero hk0] at hx ⊢
              rw [subtreeWeight_forestToComponentsVertexEquiv_symm]
              exact hx.2
          rw [hcard, Finset.sum_mul, absWeight_eq_sum_sortedTrees]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hlt : (NForest.singleton (F.sortedTrees[i])).size < s := by
            rw [← hFs, NForest.size_singleton, NForest.size_eq_sum_sortedTrees]
            have hlen : 2 ≤ F.sortedTrees.length := by rw [NForest.sortedTrees_length]; exact hdeg2
            let j : Fin F.sortedTrees.length :=
              if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
            have hij : j ≠ i := by
              intro h; dsimp only [j] at h
              split_ifs at h with hi0
              · have hval := congrArg Fin.val h; dsimp at hval; omega
              · have hval := congrArg Fin.val h; dsimp at hval; omega
            have hpos : 1 ≤ (F.sortedTrees[j]).size := (F.sortedTrees[j]).size_pos
            have hpair : (F.sortedTrees[i]).size + (F.sortedTrees[j]).size ≤
                ∑ r : Fin F.sortedTrees.length, (F.sortedTrees[r]).size := by
              have hsub : ({i, j} : Finset (Fin F.sortedTrees.length)) ⊆ Finset.univ :=
                Finset.subset_univ _
              have := Finset.sum_le_sum_of_subset (f := fun r : Fin F.sortedTrees.length ↦
                (F.sortedTrees[r]).size) hsub
              rwa [Finset.sum_pair hij.symm] at this
            omega
          have hTnv : NForest.NonVanishingForest (NForest.singleton (F.sortedTrees[i])) :=
            prop_annul1_i hFnv (F.sortedTrees[i]) (F.mem_sortedTrees_iff.mp (List.getElem_mem i.2))
          exact ih _ hlt _ rfl hTnv
        · have hdeg1 : F.deg = 1 := by omega
          have hlen1 : F.sortedTrees.length = 1 := by rw [NForest.sortedTrees_length, hdeg1]
          have hFT_ex : ∃ T : NTree ν, F = NForest.singleton T := by
            refine ⟨F.sortedTrees[0]'(by omega), ?_⟩
            conv_lhs => rw [← NForest.prod_singleton_sortedTrees F]
            rw [Fintype.prod_equiv (finCongr hlen1)
              (fun i ↦ NForest.singleton (F.sortedTrees[i]))
              (fun j ↦ NForest.singleton (F.sortedTrees[(finCongr hlen1).symm j]))
              (fun i ↦ by simp), Fin.prod_univ_one]
            rfl
          rcases hFT_ex with ⟨T, rfl⟩
          set n := T.rootLabel
          set G := T.children
          have hT_eq : T = NTree.attach n G := (NTree.attach_rootLabel_children T).symm
          rw [hT_eq] at hFs hFnv ⊢
          set T' := NTree.attach n G
          let eA := attachVertexEquiv n G
          set WT := genCountingSet lam φ Om (NForest.singleton T') k
          set WG := genCountingSet lam φ Om G k
          have hsub_G : ∀ μ : NForest.Vertex G,
              eA.symm (Sum.inr μ) ∈ WT ↔ μ ∈ WG := fun μ ↦ by
            simp only [WT, WG, mem_genCountingSet_iff_of_ne_zero hk0, eA,
              subtreeWeight_attachVertexEquiv_symm_inr]
          have hWT_erase : (WT.erase (NForest.singletonRoot T')).card = WG.card := by
            symm
            refine Finset.card_bij (fun μ _ ↦ eA.symm (Sum.inr μ)) ?_ ?_ ?_
            · intro μ hμ
              exact Finset.mem_erase.mpr
                ⟨attachVertexEquiv_symm_inr_ne_root n G μ, (hsub_G μ).mpr hμ⟩
            · intro _ _ _ _ h
              exact Sum.inr.inj (eA.symm.injective h)
            · intro σ hσ
              rcases hmem : eA σ with ⟨⟩ | μ
              · exfalso
                exact (Finset.mem_erase.mp hσ).1
                  (by rw [← attachVertexEquiv_symm_inl n G, ← hmem, Equiv.symm_apply_apply])
              · have hσ_eq : σ = eA.symm (Sum.inr μ) := by rw [← hmem, Equiv.symm_apply_apply]
                exact ⟨μ, (hsub_G μ).mp (hσ_eq ▸ (Finset.mem_erase.mp hσ).2), hσ_eq.symm⟩
          by_cases hroot : NForest.singletonRoot T' ∈ WT
          · let cG := NForest.minimalCut G WG
            let c : NForest.AdmCut (NForest.singleton T') :=
              { support := cG.support.image (fun μ ↦ eA.symm (Sum.inr μ))
                antichain := fun u hu v hv huv ↦ by
                  rcases Finset.mem_image.mp hu with ⟨μ₁, hμ₁, rfl⟩
                  rcases Finset.mem_image.mp hv with ⟨μ₂, hμ₂, rfl⟩
                  rw [attachVertexEquiv_symm_inr_le_iff] at huv
                  rw [cG.antichain μ₁ hμ₁ μ₂ hμ₂ huv] }
            have hroot_not_c : NForest.singletonRoot T' ∉ c.support := by
              intro hc
              rcases Finset.mem_image.mp hc with ⟨μ, _, hμ⟩
              exact attachVertexEquiv_symm_inr_ne_root n G μ hμ
            have hc_ne_roots : c ≠ NForest.rootsCut (NForest.singleton T') := by
              intro hEq
              apply hroot_not_c
              rw [hEq]
              change NForest.singletonRoot T' ∈ (NForest.singleton T').roots
              rw [NForest.roots_singleton]
              exact Finset.mem_singleton_self _
            have hpruned_eq : NForest.prunedForest (NForest.singleton T') c =
                NForest.prunedForest G cG := by
              ext1
              rw [NForest.prunedForest_def, NForest.prunedForest_def]
              dsimp only [c]
              rw [Finset.image_val, Multiset.dedup_eq_self.mpr
                (cG.support.nodup.map (fun _ _ h ↦ Sum.inr.inj (eA.symm.injective h))),
                Multiset.map_map]
              refine Multiset.map_congr rfl fun μ _ ↦ ?_
              exact vertexSubtree_attachVertexEquiv_symm_inr n G μ
            have hP_nv : NForest.NonVanishingForest (NForest.prunedForest G cG) := by
              rw [← hpruned_eq]
              exact (th_cutvanish hFnv c).1
            have hR_size_pos : 1 ≤ (NForest.remainderForest (NForest.singleton T') c).size := by
              rw [NForest.remainderForest_singleton_attach c hroot_not_c, NForest.size_singleton,
                NForest.size_attach]
              omega
            have hP_lt : (NForest.prunedForest G cG).size < s := by
              have hadd := NForest.size_add_remainderForest (NForest.singleton T') c
              rw [hpruned_eq, hFs] at hadd
              omega
            have hWG_le_P : WG.card ≤
                (genCountingSet lam φ Om (NForest.prunedForest G cG) k).card :=
              card_countingSet_le_pruned_minimalCut lam φ Om G hk0
            have hIH_P :
                (genCountingSet lam φ Om (NForest.prunedForest G cG) k).card * (k + 1) ≤
                  (NForest.prunedForest G cG).absWeight :=
              ih _ hP_lt _ rfl hP_nv
            have hR_bound :
                k + 1 ≤ (NForest.remainderForest (NForest.singleton T') c).absWeight := by
              by_cases hcard_c : k + 2 ≤ c.support.card
              · have hiii := prop_annul2_iii hFnv c
                rw [NForest.deg_singleton] at hiii
                omega
              · have hR_nonlin : IsNonlinIndex ν
                    (NForest.remainderForest (NForest.singleton T') c).weight :=
                  prop_annul2_ii hFnv hc_ne_roots
                let nR : NIndex ν := ⟨_, hR_nonlin⟩
                have hnR_abs : nR.absWeight =
                    (NForest.remainderForest (NForest.singleton T') c).absWeight := by
                  have h1 : (nR.absWeight : ℤ) =
                      vecSum (NForest.remainderForest (NForest.singleton T') c).weight :=
                    nR.natCast_absWeight
                  have h2 : ((NForest.remainderForest (NForest.singleton T') c).absWeight : ℤ) =
                      vecSum (NForest.remainderForest (NForest.singleton T') c).weight :=
                    NForest.natCast_absWeight _
                  omega
                have hR_weight : (NForest.remainderForest (NForest.singleton T') c).weight =
                    T'.weight - ∑ σ ∈ c.support, NForest.subtreeWeight σ := by
                  have hadd := NForest.weight_add_remainderForest (NForest.singleton T') c
                  rw [NForest.weight_singleton, NForest.prunedForest_weight_eq_sum] at hadd
                  ext j
                  have hj := congrFun hadd j
                  simp only [Pi.add_apply, Pi.sub_apply] at hj ⊢
                  omega
                have hφ_R : φ (cDotZ lam nR) ≤ φ (cDotZ lam T'.weight) +
                    ∑ σ ∈ c.support, φ (cDotZ lam (NForest.subtreeWeight σ)) := by
                  change φ (cDotZ lam (NForest.remainderForest (NForest.singleton T') c).weight) ≤ _
                  rw [hR_weight, cDotZ_sub, cDotZ_sum]
                  exact seminorm_sub_sum_le hφ_neg hφ_add _ _ _
                have hroot_lt : φ (cDotZ lam T'.weight) < Om k / (k + 2 : ℝ) := by
                  have hr := (mem_genCountingSet_iff_of_ne_zero hk0).mp hroot
                  have hsub : (NForest.singleton T').subtreeAt? (NForest.singletonRoot T').path =
                      some T' := by
                    rw [NForest.path_singletonRoot, NForest.subtreeAt?_singleton_zero,
                      NTree.subtreeAt?_nil]
                  have hsw : NForest.subtreeWeight (NForest.singletonRoot T') = T'.weight := by
                    rw [NForest.subtreeWeight_def, NForest.vertexSubtree_def]
                    exact congrArg NTree.weight (option_get_congr'' hsub _ (by simp))
                  rwa [hsw] at hr
                have hsum_le : ∑ σ ∈ c.support, φ (cDotZ lam (NForest.subtreeWeight σ)) ≤
                    (c.support.card : ℝ) * (Om k / (k + 2 : ℝ)) := by
                  calc
                    ∑ σ ∈ c.support, φ (cDotZ lam (NForest.subtreeWeight σ))
                        ≤ ∑ _σ ∈ c.support, (Om k / (k + 2 : ℝ)) := by
                          refine Finset.sum_le_sum fun σ hσ ↦ ?_
                          rcases Finset.mem_image.mp hσ with ⟨μ, hμ, rfl⟩
                          have hμWG : μ ∈ WG := NForest.minimalCut_subset WG hμ
                          rw [subtreeWeight_attachVertexEquiv_symm_inr]
                          exact le_of_lt ((mem_genCountingSet_iff_of_ne_zero hk0).mp hμWG)
                    _ = (c.support.card : ℝ) * (Om k / (k + 2 : ℝ)) := by
                          simp [Finset.sum_const, nsmul_eq_mul]
                have hφ_lt : φ (cDotZ lam nR) < Om k := by
                  have hpos : (0 : ℝ) < (k + 2 : ℝ) := by positivity
                  have hcard_le : (c.support.card : ℝ) + 1 ≤ (k + 2 : ℝ) := by
                    exact_mod_cast (show c.support.card + 1 ≤ k + 2 by omega)
                  have hstep :
                      Om k / (k + 2 : ℝ) + (c.support.card : ℝ) * (Om k / (k + 2 : ℝ)) ≤ Om k := by
                    have hmul :
                        Om k / (k + 2 : ℝ) + (c.support.card : ℝ) * (Om k / (k + 2 : ℝ)) =
                          (((c.support.card : ℝ) + 1) / (k + 2 : ℝ)) * Om k := by ring
                    rw [hmul]
                    have hdiv : ((c.support.card : ℝ) + 1) / (k + 2 : ℝ) ≤ 1 :=
                      (div_le_one hpos).mpr hcard_le
                    nlinarith [hOm_pos k]
                  linarith
                by_contra hlt_k
                have hle_k : nR.absWeight ≤ k := by omega
                linarith [hOm_le nR k hle_k]
            have hWT_card : WT.card = WG.card + 1 := by
              rw [← hWT_erase, Finset.card_erase_add_one hroot]
            have habs_add := NForest.absWeight_add_remainderForest (NForest.singleton T') c
            rw [hpruned_eq] at habs_add
            have hWG_mul : WG.card * (k + 1) ≤ (NForest.prunedForest G cG).absWeight :=
              (Nat.mul_le_mul_right (k + 1) hWG_le_P).trans hIH_P
            rw [hWT_card, add_mul, one_mul, ← habs_add]
            omega
          · have hWT_card : WT.card = WG.card := by
              rw [← hWT_erase, Finset.erase_eq_of_notMem hroot]
            have hG_nv : NForest.NonVanishingForest G := prop_annul1_ii hFnv
            have hG_lt : G.size < s := by
              rw [← hFs, NForest.size_singleton, NForest.size_attach]; omega
            have hIH_G : WG.card * (k + 1) ≤ G.absWeight := ih G.size hG_lt G rfl hG_nv
            rw [hWT_card, NForest.absWeight_attach]
            omega

/-- Product form of `lem:counting` for diffeomorphisms: `#W_k(F) · (k + 1) ≤ |‖F‖|`
(`§6.1`, `lem:counting`). -/
theorem card_countingSetDiff_mul_le {ν : ℕ} {lam : Fin ν → ℂ}
    (hlam : ∀ n : NIndex ν, distInt (cDotZ lam n) ≠ 0)
    {F : NForest ν} (hF : NForest.NonVanishingForest F) (k : ℕ) :
    (countingSetDiff lam F k).card * (k + 1) ≤ F.absWeight :=
  card_countingSet_le lam distInt (omegaDiffViaLam lam) distInt_neg distInt_add_le
    (omegaDiffViaLam_pos hlam) (fun _ _ hn ↦ omegaDiffViaLam_le_distInt lam hn) F hF k

/-- Product form of `lem:counting` for vector fields: `#\tilde{W}_k(F) · (k + 1) ≤ |‖F‖|`
(`§6.1`, `lem:counting`). -/
theorem card_countingSetVF_mul_le {ν : ℕ} {lam : Fin ν → ℂ} (hlam : IsNonResonantVF lam)
    {F : NForest ν} (hF : NForest.NonVanishingForest F) (k : ℕ) :
    (countingSetVF lam F k).card * (k + 1) ≤ F.absWeight :=
  card_countingSet_le lam norm (omegaVF lam) norm_neg norm_add_le
    (omegaVF_pos hlam) (fun _ _ hn ↦ omegaVF_le_norm_cDotZ lam hn) F hF k

/-- Lemma `lem:counting` for diffeomorphisms: `#W_k(F) ≤ |‖F‖| / (k + 1)` for `F ∈ NV(𝒩)`
(`§6.1`, `L4345`). -/
theorem lem_counting_diff {ν : ℕ} {lam : Fin ν → ℂ}
    (hlam : ∀ n : NIndex ν, distInt (cDotZ lam n) ≠ 0)
    {F : NForest ν} (hF : NForest.NonVanishingForest F) (k : ℕ) :
    ((countingSetDiff lam F k).card : ℝ) ≤ (F.absWeight : ℝ) / (k + 1 : ℝ) := by
  have hkpos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  rw [le_div_iff₀ hkpos]
  exact_mod_cast card_countingSetDiff_mul_le hlam hF k

/-- Lemma `lem:counting` for vector fields: `#\tilde{W}_k(F) ≤ |‖F‖| / (k + 1)` for `F ∈ NV(𝒩)`
(`§6.1`, `L4349`). -/
theorem lem_counting_vf {ν : ℕ} {lam : Fin ν → ℂ} (hlam : IsNonResonantVF lam)
    {F : NForest ν} (hF : NForest.NonVanishingForest F) (k : ℕ) :
    ((countingSetVF lam F k).card : ℝ) ≤ (F.absWeight : ℝ) / (k + 1 : ℝ) := by
  have hkpos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  rw [le_div_iff₀ hkpos]
  exact_mod_cast card_countingSetVF_mul_le hlam hF k

/-! ### §6.2–§6.3 Vertex-product formulas and Abel-summation armould estimates -/

private lemma prod_sortedTrees_eq_list_prod {ν : ℕ} {F G : NForest ν} (h : F = G)
    (f : NTree ν → ℂ) :
    (G.sortedTrees.map f).prod = ∏ i : Fin F.sortedTrees.length, f F.sortedTrees[i] := by
  subst h
  rw [Fin.prod_univ_def]
  congr 1
  exact List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ by simp

private lemma treeProd_eq_prod_vertex {ν : ℕ} (g : (Fin ν → ℤ) → ℂ) (P : NTree ν → ℂ)
    (hstep : ∀ (n : NIndex ν) (G : NForest ν),
      P (NTree.attach n G) = g (NTree.attach n G).weight * (G.sortedTrees.map P).prod)
    (T : NTree ν) :
    P T = ∏ v : NTree.Vertex T, g (NTree.subtreeWeight v) := by
  induction T using NTree.indOnAttach with
  | h n G ih =>
    set T := NTree.attach n G
    rw [hstep n G, prod_sortedTrees_eq_list_prod (NTree.children_attach n G) P]
    symm
    rw [Fintype.prod_equiv (NTree.vertexEquiv T) _
      (fun x ↦ g (NTree.subtreeWeight ((NTree.vertexEquiv T).symm x)))
      (fun v ↦ by simp), Fintype.prod_sum_type, Fintype.prod_unique]
    refine congrArg₂ (· * ·) ?_ ?_
    · have hroot : (NTree.vertexEquiv T).symm (Sum.inl ()) = T.rootVertex :=
        (NTree.vertexEquiv T).injective (by simp [NTree.vertexEquiv_rootVertex])
      rw [show (default : Unit) = () from rfl, hroot, NTree.subtreeWeight_rootVertex]
    · rw [Fintype.prod_sigma]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hch : T.children.sortedTrees[i] ∈ G.trees :=
        (congrArg NForest.trees (NTree.children_attach n G)) ▸
          T.children.mem_sortedTrees_iff.mp (List.getElem_mem i.2)
      rw [ih _ hch]
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [NTree.subtreeWeight_def, NTree.subtreeWeight_def, NTree.vertexSubtree_vertexEquiv_inr]

private lemma forestProd_eq_prod_vertex {ν : ℕ} (g : (Fin ν → ℤ) → ℂ) (P : NTree ν → ℂ)
    (hstep : ∀ (n : NIndex ν) (G : NForest ν),
      P (NTree.attach n G) = g (NTree.attach n G).weight * (G.sortedTrees.map P).prod)
    (F : NForest ν) :
    (F.trees.map P).prod = ∏ σ : NForest.Vertex F, g (NForest.subtreeWeight σ) := by
  rw [← F.multiset_sortedTrees, Multiset.map_coe, Multiset.prod_coe,
    prod_sortedTrees_eq_list_prod rfl P]
  symm
  rw [Fintype.prod_equiv (NForest.vertexEquiv F) _
    (fun x ↦ g (NForest.subtreeWeight ((NForest.vertexEquiv F).symm x)))
    (fun σ ↦ by simp), Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [treeProd_eq_prod_vertex g P hstep (F.sortedTrees[i])]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [NForest.subtreeWeight_def, NTree.subtreeWeight_def, NForest.vertexSubtree_vertexEquiv_symm]

private lemma armouldVF_eq_prod_vertex {ν : ℕ} (lam : Fin ν → ℂ) {F : NForest ν}
    (hF : NForest.FPlus F) :
    NForest.armouldVF lam F = ∏ σ : NForest.Vertex F, (cDotZ lam (NForest.subtreeWeight σ))⁻¹ := by
  have hdef : NForest.armouldVF lam F = (F.trees.map fun T ↦ T.1.prodVF lam).prod := by
    classical
    change (if NForest.FPlus F then (F.trees.map fun T ↦ T.1.prodVF lam).prod else 0) = _
    exact ite_eq_left_iff.mpr (fun h ↦ absurd hF h)
  rw [hdef]
  exact forestProd_eq_prod_vertex (fun v ↦ (cDotZ lam v)⁻¹) (fun T ↦ T.1.prodVF lam)
    (fun n G ↦ by
      have hTval : (NTree.attach n G).1 = RawTree.node n (G.sortedTrees.map Subtype.val) := rfl
      have hraw := RawTree.prodVF_node lam n (G.sortedTrees.map Subtype.val)
      have hw : RawTree.weight (RawTree.node n (G.sortedTrees.map Subtype.val)) =
          (NTree.attach n G).weight := rfl
      rw [hTval, hraw, hw, List.map_map]
      rfl) F

private lemma armouldDiff_eq_prod_vertex {ν : ℕ} (q : Fin ν → ℂ) {F : NForest ν}
    (hF : NForest.FPlus F) :
    NForest.armouldDiff q F =
      ∏ σ : NForest.Vertex F, (cPowZ q (NForest.subtreeWeight σ) - 1)⁻¹ := by
  have hdef : NForest.armouldDiff q F = (F.trees.map fun T ↦ T.1.prodDiff q).prod := by
    classical
    change (if NForest.FPlus F then (F.trees.map fun T ↦ T.1.prodDiff q).prod else 0) = _
    exact ite_eq_left_iff.mpr (fun h ↦ absurd hF h)
  rw [hdef]
  exact forestProd_eq_prod_vertex (fun v ↦ (cPowZ q v - 1)⁻¹) (fun T ↦ T.1.prodDiff q)
    (fun n G ↦ by
      have hTval : (NTree.attach n G).1 = RawTree.node n (G.sortedTrees.map Subtype.val) := rfl
      have hraw := RawTree.prodDiff_node q n (G.sortedTrees.map Subtype.val)
      have hw : RawTree.weight (RawTree.node n (G.sortedTrees.map Subtype.val)) =
          (NTree.attach n G).weight := rfl
      rw [hTval, hraw, hw, List.map_map]
      rfl) F

private lemma abel_sum_first (M L : ℕ → ℝ) (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), (M k - M (k + 1)) * L (k + 1)) + M (m + 1) * L (m + 1) =
      M 0 * L 1 + ∑ k ∈ Finset.range m, M (k + 1) * (L (k + 2) - L (k + 1)) := by
  induction m with
  | zero => simp; ring
  | succ m ih =>
    conv_lhs => rw [Finset.sum_range_succ]
    conv_rhs => rw [Finset.sum_range_succ]
    have h2 : m + 1 + 1 = m + 2 := rfl
    rw [h2]
    linarith

private lemma abel_sum_second (L : ℕ → ℝ) (m : ℕ) :
    L 1 + ∑ k ∈ Finset.range m, (1 / (k + 2 : ℝ)) * (L (k + 2) - L (k + 1)) =
      (1 / (m + 1 : ℝ)) * L (m + 1) +
        ∑ k ∈ Finset.range m, (1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ)) * L (k + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hcast : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
    rw [hcast]
    linarith

private lemma sum_sdiff_telescope {V : Type*} [DecidableEq V] (W : ℕ → Finset V)
    (hanti : ∀ k, W (k + 1) ⊆ W k) (f : V → ℝ) (K : ℕ) :
    ∑ σ ∈ W 0 \ W K, f σ = ∑ k ∈ Finset.range K, ∑ σ ∈ W k \ W (k + 1), f σ := by
  have hsub : ∀ k, W k ⊆ W 0 := by
    intro k
    induction k with
    | zero => exact Finset.Subset.refl _
    | succ k ih => exact (hanti k).trans ih
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hdisj : Disjoint (W 0 \ W K) (W K \ W (K + 1)) := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      exact (Finset.mem_sdiff.mp hx₁).2 (Finset.mem_sdiff.mp hx₂).1
    have hunion : W 0 \ W (K + 1) = (W 0 \ W K) ∪ (W K \ W (K + 1)) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · intro ⟨hx0, hxK1⟩
        by_cases hxK : x ∈ W K
        · exact Or.inr ⟨hxK, hxK1⟩
        · exact Or.inl ⟨hx0, hxK⟩
      · rintro (⟨hx0, hxK⟩ | ⟨hxK, hxK1⟩)
        · exact ⟨hx0, fun h ↦ hxK (hanti K h)⟩
        · exact ⟨hsub K hxK, hxK1⟩
    rw [hunion, Finset.sum_union hdisj]

private lemma sum_log_inv_le_of_counting {V : Type*} [Fintype V] [DecidableEq V]
    (A : ℕ) (W : ℕ → Finset V) (hW0 : W 0 = Finset.univ)
    (hW_anti : ∀ k, W (k + 1) ⊆ W k)
    (hW_card : ∀ k, (W k).card * (k + 1) ≤ A)
    (L : ℕ → ℝ) (hL_mono : ∀ k, 1 ≤ k → L k ≤ L (k + 1))
    (hL_nonneg : ∀ k, 1 ≤ k → 0 ≤ L k)
    (hL_sum : Summable fun k : ℕ ↦ (1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ)) * L (k + 1))
    (hK : ∃ K : ℕ → ℕ, StrictMono K ∧ (∀ n, 1 ≤ K n) ∧
      Filter.Tendsto (fun n ↦ (1 / (K n : ℝ)) * L (K n)) Filter.atTop (nhds 0))
    (f : V → ℝ) (hf : ∀ k, ∀ σ ∈ W k \ W (k + 1), f σ ≤ L (k + 1)) :
    ∑ σ : V, f σ ≤
      (A : ℝ) * ∑' k : ℕ, (1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ)) * L (k + 1) := by
  let S := ∑' k : ℕ, (1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ)) * L (k + 1)
  have hbound : ∀ K : ℕ, max 1 A ≤ K →
      ∑ σ : V, f σ ≤ (A : ℝ) * ((1 / (K : ℝ)) * L K + S) := by
    intro K hKge
    obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
    have hWA : W (m + 1) = ∅ := by
      have hc : (W (m + 1)).card * (m + 2) ≤ A := hW_card (m + 1)
      have h0 : (W (m + 1)).card = 0 := by
        by_contra hne
        have h1 : 1 ≤ (W (m + 1)).card := Nat.pos_of_ne_zero hne
        have h2 : m + 2 ≤ (W (m + 1)).card * (m + 2) := by nlinarith
        omega
      exact Finset.card_eq_zero.mp h0
    have hsplit : ∑ σ : V, f σ = ∑ k ∈ Finset.range (m + 1), ∑ σ ∈ W k \ W (k + 1), f σ := by
      have ht := sum_sdiff_telescope W hW_anti f (m + 1)
      rw [hW0, hWA, Finset.sdiff_empty] at ht
      exact ht
    let M : ℕ → ℝ := fun k ↦ ((W k).card : ℝ)
    have hM_last : M (m + 1) = 0 := by simp [M, hWA]
    have hstep1 : ∑ σ : V, f σ ≤ ∑ k ∈ Finset.range (m + 1), (M k - M (k + 1)) * L (k + 1) := by
      rw [hsplit]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hcard_sdiff : ((W k \ W (k + 1)).card : ℝ) = M k - M (k + 1) := by
        have hle : (W (k + 1)).card ≤ (W k).card := Finset.card_le_card (hW_anti k)
        rw [Finset.card_sdiff_of_subset (hW_anti k), Nat.cast_sub hle]
      calc
        ∑ σ ∈ W k \ W (k + 1), f σ ≤ ∑ _σ ∈ W k \ W (k + 1), L (k + 1) :=
          Finset.sum_le_sum fun σ hσ ↦ hf k σ hσ
        _ = (M k - M (k + 1)) * L (k + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_sdiff]
    have hstep2 : ∑ k ∈ Finset.range (m + 1), (M k - M (k + 1)) * L (k + 1) =
        M 0 * L 1 + ∑ k ∈ Finset.range m, M (k + 1) * (L (k + 2) - L (k + 1)) := by
      have hab := abel_sum_first M L m
      rw [hM_last, zero_mul, add_zero] at hab
      exact hab
    have hstep3 : M 0 * L 1 + ∑ k ∈ Finset.range m, M (k + 1) * (L (k + 2) - L (k + 1)) ≤
        (A : ℝ) * (L 1 + ∑ k ∈ Finset.range m, (1 / (k + 2 : ℝ)) * (L (k + 2) - L (k + 1))) := by
      rw [mul_add, Finset.mul_sum]
      refine add_le_add ?_ (Finset.sum_le_sum fun k _ ↦ ?_)
      · have hM0 : M 0 ≤ (A : ℝ) := by
          change ((W 0).card : ℝ) ≤ (A : ℝ)
          exact_mod_cast (by simpa using hW_card 0 : (W 0).card ≤ A)
        exact mul_le_mul_of_nonneg_right hM0 (hL_nonneg 1 le_rfl)
      · have hMk : M (k + 1) ≤ (A : ℝ) / (k + 2 : ℝ) := by
          have hkpos : (0 : ℝ) < (k + 2 : ℝ) := by positivity
          rw [le_div_iff₀ hkpos]
          have hc := hW_card (k + 1)
          have hc' : ((W (k + 1)).card : ℝ) * (((k + 1 : ℕ) + 1 : ℕ) : ℝ) ≤ (A : ℝ) := by
            exact_mod_cast hc
          simpa [M, Nat.cast_add, add_assoc] using hc'
        have hd : 0 ≤ L (k + 2) - L (k + 1) := sub_nonneg.mpr (hL_mono (k + 1) (by omega))
        calc
          M (k + 1) * (L (k + 2) - L (k + 1))
              ≤ ((A : ℝ) / (k + 2 : ℝ)) * (L (k + 2) - L (k + 1)) :=
            mul_le_mul_of_nonneg_right hMk hd
          _ = (A : ℝ) * ((1 / (k + 2 : ℝ)) * (L (k + 2) - L (k + 1))) := by ring
    have hstep4 :
        ∑ k ∈ Finset.range m, (1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ)) * L (k + 1) ≤ S := by
      refine hL_sum.sum_le_tsum (Finset.range m) fun k _ ↦ ?_
      have h1 : 0 ≤ 1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ) := by
        have hpos1 : (0 : ℝ) < (k + 1 : ℝ) := by positivity
        have hpos2 : (0 : ℝ) < (k + 2 : ℝ) := by positivity
        rw [sub_nonneg, div_le_div_iff₀ hpos2 hpos1]
        linarith
      exact mul_nonneg h1 (hL_nonneg (k + 1) (by omega))
    have hA_nonneg : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg A
    have hab2 := abel_sum_second L m
    have hcastm : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [hcastm]
    calc
      ∑ σ : V, f σ ≤ (A : ℝ) * (L 1 +
          ∑ k ∈ Finset.range m, (1 / (k + 2 : ℝ)) * (L (k + 2) - L (k + 1))) :=
        hstep1.trans (hstep2 ▸ hstep3)
      _ = (A : ℝ) * ((1 / (m + 1 : ℝ)) * L (m + 1) +
          ∑ k ∈ Finset.range m, (1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ)) * L (k + 1)) := by
        rw [hab2]
      _ ≤ (A : ℝ) * ((1 / (m + 1 : ℝ)) * L (m + 1) + S) := by gcongr
  rcases hK with ⟨K, hKmono, _, hKtend⟩
  have hlim : Filter.Tendsto (fun n ↦ (A : ℝ) * ((1 / (K n : ℝ)) * L (K n) + S))
      Filter.atTop (nhds ((A : ℝ) * S)) := by
    have h1 := hKtend.add_const S
    simpa [zero_add] using h1.const_mul (A : ℝ)
  have hev : ∀ᶠ n in Filter.atTop, ∑ σ : V, f σ ≤ (A : ℝ) * ((1 / (K n : ℝ)) * L (K n) + S) := by
    filter_upwards [(hKmono.tendsto_atTop).eventually_ge_atTop (max 1 A)] with n hn
    exact hbound (K n) hn
  exact ge_of_tendsto hlim hev

private lemma norm_prod_inv_le_exp_of_sum_log {V : Type*} [Fintype V]
    (z : V → ℂ) (hz : ∀ σ, z σ ≠ 0) (B : ℝ) (A : ℕ)
    (hsum : ∑ σ : V, Real.log (1 / ‖z σ‖) ≤ (A : ℝ) * B) :
    ‖∏ σ : V, (z σ)⁻¹‖ ≤ (Real.exp B) ^ A := by
  have hnorm : ‖∏ σ : V, (z σ)⁻¹‖ = Real.exp (∑ σ : V, Real.log (1 / ‖z σ‖)) := by
    rw [norm_prod, Real.exp_sum]
    refine Finset.prod_congr rfl fun σ _ ↦ ?_
    have hpos : 0 < 1 / ‖z σ‖ := by positivity [norm_pos_iff.mpr (hz σ)]
    rw [norm_inv, Real.exp_log hpos, one_div]
  rw [hnorm, ← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr hsum

private lemma norm_prod_inv_le_exp_bruno {V : Type*} [Fintype V] [DecidableEq V]
    (A : ℕ) (Om : ℕ → ℝ) (W : ℕ → Finset V) (L : ℕ → ℝ) (z : V → ℂ)
    (hOm_pos : ∀ k, 0 < Om k) (hOm_le : ∀ k, Om k ≤ 1)
    (hOm_sum : Summable fun k : ℕ ↦ (1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ)) * Real.log (1 / Om (k + 1)))
    (hL_eq : ∀ k, L k = Real.log (((k : ℝ) + 2) / Om k))
    (hL_mono : ∀ k, 1 ≤ k → L k ≤ L (k + 1))
    (hW0 : W 0 = Finset.univ) (hW_anti : ∀ k, W (k + 1) ⊆ W k)
    (hW_card : ∀ k, (W k).card * (k + 1) ≤ A)
    (hK : ∃ K : ℕ → ℕ, StrictMono K ∧ (∀ n, 1 ≤ K n) ∧
      Filter.Tendsto (fun n ↦ (1 / (K n : ℝ)) * L (K n)) Filter.atTop (nhds 0))
    (hz : ∀ σ, z σ ≠ 0)
    (hlow : ∀ k, ∀ σ ∈ W k \ W (k + 1), Om (k + 1) / (((k + 1 : ℕ) : ℝ) + 2) ≤ ‖z σ‖) :
    ‖∏ σ : V, (z σ)⁻¹‖ ≤
      (Real.exp (brunoGamma +
        ∑' k : ℕ, (1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ)) * Real.log (1 / Om (k + 1)))) ^ A := by
  refine norm_prod_inv_le_exp_of_sum_log z hz _ A ?_
  have hL_split : ∀ k : ℕ, L (k + 1) = Real.log (k + 3 : ℝ) + Real.log (1 / Om (k + 1)) := by
    intro k
    rw [hL_eq (k + 1)]
    have hpos1 : (0 : ℝ) < (k + 3 : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < Om (k + 1) := hOm_pos (k + 1)
    have hcast : ((k + 1 : ℕ) : ℝ) + 2 = (k + 3 : ℝ) := by push_cast; ring
    rw [hcast, div_eq_mul_one_div, Real.log_mul (ne_of_gt hpos1) (ne_of_gt (one_div_pos.mpr hpos2))]
  have hterm_eq : ∀ k : ℕ,
      (1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ)) * L (k + 1) =
        (1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ)) * Real.log (k + 3 : ℝ) +
          (1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ)) * Real.log (1 / Om (k + 1)) := fun k ↦ by
    rw [hL_split k, mul_add]
  have hL_sum : Summable fun k : ℕ ↦ (1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ)) * L (k + 1) := by
    simp_rw [hterm_eq]; exact brunoGamma_summable.add hOm_sum
  have htsum : (∑' k : ℕ, (1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ)) * L (k + 1)) =
      brunoGamma + ∑' k : ℕ, (1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ)) * Real.log (1 / Om (k + 1)) := by
    simp_rw [hterm_eq]; rw [brunoGamma_def, brunoGamma_summable.tsum_add hOm_sum]
  rw [← htsum]
  refine sum_log_inv_le_of_counting A W hW0 hW_anti hW_card L hL_mono ?_ hL_sum hK
    (fun σ ↦ Real.log (1 / ‖z σ‖)) ?_
  · intro k _
    rw [hL_eq k]
    refine Real.log_nonneg ?_
    rw [one_le_div (hOm_pos k)]
    linarith [hOm_le k, Nat.cast_nonneg (α := ℝ) k]
  · intro k σ hσ
    rw [hL_eq (k + 1)]
    have hpos_rhs : 0 < Om (k + 1) / (((k + 1 : ℕ) : ℝ) + 2) :=
      div_pos (hOm_pos (k + 1)) (by positivity)
    have hinv : 1 / ‖z σ‖ ≤ (((k + 1 : ℕ) : ℝ) + 2) / Om (k + 1) :=
      (one_div_le_one_div_of_le hpos_rhs (hlow k σ hσ)).trans_eq (one_div_div _ _)
    exact Real.log_le_log (one_div_pos.mpr (norm_pos_iff.mpr (hz σ))) hinv

/-- Theorem `thm:estimvf`: Bruno armould bound for vector fields,
`‖\tilde{S}^F(λ)‖ ≤ exp(γ + B_{v.f.}(λ))^{|‖F‖|}` for every `F ∈ NV(𝒩)` (`§6.2`, `L4503`). -/
theorem thm_estimvf {ν : ℕ} {lam : Fin ν → ℂ} (hbr : IsBrunoVF lam)
    {F : NForest ν} (hF : NForest.NonVanishingForest F) :
    ‖NForest.armouldVF lam F‖ ≤
      (Real.exp (brunoGamma + brunoSeriesVF lam)) ^ F.absWeight := by
  have hlam : IsNonResonantVF lam := (isBrunoVF_def lam ▸ hbr).1
  have hsumVF : Summable fun k : ℕ ↦
      (1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ)) * Real.log (1 / omegaVF lam (k + 1)) :=
    (isBrunoVF_def lam ▸ hbr).2
  rw [armouldVF_eq_prod_vertex lam (nonVanishingForest_subset_fPlus hF), brunoSeriesVF_def]
  refine norm_prod_inv_le_exp_bruno F.absWeight (omegaVF lam) (countingSetVF lam F)
    (brunoLogSeqVF lam) (fun σ ↦ cDotZ lam (NForest.subtreeWeight σ))
    (omegaVF_pos hlam) (omegaVF_le_one lam) hsumVF (brunoLogSeqVF_apply lam)
    (fun k hk ↦ by obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
                   exact brunoLogSeqVF_mono hlam (Nat.le_succ m))
    (countingSetVF_zero lam F) ?_ (card_countingSetVF_mul_le hlam hF)
    (exists_tendsto_inv_mul_brunoLogSeqVF hbr)
    (fun σ ↦ (isNonResonantVF_iff_cDotZ.mp hlam) ⟨NForest.subtreeWeight σ, prop_annul2_i hF σ⟩) ?_
  · intro k σ hσ
    cases k with
    | zero => rw [countingSetVF_zero]; exact Finset.mem_univ σ
    | succ m =>
      rw [mem_countingSetVF_iff_of_ne_zero (Nat.succ_ne_zero _)] at hσ ⊢
      have hanti := omegaVF_div_strictAnti hlam (Nat.lt_succ_self m)
      have hcast1 : ((m + 1 : ℕ) : ℝ) + 2 = (m : ℝ) + 3 := by push_cast; ring
      have hcast2 : ((m + 2 : ℕ) : ℝ) + 2 = ((m + 1 : ℕ) : ℝ) + 3 := by push_cast; ring
      rw [hcast2] at hσ; rw [hcast1]; exact hσ.trans hanti
  · intro k σ hσ
    have hnot : σ ∉ countingSetVF lam F (k + 1) := (Finset.mem_sdiff.mp hσ).2
    rwa [mem_countingSetVF_iff_of_ne_zero (Nat.succ_ne_zero k), not_lt] at hnot

/-- Theorem `thm:estimq` via an explicit logarithmic lift `q_j = exp(2πi λ_j)`:
`‖S^F(q)‖ ≤ exp(γ + B(q))^{|‖F‖|}` for every `F ∈ NV(𝒩)` (`§6.3`, `L4780`). -/
theorem thm_estimq_of_exp {ν : ℕ} {q lam : Fin ν → ℂ}
    (hq : ∀ j, q j = Complex.exp (2 * Real.pi * Complex.I * lam j))
    (hbr : IsBrunoDiff q) {F : NForest ν} (hF : NForest.NonVanishingForest F) :
    ‖NForest.armouldDiff q F‖ ≤
      (Real.exp (brunoGamma + brunoSeriesDiff q)) ^ F.absWeight := by
  have hnr : IsNonResonantDiff q := (isBrunoDiff_def q ▸ hbr).1
  have hsumQ : Summable fun k : ℕ ↦
      (1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ)) * Real.log (1 / omegaDiff q (k + 1)) :=
    (isBrunoDiff_def q ▸ hbr).2
  have hlam : ∀ n : NIndex ν, distInt (cDotZ lam n) ≠ 0 := fun n ↦
    (cPowZ_ne_one_iff_distInt_ne_zero hq n).mp ((isNonResonantDiff_iff_cPowZ.mp hnr).2 n)
  have hsumLam : Summable fun k : ℕ ↦
      (1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ)) * Real.log (1 / omegaDiffViaLam lam (k + 1)) := by
    simpa only [omegaDiffViaLam_eq_omegaDiff hq] using hsumQ
  rw [armouldDiff_eq_prod_vertex q (nonVanishingForest_subset_fPlus hF), brunoSeriesDiff_def]
  simp_rw [← omegaDiffViaLam_eq_omegaDiff hq]
  refine norm_prod_inv_le_exp_bruno F.absWeight (omegaDiffViaLam lam) (countingSetDiff lam F)
    (brunoLogSeqDiff lam) (fun σ ↦ cPowZ q (NForest.subtreeWeight σ) - 1)
    (omegaDiffViaLam_pos hlam) (omegaDiffViaLam_le_one lam) hsumLam (brunoLogSeqDiff_apply lam)
    (fun k hk ↦ by obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
                   exact brunoLogSeqDiff_mono hlam (Nat.le_succ m))
    (countingSetDiff_zero lam F) ?_ (card_countingSetDiff_mul_le hlam hF)
    (exists_tendsto_inv_mul_brunoLogSeqDiff_of_isBrunoDiff hq hbr)
    (fun σ ↦ sub_ne_zero.mpr ((isNonResonantDiff_iff_cPowZ.mp hnr).2
      ⟨NForest.subtreeWeight σ, prop_annul2_i hF σ⟩)) ?_
  · intro k σ hσ
    cases k with
    | zero => rw [countingSetDiff_zero]; exact Finset.mem_univ σ
    | succ m =>
      rw [mem_countingSetDiff_iff_of_ne_zero (Nat.succ_ne_zero _)] at hσ ⊢
      have hanti := omegaDiffViaLam_div_strictAnti hlam (Nat.lt_succ_self m)
      have hcast1 : ((m + 1 : ℕ) : ℝ) + 2 = (m : ℝ) + 3 := by push_cast; ring
      have hcast2 : ((m + 2 : ℕ) : ℝ) + 2 = ((m + 1 : ℕ) : ℝ) + 3 := by push_cast; ring
      rw [hcast2] at hσ; rw [hcast1]; exact hσ.trans hanti
  · intro k σ hσ
    have hnot : σ ∉ countingSetDiff lam F (k + 1) := (Finset.mem_sdiff.mp hσ).2
    rw [mem_countingSetDiff_iff_of_ne_zero (Nat.succ_ne_zero k), not_lt] at hnot
    rw [cPowZ_eq_complexExp hq]
    set z := cDotZ lam (NForest.subtreeWeight σ)
    by_cases him : (1 / 2 : ℝ) < |z.im|
    · have hgt := norm_exp_two_pi_I_sub_one_gt_of_half_lt_abs_im him
      have hle1 : omegaDiffViaLam lam (k + 1) ≤ 1 := omegaDiffViaLam_le_one lam (k + 1)
      have hpos_den : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 2 := by positivity
      have hden3 : (3 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 2 := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hle_third : omegaDiffViaLam lam (k + 1) / (((k + 1 : ℕ) : ℝ) + 2) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ hpos_den (by positivity : (0 : ℝ) < 3)]; linarith
      exact hle_third.trans (le_of_lt hgt)
    · push Not at him
      exact hnot.trans (distInt_le_norm_exp_two_pi_I_sub_one him)

/-- Theorem `thm:estimq`: Bruno armould bound for diffeomorphisms,
`‖S^F(q)‖ ≤ exp(γ + B(q))^{|‖F‖|}` for every `F ∈ NV(𝒩)` (`§6.3`, `L4780`). -/
theorem thm_estimq {ν : ℕ} {q : Fin ν → ℂ} (hbr : IsBrunoDiff q)
    {F : NForest ν} (hF : NForest.NonVanishingForest F) :
    ‖NForest.armouldDiff q F‖ ≤
      (Real.exp (brunoGamma + brunoSeriesDiff q)) ^ F.absWeight :=
  thm_estimq_of_exp
    (fun j ↦
      (exp_two_pi_I_logLift ((isNonResonantDiff_iff.mp (isBrunoDiff_def q ▸ hbr).1).1 j)).symm)
    hbr hF

end

end Papers.arxiv_2507_13216
