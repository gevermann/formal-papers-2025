module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Cavalar, Mika Göös, Artur Riazanov,
   Anastasia Sofronova, Dmitry Sokolov, "Monotone Circuit Complexity of Matching",
   arXiv:2507.16105, https://arxiv.org/abs/2507.16105. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_16105.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matching Sunflower Lemma

Formalizes Lemma 1 (`lem:robust-sunflowers`, recalled from `PaperLib.SetFamily`) and Section 2
(`sec:sunflower`, `eq:error`, and Lemma 2 `lem:matching-sunflowers` / `lem:sunflower-bound`) of
Cavalar, Göös, Riazanov, Sofronova, and Sokolov, *Monotone Circuit Complexity of Matching*
(`arXiv:2507.16105`), reducing the matching sunflower lemma to Rao's robust sunflower lemma under
standard Lean axioms.

## Main declarations

- `robust_sunflower_lemma`: 1:1 recall of Lemma 1 (`lem:robust-sunflowers`) from
  `PaperLib.SetFamily.exists_robustSunflower_of_card_eq`.
- `endpointSet`, `card_endpointSet_of_isPartialMatching`: vertex endpoint set $V(M)$ in $K_{n,n}$.
- `IsConsistentWith`, `endpointSet_injOn_of_consistent`, `card_consistent_colorings`,
  `exists_consistent_coloring_card_ge`, `exists_consistent_coloring_three_pow_bound`: consistent
  $\ell$-labellings yielding a blocky subfamily where $M \mapsto V(M)$ is injective.
- `coreMatching`, `card_filter_endpointSet_eq`, `familyCore_filter_endpointSet_eq`: matching core
  $D = \bigcap \mathcal{M}'$ induced by an $(\varepsilon/2)$-robust vertex sunflower $\mathcal{V}'$.
- `cubeProb_matching_ge_of_robustSunflower`, `isMatchingSunflower_of_robustSunflower`: conditioning
  over $K_1$ via block-flipping masks (`eq:error`) and Section 2 Claim.
- `matching_sunflower_lemma`, `matching_sunflower_lemma_general`: Lemma 2 (Matching Sunflower
  Lemma).
-/

namespace Papers.arxiv_2507_16105

public section

open scoped BigOperators Finset
open PaperLib

/-! ### 0. Lemma 1: Robust Sunflower Lemma (`lem:robust-sunflowers`, `main.tex:122-127`) -/

/-- **Lemma 1 (Robust Sunflower Lemma, Rao 2020)** (`lem:robust-sunflowers`, `main.tex:122-127`):
there exists a universal constant `c > 0` such that every finite family `𝒮` of `ℓ`-element sets
(`1 ≤ ℓ`, `0 < ε ≤ 1 / 2`) of size `|𝒮| ≥ (c * log(ℓ / ε)) ^ ℓ` contains an `ε`-robust sunflower
`𝒮' ⊆ 𝒮`. -/
theorem robust_sunflower_lemma.{u} :
    ∃ c : ℝ, 0 < c ∧ ∀ {X : Type u} [Fintype X] [DecidableEq X] {ℓ : ℕ} {ε : ℝ}
      {𝒮 : Finset (Finset X)}, 1 ≤ ℓ → 0 < ε → ε ≤ 1 / 2 →
        (∀ S ∈ 𝒮, S.card = ℓ) →
        (c * Real.log ((ℓ : ℝ) / ε)) ^ ℓ ≤ (𝒮.card : ℝ) →
        ∃ 𝒮' ⊆ 𝒮, PaperLib.SetFamily.IsRobustSunflower ε 𝒮' :=
  PaperLib.SetFamily.exists_robustSunflower_of_card_eq.{u}

/-! ### 1. Endpoint Sets and Consistent Labellings -/

/-- The set $V(M) \subseteq [n] \sqcup [n]$ of vertex endpoints incident to edges of a partial
matching `M` in $K_{n,n}$. -/
def endpointSet {n : ℕ} (M : Finset (Fin n × Fin n)) : Finset (Fin n ⊕ Fin n) :=
  M.image (Sum.inl ∘ Prod.fst) ∪ M.image (Sum.inr ∘ Prod.snd)

/-- Left-vertex membership in `endpointSet M`. -/
theorem mem_endpointSet_inl {n : ℕ} {M : Finset (Fin n × Fin n)} {i : Fin n} :
    Sum.inl i ∈ endpointSet M ↔ ∃ j : Fin n, (i, j) ∈ M := by
  unfold endpointSet
  refine ⟨fun h ↦ ?_, fun ⟨j, hij⟩ ↦ Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨(i, j), hij, rfl⟩)⟩
  rcases Finset.mem_union.mp h with hL | hR
  · obtain ⟨⟨_, b⟩, hab, hia⟩ := Finset.mem_image.mp hL; cases Sum.inl.inj hia; exact ⟨b, hab⟩
  · obtain ⟨⟨_, _⟩, _, hba⟩ := Finset.mem_image.mp hR; cases hba

/-- Right-vertex membership in `endpointSet M`. -/
theorem mem_endpointSet_inr {n : ℕ} {M : Finset (Fin n × Fin n)} {j : Fin n} :
    Sum.inr j ∈ endpointSet M ↔ ∃ i : Fin n, (i, j) ∈ M := by
  unfold endpointSet
  refine ⟨fun h ↦ ?_, fun ⟨i, hij⟩ ↦ Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨(i, j), hij, rfl⟩)⟩
  rcases Finset.mem_union.mp h with hL | hR
  · obtain ⟨⟨_, _⟩, _, hab⟩ := Finset.mem_image.mp hL; cases hab
  · obtain ⟨⟨a, _⟩, hab, hjb⟩ := Finset.mem_image.mp hR; cases Sum.inr.inj hjb; exact ⟨a, hab⟩

/-- Every partial matching `M` has exactly `2 * M.card` vertex endpoints. -/
theorem card_endpointSet_of_isPartialMatching {n : ℕ} {M : Finset (Fin n × Fin n)}
    (hM : IsPartialMatching M) : (endpointSet M).card = 2 * M.card := by
  have hdisj : Disjoint (M.image (Sum.inl ∘ Prod.fst : Fin n × Fin n → Fin n ⊕ Fin n))
      (M.image (Sum.inr ∘ Prod.snd : Fin n × Fin n → Fin n ⊕ Fin n)) := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    obtain ⟨_, _, he1⟩ := Finset.mem_image.mp hv1
    obtain ⟨_, _, he2⟩ := Finset.mem_image.mp hv2
    rw [← he1] at he2; cases he2
  rw [endpointSet, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injOn (f := (Sum.inl ∘ Prod.fst : Fin n × Fin n → Fin n ⊕ Fin n))
      (fun _ h1 _ h2 h ↦ hM.injOn_fst h1 h2 (Sum.inl.inj h)),
    Finset.card_image_of_injOn (f := (Sum.inr ∘ Prod.snd : Fin n × Fin n → Fin n ⊕ Fin n))
      (fun _ h1 _ h2 h ↦ hM.injOn_snd h1 h2 (Sum.inr.inj h)), two_mul]

/-- A partial matching `M` is *consistent* with `b : Fin n ⊕ Fin n → Fin ℓ` if every edge of `M`
is monochromatic under `b` and distinct edges of `M` receive distinct labels. -/
def IsConsistentWith {n ℓ : ℕ} (b : Fin n ⊕ Fin n → Fin ℓ)
    (M : Finset (Fin n × Fin n)) : Prop :=
  (∀ e ∈ M, b (.inl e.1) = b (.inr e.2)) ∧
    Set.InjOn (fun e : Fin n × Fin n ↦ b (.inl e.1)) (M : Set (Fin n × Fin n))

/-- Decidability of `IsConsistentWith`. -/
instance instDecidableIsConsistentWith {n ℓ : ℕ} (b : Fin n ⊕ Fin n → Fin ℓ)
    (M : Finset (Fin n × Fin n)) : Decidable (IsConsistentWith b M) :=
  decidable_of_iff ((∀ e ∈ M, b (.inl e.1) = b (.inr e.2)) ∧
    ∀ e₁ ∈ M, ∀ e₂ ∈ M, b (.inl e₁.1) = b (.inl e₂.1) → e₁ = e₂)
    (by simp [IsConsistentWith, Set.InjOn])

private lemma subset_of_consistent_of_endpointSet_eq {n ℓ : ℕ} {b : Fin n ⊕ Fin n → Fin ℓ}
    {M₁ M₂ : Finset (Fin n × Fin n)} (hb₁ : IsConsistentWith b M₁)
    (hb₂ : IsConsistentWith b M₂) (hV : endpointSet M₁ = endpointSet M₂) : M₁ ⊆ M₂ := by
  rintro ⟨i, j⟩ he
  obtain ⟨j', hj'⟩ := mem_endpointSet_inl.mp (hV ▸ mem_endpointSet_inl.mpr ⟨j, he⟩)
  obtain ⟨i', hi'⟩ := mem_endpointSet_inr.mp (hV ▸ mem_endpointSet_inr.mpr ⟨i, he⟩)
  have hj_eq : j' = j := (Prod.ext_iff.mp (hb₂.2 hj' hi'
    ((hb₁.1 (i, j) he).trans (hb₂.1 (i', j) hi').symm))).2
  simpa [hj_eq] using hj'

/-- On any family of matchings consistent with a fixed labelling `b`, the endpoint map
`M ↦ endpointSet M` is injective. -/
theorem endpointSet_injOn_of_consistent {n ℓ : ℕ} (b : Fin n ⊕ Fin n → Fin ℓ)
    {ℳ : Finset (Finset (Fin n × Fin n))} (hb : ∀ M ∈ ℳ, IsConsistentWith b M) :
    Set.InjOn (endpointSet (n := n)) (ℳ : Set (Finset (Fin n × Fin n))) := fun M₁ h₁ M₂ h₂ hV ↦
  Finset.Subset.antisymm (subset_of_consistent_of_endpointSet_eq (hb M₁ h₁) (hb M₂ h₂) hV)
    (subset_of_consistent_of_endpointSet_eq (hb M₂ h₂) (hb M₁ h₁) hV.symm)

/-- Exactly `ℓ! * ℓ ^ (2 * n - 2 * ℓ)` labellings `b : Fin n ⊕ Fin n → Fin ℓ` are consistent with
a fixed `ℓ`-matching `M`. -/
theorem card_consistent_colorings {n ℓ : ℕ} {M : Finset (Fin n × Fin n)}
    (hM : IsPartialMatching M) (hcard : M.card = ℓ) :
    #(Finset.univ.filter fun b : Fin n ⊕ Fin n → Fin ℓ ↦ IsConsistentWith b M) =
      Nat.factorial ℓ * ℓ ^ (2 * n - 2 * ℓ) := by
  classical
  let T := (↥M ≃ Fin ℓ) × (↥(endpointSet M)ᶜ → Fin ℓ)
  let fwd : ∀ b : Fin n ⊕ Fin n → Fin ℓ,
      b ∈ Finset.univ.filter (fun b ↦ IsConsistentWith b M) → T := fun b hb ↦
    (Equiv.ofBijective (fun e : ↥M ↦ b (.inl e.1.1))
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun e₁ e₂ he ↦ Subtype.ext ((Finset.mem_filter.mp hb).2.2 e₁.2 e₂.2 he), by simp [hcard]⟩),
     fun v ↦ b v.1)
  let bwd : T → Fin n ⊕ Fin n → Fin ℓ := fun p v ↦ match v with
    | .inl i => if h : ∃ j : Fin n, (i, j) ∈ M then p.1 ⟨(i, h.choose), h.choose_spec⟩
      else p.2 ⟨.inl i, Finset.mem_compl.mpr fun hv ↦ h (mem_endpointSet_inl.mp hv)⟩
    | .inr j => if h : ∃ i : Fin n, (i, j) ∈ M then p.1 ⟨(h.choose, j), h.choose_spec⟩
      else p.2 ⟨.inr j, Finset.mem_compl.mpr fun hv ↦ h (mem_endpointSet_inr.mp hv)⟩
  have hbwd_inl : ∀ (p : T) {i j : Fin n} (hij : (i, j) ∈ M),
      bwd p (.inl i) = p.1 ⟨(i, j), hij⟩ := fun p {i j} hij ↦ by
    have hex : ∃ j' : Fin n, (i, j') ∈ M := ⟨j, hij⟩
    simp only [bwd, hex, ↓reduceDIte]
    exact congrArg p.1 (Subtype.ext (hM.injOn_fst hex.choose_spec hij rfl))
  have hbwd_inr : ∀ (p : T) {i j : Fin n} (hij : (i, j) ∈ M),
      bwd p (.inr j) = p.1 ⟨(i, j), hij⟩ := fun p {i j} hij ↦ by
    have hex : ∃ i' : Fin n, (i', j) ∈ M := ⟨i, hij⟩
    simp only [bwd, hex, ↓reduceDIte]
    exact congrArg p.1 (Subtype.ext (hM.injOn_snd hex.choose_spec hij rfl))
  have hbij : #(Finset.univ.filter fun b : Fin n ⊕ Fin n → Fin ℓ ↦ IsConsistentWith b M) =
      #(Finset.univ : Finset T) := by
    refine Finset.card_bij' fwd (fun p _ ↦ bwd p)
      (fun _ _ ↦ Finset.mem_univ _) (fun p _ ↦ ?_) (fun b hb ↦ ?_) (fun p _ ↦ ?_)
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun ⟨i, j⟩ he ↦ ?_,
        fun ⟨i₁, j₁⟩ he₁ ⟨i₂, j₂⟩ he₂ heq ↦ ?_⟩⟩
      · rw [hbwd_inl p he, hbwd_inr p he]
      · dsimp only at heq; rw [hbwd_inl p he₁, hbwd_inl p he₂] at heq
        exact congrArg Subtype.val (p.1.injective heq)
    · funext v; rcases v with i | j
      · by_cases h : ∃ j : Fin n, (i, j) ∈ M
        · obtain ⟨j, hij⟩ := h; exact hbwd_inl _ hij
        · simp [bwd, h, fwd]
      · by_cases h : ∃ i : Fin n, (i, j) ∈ M
        · obtain ⟨i, hij⟩ := h
          exact (hbwd_inr _ hij).trans ((Finset.mem_filter.mp hb).2.1 (i, j) hij)
        · simp [bwd, h, fwd]
    · refine Prod.ext (Equiv.ext fun ⟨⟨i, j⟩, he⟩ ↦ hbwd_inl p he) (funext fun ⟨e, he⟩ ↦ ?_)
      rcases e with i | j
      · have hnot : ¬ ∃ j : Fin n, (i, j) ∈ M :=
          fun h ↦ (Finset.mem_compl.mp he) (mem_endpointSet_inl.mpr h)
        simp [fwd, bwd, hnot]
      · have hnot : ¬ ∃ i : Fin n, (i, j) ∈ M :=
          fun h ↦ (Finset.mem_compl.mp he) (mem_endpointSet_inr.mpr h)
        simp [fwd, bwd, hnot]
  rw [hbij, Finset.card_univ, Fintype.card_prod,
    Fintype.card_equiv (Fintype.equivOfCardEq (by simp [hcard])), Fintype.card_coe, hcard,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Finset.card_compl,
    Fintype.card_sum, Fintype.card_fin, ← two_mul, card_endpointSet_of_isPartialMatching hM, hcard]

/-- Pigeonhole over labellings `b : Fin n ⊕ Fin n → Fin ℓ`: there exists `b` consistent with
enough matchings in `ℳ` so that `|ℳ| * ℓ! ≤ |ℳ_b| * ℓ ^ (2 * ℓ)`. -/
theorem exists_consistent_coloring_card_ge {n ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {ℳ : Finset (Finset (Fin n × Fin n))} (hℳ : ℳ ⊆ partialMatchingsOfSize n ℓ) :
    ∃ b : Fin n ⊕ Fin n → Fin ℓ,
      (ℳ.card : ℝ) * (Nat.factorial ℓ : ℝ) ≤
        ((ℳ.filter (IsConsistentWith b)).card : ℝ) * (ℓ : ℝ) ^ (2 * ℓ) := by
  by_cases hEmpty : ℳ = ∅
  · subst hEmpty; exact ⟨fun _ ↦ ⟨0, hℓ⟩, by simp⟩
  · obtain ⟨M₀, hM₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
    obtain ⟨hPM₀, hcard₀⟩ := mem_partialMatchingsOfSize.mp (hℳ hM₀)
    have hℓn : ℓ ≤ n := hcard₀ ▸ hPM₀.card_le
    have hsum : ∑ b : Fin n ⊕ Fin n → Fin ℓ, (ℳ.filter (IsConsistentWith b)).card =
        ℳ.card * (Nat.factorial ℓ * ℓ ^ (2 * n - 2 * ℓ)) := by
      simp only [Finset.card_filter]; rw [Finset.sum_comm]
      calc ∑ M ∈ ℳ, ∑ b : Fin n ⊕ Fin n → Fin ℓ, (if IsConsistentWith b M then 1 else 0)
          = ∑ M ∈ ℳ, #(Finset.univ.filter fun b : Fin n ⊕ Fin n → Fin ℓ ↦
              IsConsistentWith b M) := Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm
        _ = ∑ _M ∈ ℳ, Nat.factorial ℓ * ℓ ^ (2 * n - 2 * ℓ) := Finset.sum_congr rfl fun M hM ↦
              let h := mem_partialMatchingsOfSize.mp (hℳ hM); card_consistent_colorings h.1 h.2
        _ = ℳ.card * (Nat.factorial ℓ * ℓ ^ (2 * n - 2 * ℓ)) := by
              rw [Finset.sum_const, smul_eq_mul]
    obtain ⟨b, _, hb_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n ⊕ Fin n → Fin ℓ))
      (fun b ↦ (ℳ.filter (IsConsistentWith b)).card) ⟨fun _ ↦ ⟨0, hℓ⟩, Finset.mem_univ _⟩
    have hpig : ∑ c : Fin n ⊕ Fin n → Fin ℓ, (ℳ.filter (IsConsistentWith c)).card ≤
        (Finset.univ : Finset (Fin n ⊕ Fin n → Fin ℓ)).card *
          (ℳ.filter (IsConsistentWith b)).card := by
      simpa [smul_eq_mul] using Finset.sum_le_card_nsmul Finset.univ
        (fun c : Fin n ⊕ Fin n → Fin ℓ ↦ (ℳ.filter (IsConsistentWith c)).card)
        (ℳ.filter (IsConsistentWith b)).card hb_max
    have huniv : (Finset.univ : Finset (Fin n ⊕ Fin n → Fin ℓ)).card =
        ℓ ^ (2 * ℓ) * ℓ ^ (2 * n - 2 * ℓ) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin,
        Fintype.card_fin, ← two_mul, ← pow_add, Nat.add_sub_cancel' (by omega)]
    have hnat : (ℳ.card * Nat.factorial ℓ) * ℓ ^ (2 * n - 2 * ℓ) ≤
        ((ℳ.filter (IsConsistentWith b)).card * ℓ ^ (2 * ℓ)) * ℓ ^ (2 * n - 2 * ℓ) :=
      calc (ℳ.card * Nat.factorial ℓ) * ℓ ^ (2 * n - 2 * ℓ)
          = ∑ c : Fin n ⊕ Fin n → Fin ℓ, (ℳ.filter (IsConsistentWith c)).card := by
            rw [mul_assoc, ← hsum]
        _ ≤ _ := hpig
        _ = ((ℳ.filter (IsConsistentWith b)).card * ℓ ^ (2 * ℓ)) * ℓ ^ (2 * n - 2 * ℓ) := by
            rw [huniv]; ring
    refine ⟨b, ?_⟩
    exact_mod_cast Nat.le_of_mul_le_mul_right hnat (pow_pos (by omega : 0 < ℓ) _)

private lemma pow_le_three_pow_mul_factorial (ℓ : ℕ) :
    (ℓ : ℝ) ^ ℓ ≤ (3 : ℝ) ^ ℓ * (Nat.factorial ℓ : ℝ) := by
  have hexp_ℓ : Real.exp (ℓ : ℝ) ≤ (3 : ℝ) ^ ℓ := by
    calc Real.exp (ℓ : ℝ) = Real.exp ((ℓ : ℝ) * 1) := by simp
      _ = (Real.exp 1) ^ ℓ := Real.exp_nat_mul 1 ℓ
      _ ≤ (3 : ℝ) ^ ℓ := pow_le_pow_left₀ (Real.exp_pos 1).le
          (by linarith [Real.exp_one_lt_d9]) ℓ
  have hterm : (ℓ : ℝ) ^ ℓ / (Nat.factorial ℓ : ℝ) ≤
      ∑ i ∈ Finset.range (ℓ + 1), (ℓ : ℝ) ^ i / (Nat.factorial i : ℝ) :=
    Finset.single_le_sum (f := fun i ↦ (ℓ : ℝ) ^ i / (Nat.factorial i : ℝ))
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self ℓ))
  exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos ℓ))).mp
    (hterm.trans ((Real.sum_le_exp_of_nonneg (Nat.cast_nonneg ℓ) (ℓ + 1)).trans hexp_ℓ))

/-- Exponential-factorial sharpening of `exists_consistent_coloring_card_ge`: there exists a
labelling `b : Fin n ⊕ Fin n → Fin ℓ` consistent with at least `|ℳ| / (3 * ℓ) ^ ℓ` matchings. -/
theorem exists_consistent_coloring_three_pow_bound {n ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {ℳ : Finset (Finset (Fin n × Fin n))} (hℳ : ℳ ⊆ partialMatchingsOfSize n ℓ) :
    ∃ b : Fin n ⊕ Fin n → Fin ℓ,
      (ℳ.card : ℝ) ≤ ((ℳ.filter (IsConsistentWith b)).card : ℝ) * (3 * (ℓ : ℝ)) ^ ℓ := by
  obtain ⟨b, hb⟩ := exists_consistent_coloring_card_ge hℓ hℳ
  refine ⟨b, le_of_mul_le_mul_right ?_ (pow_pos (Nat.cast_pos.mpr hℓ) ℓ)⟩
  calc (ℳ.card : ℝ) * (ℓ : ℝ) ^ ℓ
      ≤ (ℳ.card : ℝ) * ((3 : ℝ) ^ ℓ * (Nat.factorial ℓ : ℝ)) :=
        mul_le_mul_of_nonneg_left (pow_le_three_pow_mul_factorial ℓ) (Nat.cast_nonneg _)
    _ = (3 : ℝ) ^ ℓ * ((ℳ.card : ℝ) * (Nat.factorial ℓ : ℝ)) := by ring
    _ ≤ (3 : ℝ) ^ ℓ * (((ℳ.filter (IsConsistentWith b)).card : ℝ) * (ℓ : ℝ) ^ (2 * ℓ)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = (((ℳ.filter (IsConsistentWith b)).card : ℝ) * (3 * (ℓ : ℝ)) ^ ℓ) * (ℓ : ℝ) ^ ℓ := by
        rw [two_mul, pow_add, mul_pow]; ring

/-! ### 2. Core Identification and Conditioning Bound (Section 2 Claim and `eq:error`) -/

/-- The matching `D` induced by the vertex core `K` under labelling `b`: all edges `(i, j)` whose
endpoints both belong to `K` and share the same block label `b (.inl i) = b (.inr j)`. -/
def coreMatching {n ℓ : ℕ} (b : Fin n ⊕ Fin n → Fin ℓ) (K : Finset (Fin n ⊕ Fin n)) :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e : Fin n × Fin n ↦
    Sum.inl e.1 ∈ K ∧ Sum.inr e.2 ∈ K ∧ b (.inl e.1) = b (.inr e.2)

/-- Membership in `coreMatching b K`. -/
theorem mem_coreMatching_iff {n ℓ : ℕ} {b : Fin n ⊕ Fin n → Fin ℓ}
    {K : Finset (Fin n ⊕ Fin n)} {e : Fin n × Fin n} :
    e ∈ coreMatching b K ↔ Sum.inl e.1 ∈ K ∧ Sum.inr e.2 ∈ K ∧ b (.inl e.1) = b (.inr e.2) := by
  simp [coreMatching]

/-- The matching subfamily `ℳ' := ℳb.filter (endpointSet · ∈ 𝒱')` has the same cardinality as
the vertex family `𝒱' ⊆ ℳb.image endpointSet`. -/
theorem card_filter_endpointSet_eq {n ℓ : ℕ} {b : Fin n ⊕ Fin n → Fin ℓ}
    {ℳb : Finset (Finset (Fin n × Fin n))} (hb : ∀ M ∈ ℳb, IsConsistentWith b M)
    {𝒱' : Finset (Finset (Fin n ⊕ Fin n))} (h𝒱' : 𝒱' ⊆ ℳb.image endpointSet) :
    (ℳb.filter fun M ↦ endpointSet M ∈ 𝒱').card = 𝒱'.card := by
  let ℳ' := ℳb.filter fun M ↦ endpointSet M ∈ 𝒱'
  change ℳ'.card = 𝒱'.card
  have himg : ℳ'.image endpointSet = 𝒱' := by
    ext V
    simp only [Finset.mem_image, Finset.mem_filter, ℳ']
    exact ⟨fun ⟨_, ⟨_, h⟩, heq⟩ ↦ heq ▸ h,
      fun hV ↦ let ⟨M, hM, heq⟩ := Finset.mem_image.mp (h𝒱' hV); ⟨M, ⟨hM, heq ▸ hV⟩, heq⟩⟩
  have hinj : Set.InjOn (endpointSet (n := n)) (ℳ' : Set (Finset (Fin n × Fin n))) :=
    (endpointSet_injOn_of_consistent b hb).mono fun _ hM ↦
      (Finset.mem_filter.mp (Finset.mem_coe.mp hM)).1
  rw [← himg, Finset.card_image_of_injOn hinj]

/-- The family core `⋂ ℳ'` of the matching subfamily `ℳ'` equals `coreMatching b (⋂ 𝒱')`. -/
theorem familyCore_filter_endpointSet_eq {n ℓ : ℕ} {b : Fin n ⊕ Fin n → Fin ℓ}
    {ℳb : Finset (Finset (Fin n × Fin n))} (hb : ∀ M ∈ ℳb, IsConsistentWith b M)
    {𝒱' : Finset (Finset (Fin n ⊕ Fin n))} (h𝒱' : 𝒱' ⊆ ℳb.image endpointSet)
    (hNe : 𝒱'.Nonempty) :
    PaperLib.SetFamily.familyCore (ℳb.filter fun M ↦ endpointSet M ∈ 𝒱') =
      coreMatching b (PaperLib.SetFamily.familyCore 𝒱') := by
  let ℳ' := ℳb.filter fun M ↦ endpointSet M ∈ 𝒱'
  have hℳ'Ne : ℳ'.Nonempty := by
    obtain ⟨V, hV⟩ := hNe
    obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp (h𝒱' hV)
    exact ⟨M, Finset.mem_filter.mpr ⟨hM, hV⟩⟩
  ext ⟨i, j⟩
  rw [PaperLib.SetFamily.mem_familyCore_iff, mem_coreMatching_iff]
  constructor
  · rintro ⟨_, he⟩
    obtain ⟨M₀, hM₀⟩ := hℳ'Ne
    have hcol : b (.inl i) = b (.inr j) := (hb M₀ (Finset.mem_filter.mp hM₀).1).1 (i, j) (he M₀ hM₀)
    refine ⟨PaperLib.SetFamily.mem_familyCore_iff.mpr ⟨hNe, fun V hV ↦ ?_⟩,
      PaperLib.SetFamily.mem_familyCore_iff.mpr ⟨hNe, fun V hV ↦ ?_⟩, hcol⟩
    · obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp (h𝒱' hV)
      exact mem_endpointSet_inl.mpr ⟨j, he M (Finset.mem_filter.mpr ⟨hM, hV⟩)⟩
    · obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp (h𝒱' hV)
      exact mem_endpointSet_inr.mpr ⟨i, he M (Finset.mem_filter.mpr ⟨hM, hV⟩)⟩
  · rintro ⟨hiK, hjK, hcol⟩
    refine ⟨hℳ'Ne, fun M hM ↦ ?_⟩
    obtain ⟨hMb, hMV⟩ := Finset.mem_filter.mp hM
    have hcons : IsConsistentWith b M := hb M hMb
    obtain ⟨j', hj'⟩ := mem_endpointSet_inl.mp
      ((PaperLib.SetFamily.mem_familyCore_iff.mp hiK).2 _ hMV)
    obtain ⟨i', hi'⟩ := mem_endpointSet_inr.mp
      ((PaperLib.SetFamily.mem_familyCore_iff.mp hjK).2 _ hMV)
    have hcol' : b (.inl (i, j').1) = b (.inl (i', j).1) :=
      hcol.trans (hcons.1 (i', j) hi').symm
    have hj_eq : j' = j := (Prod.ext_iff.mp (hcons.2 hj' hi' hcol')).2
    simpa [hj_eq] using hj'

private def uniqueCore {n ℓ : ℕ} (b : Fin n ⊕ Fin n → Fin ℓ)
    (K : Finset (Fin n ⊕ Fin n)) : Finset (Fin n ⊕ Fin n) :=
  K.filter fun v ↦ ∀ w ∈ K, w ≠ v → b w ≠ b v

private def blockMask {n ℓ : ℕ} (b : Fin n ⊕ Fin n → Fin ℓ)
    (K₁ : Finset (Fin n ⊕ Fin n)) (α : ↥K₁ → Bool) (v : Fin n ⊕ Fin n) : Bool :=
  decide (∃ u : ↥K₁, α u = false ∧ b v = b u.1)

private lemma blockMask_eq_not_on_uniqueCore {n ℓ : ℕ} (b : Fin n ⊕ Fin n → Fin ℓ)
    (K : Finset (Fin n ⊕ Fin n)) (α : ↥(uniqueCore b K) → Bool) (u₀ : ↥(uniqueCore b K)) :
    blockMask b (uniqueCore b K) α u₀.1 = !(α u₀) := by
  have hu₀Uniq : ∀ w ∈ K, w ≠ u₀.1 → b w ≠ b u₀.1 := (Finset.mem_filter.mp u₀.2).2
  cases hα : α u₀
  · simp only [blockMask, decide_eq_true_eq, Bool.not_false]; exact ⟨u₀, hα, rfl⟩
  · simp only [blockMask, decide_eq_false_iff_not, not_exists, not_and, Bool.not_true]
    intro u hu hbu
    have hu_eq : u.1 = u₀.1 := by
      by_contra hne
      exact hu₀Uniq u.1 (Finset.mem_filter.mp u.2).1 hne hbu.symm
    rw [Subtype.ext hu_eq, hα] at hu; cases hu

private lemma mem_uniqueCore_of_edge_endpoint {n ℓ : ℕ} {b : Fin n ⊕ Fin n → Fin ℓ}
    {M : Finset (Fin n × Fin n)} (hb : IsConsistentWith b M)
    {K : Finset (Fin n ⊕ Fin n)} (hKM : K ⊆ endpointSet M)
    {i j : Fin n} (hij : (i, j) ∈ M) :
    (Sum.inl i ∈ K → Sum.inr j ∉ K → Sum.inl i ∈ uniqueCore b K) ∧
      (Sum.inr j ∈ K → Sum.inl i ∉ K → Sum.inr j ∈ uniqueCore b K) := by
  have huniq : ∀ w ∈ K, b w = b (.inl i) → w = Sum.inl i ∨ w = Sum.inr j := by
    intro w hw hbw
    rcases w with i' | j'
    · obtain ⟨j'', hj''⟩ := mem_endpointSet_inl.mp (hKM hw)
      exact Or.inl (congrArg Sum.inl (Prod.ext_iff.mp (hb.2 hj'' hij hbw)).1)
    · obtain ⟨i'', hi''⟩ := mem_endpointSet_inr.mp (hKM hw)
      have hcol : b (.inl (i'', j').1) = b (.inl (i, j).1) := (hb.1 (i'', j') hi'').trans hbw
      exact Or.inr (congrArg Sum.inr (Prod.ext_iff.mp (hb.2 hi'' hij hcol)).2)
  refine ⟨fun hiK hjK ↦ Finset.mem_filter.mpr ⟨hiK, fun w hwK hne hbw ↦ ?_⟩,
    fun hjK hiK ↦ Finset.mem_filter.mpr ⟨hjK, fun w hwK hne hbw ↦ ?_⟩⟩
  · rcases huniq w hwK hbw with rfl | rfl; exacts [hne rfl, hjK hwK]
  · rcases huniq w hwK (hbw.trans (hb.1 (i, j) hij).symm) with rfl | rfl
    · exact hiK hwK
    · exact hne rfl

/-- Equation `(eq:error)` (`main.tex:255-257`): conditioning over `K₁` via block-flipping masks
shows that at least `1 - ε / 2` of all vertex colorings `x : Fin n ⊕ Fin n → Bool` make all
non-core edges of some `M ∈ ℳ'` monochromatic. -/
theorem cubeProb_matching_ge_of_robustSunflower {n ℓ : ℕ} {ε : ℝ}
    {b : Fin n ⊕ Fin n → Fin ℓ} {ℳb : Finset (Finset (Fin n × Fin n))}
    (hb : ∀ M ∈ ℳb, IsConsistentWith b M)
    {𝒱' : Finset (Finset (Fin n ⊕ Fin n))} (h𝒱'sub : 𝒱' ⊆ ℳb.image endpointSet)
    (h𝒱' : PaperLib.SetFamily.IsRobustSunflower (ε / 2) 𝒱') :
    1 - ε / 2 ≤ PaperLib.SetFamily.cubeProb fun x : Fin n ⊕ Fin n → Bool ↦
      ∃ M ∈ ℳb.filter fun M ↦ endpointSet M ∈ 𝒱',
        ∀ e ∈ M \ PaperLib.SetFamily.familyCore (ℳb.filter fun M ↦ endpointSet M ∈ 𝒱'),
          x (.inl e.1) = x (.inr e.2) := by
  classical
  let ℳ' := ℳb.filter fun M ↦ endpointSet M ∈ 𝒱'
  let K := PaperLib.SetFamily.familyCore 𝒱'
  let K₁ := uniqueCore b K
  have hK₁Sub : K₁ ⊆ K := Finset.filter_subset _ K
  have h𝒱'Ne : 𝒱'.Nonempty := Finset.card_pos.mp (by have := h𝒱'.card_ge_two; omega)
  have hCoreEq : PaperLib.SetFamily.familyCore ℳ' = coreMatching b K :=
    familyCore_filter_endpointSet_eq hb h𝒱'sub h𝒱'Ne
  let Ersf : (Fin n ⊕ Fin n → Bool) → Prop := fun y ↦ ∃ V ∈ 𝒱', ∀ v ∈ V \ K, y v = true
  let Ematch : (Fin n ⊕ Fin n → Bool) → Prop :=
    fun x ↦ ∃ M ∈ ℳ', ∀ e ∈ M \ coreMatching b K, x (.inl e.1) = x (.inr e.2)
  let G : Finset (Fin n ⊕ Fin n → Bool) := Finset.univ.filter Ersf
  let G₁ : Finset (Fin n ⊕ Fin n → Bool) :=
    Finset.univ.filter fun y ↦ (∀ u : ↥K₁, y u.1 = true) ∧ Ersf y
  let S : Finset (Fin n ⊕ Fin n → Bool) := Finset.univ.filter Ematch
  have hG_le : G.card ≤ ∑ _α : ↥K₁ → Bool, G₁.card := by
    rw [Finset.sum_const, smul_eq_mul, ← Finset.card_product]
    refine Finset.card_le_card_of_injOn
      (fun y ↦ (fun u : ↥K₁ ↦ y u.1, fun v ↦ if v ∈ K₁ then true else y v))
      (fun y hy ↦ ?_) (fun y₁ _ y₂ _ hEq ↦ ?_)
    · obtain ⟨V, hV, hyV⟩ := (Finset.mem_filter.mp hy).2
      refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun u ↦ by dsimp only; simp [u.2], ⟨V, hV, fun v hv ↦ ?_⟩⟩⟩
      have hvK₁ : v ∉ K₁ := fun hv' ↦ (Finset.mem_sdiff.mp hv).2 (hK₁Sub hv')
      dsimp only; simp [hvK₁, hyV v hv]
    · obtain ⟨hβ, hy'⟩ := Prod.mk.inj hEq
      ext v; by_cases hv : v ∈ K₁
      · exact congrFun hβ ⟨v, hv⟩
      · simpa [hv] using congrFun hy' v
  have hFiber_ge : ∀ α : ↥K₁ → Bool,
      G₁.card ≤ (S.filter fun x ↦ (fun u : ↥K₁ ↦ x u.1) = α).card := fun α ↦ by
    let f : (Fin n ⊕ Fin n → Bool) → (Fin n ⊕ Fin n → Bool) :=
      fun y v ↦ xor (y v) (blockMask b K₁ α v)
    have hf_invol : ∀ y, f (f y) = y := fun y ↦ by
      ext v; dsimp only [f]; cases y v <;> cases blockMask b K₁ α v <;> rfl
    refine Finset.card_le_card_of_injOn f (fun y hy ↦ ?_)
      (fun y₁ _ y₂ _ hEq ↦ by simpa [hf_invol] using congrArg f hEq)
    obtain ⟨hyK₁, V, hV, hyV⟩ := (Finset.mem_filter.mp hy).2
    obtain ⟨M, hMb, rfl⟩ := Finset.mem_image.mp (h𝒱'sub hV)
    have hMcons : IsConsistentWith b M := hb M hMb
    have hKM : K ⊆ endpointSet M := PaperLib.SetFamily.familyCore_subset_of_mem hV
    have hproj : (fun u : ↥K₁ ↦ f y u.1) = α := by
      ext u; dsimp only [f]; rw [hyK₁ u, blockMask_eq_not_on_uniqueCore]; cases α u <;> rfl
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, M, Finset.mem_filter.mpr ⟨hMb, hV⟩, ?_⟩, hproj⟩
    rintro ⟨i, j⟩ he
    obtain ⟨heM, heNotCore⟩ := Finset.mem_sdiff.mp he
    have hcol : b (.inl i) = b (.inr j) := hMcons.1 (i, j) heM
    have hnotBoth : ¬ (Sum.inl i ∈ K ∧ Sum.inr j ∈ K) :=
      fun ⟨hiK, hjK⟩ ↦ heNotCore (mem_coreMatching_iff.mpr ⟨hiK, hjK, hcol⟩)
    have hy_inl : y (.inl i) = true := by
      by_cases hiK : Sum.inl i ∈ K
      · exact hyK₁ ⟨.inl i, (mem_uniqueCore_of_edge_endpoint hMcons hKM heM).1 hiK
          (fun hjK ↦ hnotBoth ⟨hiK, hjK⟩)⟩
      · exact hyV (.inl i) (Finset.mem_sdiff.mpr ⟨mem_endpointSet_inl.mpr ⟨j, heM⟩, hiK⟩)
    have hy_inr : y (.inr j) = true := by
      by_cases hjK : Sum.inr j ∈ K
      · exact hyK₁ ⟨.inr j, (mem_uniqueCore_of_edge_endpoint hMcons hKM heM).2 hjK
          (fun hiK ↦ hnotBoth ⟨hiK, hjK⟩)⟩
      · exact hyV (.inr j) (Finset.mem_sdiff.mpr ⟨mem_endpointSet_inr.mpr ⟨i, heM⟩, hjK⟩)
    dsimp only [f]; rw [hy_inl, hy_inr, show blockMask b K₁ α (.inl i) =
      blockMask b K₁ α (.inr j) from by simp only [blockMask, hcol]]
  have hCardLe : G.card ≤ S.card := by
    have hS_sum : ∑ α : ↥K₁ → Bool, (S.filter fun x ↦ (fun u : ↥K₁ ↦ x u.1) = α).card = S.card := by
      have h := Finset.sum_fiberwise_of_maps_to (s := S) (t := (Finset.univ : Finset (↥K₁ → Bool)))
        (g := fun x (u : ↥K₁) ↦ x u.1) (fun _ _ ↦ Finset.mem_univ _) (fun _ ↦ 1)
      simp_rw [Finset.sum_const, smul_eq_mul, mul_one] at h; exact h
    exact hG_le.trans ((Finset.sum_le_sum fun α _ ↦ hFiber_ge α).trans_eq hS_sum)
  have hProbLe : PaperLib.SetFamily.cubeProb Ersf ≤ PaperLib.SetFamily.cubeProb Ematch := by
    classical
    rw [PaperLib.SetFamily.cubeProb_eq_card_filter_div,
      PaperLib.SetFamily.cubeProb_eq_card_filter_div]
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
    exact hCardLe
  have hCongr : PaperLib.SetFamily.cubeProb Ematch = PaperLib.SetFamily.cubeProb
      (fun x : Fin n ⊕ Fin n → Bool ↦
        ∃ M ∈ ℳ', ∀ e ∈ M \ PaperLib.SetFamily.familyCore ℳ', x (.inl e.1) = x (.inr e.2)) :=
    PaperLib.SetFamily.cubeProb_congr fun _ ↦ by simp only [Ematch, ← hCoreEq]
  exact ((PaperLib.SetFamily.isRobustSunflower_iff_cubeProb.mp h𝒱').2).trans
    (hProbLe.trans_eq hCongr)

/-- **Section 2 Claim (`main.tex:241-263`)**: combining `cubeProb_matching_ge_of_robustSunflower`
with `oddCutProb_le_two_mul_cubeProb` yields an `ε`-matching sunflower `ℳ'`. -/
theorem isMatchingSunflower_of_robustSunflower {n ℓ : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    {b : Fin n ⊕ Fin n → Fin ℓ} {ℳb : Finset (Finset (Fin n × Fin n))}
    (hb : ∀ M ∈ ℳb, IsConsistentWith b M)
    {𝒱' : Finset (Finset (Fin n ⊕ Fin n))} (h𝒱'sub : 𝒱' ⊆ ℳb.image endpointSet)
    (h𝒱' : PaperLib.SetFamily.IsRobustSunflower (ε / 2) 𝒱') :
    IsMatchingSunflower ε (ℳb.filter fun M ↦ endpointSet M ∈ 𝒱') := by
  let ℳ' := ℳb.filter fun M ↦ endpointSet M ∈ 𝒱'
  refine ⟨by rw [card_filter_endpointSet_eq hb h𝒱'sub]; exact h𝒱'.card_ge_two, ?_⟩
  let E : (Fin n × Fin n → Bool) → Prop :=
    fun x ↦ ∃ M ∈ ℳ', termEval (M \ PaperLib.SetFamily.familyCore ℳ') x = true
  have hcube_not : PaperLib.SetFamily.cubeProb (fun c ↦ ¬ E (cutGraph n c)) ≤ ε / 2 := by
    have hcongr : PaperLib.SetFamily.cubeProb (fun c ↦ ¬ E (cutGraph n c)) =
        PaperLib.SetFamily.cubeProb (fun c : Fin n ⊕ Fin n → Bool ↦ ¬ ∃ M ∈ ℳ',
          ∀ e ∈ M \ PaperLib.SetFamily.familyCore ℳ', c (.inl e.1) = c (.inr e.2)) := by
      refine PaperLib.SetFamily.cubeProb_congr fun c ↦ not_congr (exists_congr fun M ↦
        and_congr_right fun _ ↦ ?_)
      rw [termEval_eq_true_iff]
      exact forall_congr' fun e ↦ imp_congr_right fun _ ↦
        by rw [← Prod.eta e, cutGraph_eq_true_iff]
    rw [hcongr, cubeProb_not]
    linarith [cubeProb_matching_ge_of_robustSunflower hb h𝒱'sub h𝒱']
  have hodd_not : oddCutProb n (fun x ↦ ¬ E x) ≤ ε :=
    (oddCutProb_le_two_mul_cubeProb hn _).trans
      (by linarith [mul_le_mul_of_nonneg_left hcube_not zero_le_two])
  rw [oddCutProb_not hn] at hodd_not; linarith

/-! ### 3. Lemma 2: Matching Sunflower Lemma (`lem:matching-sunflowers` / `lem:sunflower-bound`) -/

/-- **Lemma 2 (Matching Sunflower Lemma)** (`lem:matching-sunflowers` / `lem:sunflower-bound`,
`main.tex:147-152`): there exists a universal constant `c > 0` such that every family `ℳ` of
`ℓ`-matchings in $K_{n,n}$ (`1 ≤ ℓ`, `0 < ε ≤ 1 / 2`) of size `|ℳ| ≥ (c * ℓ * log^2(ℓ / ε)) ^ ℓ`
contains an `ε`-matching sunflower `ℳ' ⊆ ℳ`. -/
theorem matching_sunflower_lemma :
    ∃ c : ℝ, 0 < c ∧ ∀ {n ℓ : ℕ} {ε : ℝ} {ℳ : Finset (Finset (Fin n × Fin n))},
      1 ≤ ℓ → 0 < ε → ε ≤ 1 / 2 → ℳ ⊆ partialMatchingsOfSize n ℓ →
        (c * (ℓ : ℝ) * (Real.log ((ℓ : ℝ) / ε)) ^ 2) ^ ℓ ≤ (ℳ.card : ℝ) →
        ∃ ℳ' ⊆ ℳ, IsMatchingSunflower ε ℳ' := by
  obtain ⟨C, hC, hRSF⟩ := robust_sunflower_lemma.{0}
  refine ⟨27 * C ^ 2, by positivity, fun {n ℓ} {ε} {ℳ} hℓ hε0 hε1 hℳ hSize ↦ ?_⟩
  have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hRatioGe2 : (2 : ℝ) ≤ (ℓ : ℝ) / ε := (le_div_iff₀ hε0).mpr (by linarith)
  have hLogPos : 0 < Real.log ((ℓ : ℝ) / ε) :=
    lt_of_lt_of_le (Real.log_pos one_lt_two) (Real.log_le_log zero_lt_two hRatioGe2)
  have hℳCardPos : (0 : ℝ) < (ℳ.card : ℝ) := lt_of_lt_of_le (pow_pos (by positivity) ℓ) hSize
  obtain ⟨M₀, hM₀⟩ := Finset.card_pos.mp (by exact_mod_cast hℳCardPos)
  obtain ⟨hPM₀, hcard₀⟩ := mem_partialMatchingsOfSize.mp (hℳ hM₀)
  have hn1 : 1 ≤ n := hℓ.trans (hcard₀ ▸ hPM₀.card_le)
  obtain ⟨b, hbCard⟩ := exists_consistent_coloring_three_pow_bound hℓ hℳ
  let ℳb := ℳ.filter (IsConsistentWith b)
  let 𝒱 := ℳb.image endpointSet
  have hbCons : ∀ M ∈ ℳb, IsConsistentWith b M := fun _ hM ↦ (Finset.mem_filter.mp hM).2
  have h𝒱Card : 𝒱.card = ℳb.card :=
    Finset.card_image_of_injOn (endpointSet_injOn_of_consistent b hbCons)
  have h𝒱Unif : ∀ V ∈ 𝒱, V.card = 2 * ℓ := fun V hV ↦ by
    obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hV
    obtain ⟨hPM, hcard⟩ := mem_partialMatchingsOfSize.mp (hℳ (Finset.mem_filter.mp hM).1)
    rw [card_endpointSet_of_isPartialMatching hPM, hcard]
  have hLog2ℓ : Real.log (((2 * ℓ : ℕ) : ℝ) / (ε / 2)) ≤ 3 * Real.log ((ℓ : ℝ) / ε) := by
    have h4Le : (4 : ℝ) ≤ ((ℓ : ℝ) / ε) ^ 2 := by nlinarith
    have hArgLe : ((2 * ℓ : ℕ) : ℝ) / (ε / 2) ≤ ((ℓ : ℝ) / ε) ^ 3 := by
      push_cast
      calc (2 * (ℓ : ℝ)) / (ε / 2) = 4 * ((ℓ : ℝ) / ε) := by ring
        _ ≤ ((ℓ : ℝ) / ε) ^ 2 * ((ℓ : ℝ) / ε) := mul_le_mul_of_nonneg_right h4Le (by positivity)
        _ = ((ℓ : ℝ) / ε) ^ 3 := by ring
    have hLogLe := Real.log_le_log (by positivity) hArgLe
    rwa [Real.log_pow, Nat.cast_ofNat] at hLogLe
  have hLog2ℓNonneg : 0 ≤ Real.log (((2 * ℓ : ℕ) : ℝ) / (ε / 2)) :=
    Real.log_nonneg (by push_cast; rw [le_div_iff₀ (by positivity)]; linarith)
  have hPow2ℓ : (3 * (ℓ : ℝ)) ^ ℓ * (C * Real.log (((2 * ℓ : ℕ) : ℝ) / (ε / 2))) ^ (2 * ℓ) ≤
      (27 * C ^ 2 * (ℓ : ℝ) * (Real.log ((ℓ : ℝ) / ε)) ^ 2) ^ ℓ :=
    calc (3 * (ℓ : ℝ)) ^ ℓ * (C * Real.log (((2 * ℓ : ℕ) : ℝ) / (ε / 2))) ^ (2 * ℓ)
        ≤ (3 * (ℓ : ℝ)) ^ ℓ * (3 * C * Real.log ((ℓ : ℝ) / ε)) ^ (2 * ℓ) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hC.le hLog2ℓNonneg)
            ((mul_le_mul_of_nonneg_left hLog2ℓ hC.le).trans_eq (by ring)) (2 * ℓ)) (by positivity)
      _ = (3 * (ℓ : ℝ)) ^ ℓ * ((3 * C * Real.log ((ℓ : ℝ) / ε)) ^ 2) ^ ℓ := by rw [pow_mul]
      _ = (27 * C ^ 2 * (ℓ : ℝ) * (Real.log ((ℓ : ℝ) / ε)) ^ 2) ^ ℓ := by rw [← mul_pow]; ring_nf
  have h𝒱Size : (C * Real.log (((2 * ℓ : ℕ) : ℝ) / (ε / 2))) ^ (2 * ℓ) ≤ (𝒱.card : ℝ) := by
    rw [h𝒱Card]
    exact le_of_mul_le_mul_left (hPow2ℓ.trans (hSize.trans (hbCard.trans_eq (by ring))))
      (by positivity)
  obtain ⟨𝒱', h𝒱'sub, h𝒱'⟩ := hRSF (by omega : 1 ≤ 2 * ℓ) (by positivity : 0 < ε / 2)
    (by linarith) h𝒱Unif h𝒱Size
  exact ⟨ℳb.filter fun M ↦ endpointSet M ∈ 𝒱',
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _),
    isMatchingSunflower_of_robustSunflower hn1 hbCons h𝒱'sub h𝒱'⟩

/-- **Matching Sunflower Lemma (general `ε > 0`)**: extends `matching_sunflower_lemma` to all
`ε > 0` by replacing `log(ℓ / ε)` with `log(max(ℓ / ε, 2))`. -/
theorem matching_sunflower_lemma_general :
    ∃ c : ℝ, 0 < c ∧ ∀ {n ℓ : ℕ} {ε : ℝ} {ℳ : Finset (Finset (Fin n × Fin n))},
      1 ≤ ℓ → 0 < ε → ℳ ⊆ partialMatchingsOfSize n ℓ →
        (c * (ℓ : ℝ) * (Real.log (max ((ℓ : ℝ) / ε) 2)) ^ 2) ^ ℓ ≤ (ℳ.card : ℝ) →
        ∃ ℳ' ⊆ ℳ, IsMatchingSunflower ε ℳ' := by
  obtain ⟨c₀, hc₀, hMain⟩ := matching_sunflower_lemma
  have hLog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set c : ℝ := max (4 * c₀) (2 / (Real.log 2) ^ 2)
  refine ⟨c, by positivity, fun {n ℓ} {ε} {ℳ} hℓ hε0 hℳ hSize ↦ ?_⟩
  have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hLogMaxPos : 0 < Real.log (max ((ℓ : ℝ) / ε) 2) :=
    lt_of_lt_of_le hLog2 (Real.log_le_log zero_lt_two (le_max_right _ _))
  by_cases hεHalf : ε ≤ 1 / 2
  · have hMaxEq : max ((ℓ : ℝ) / ε) 2 = (ℓ : ℝ) / ε :=
      max_eq_left ((le_div_iff₀ hε0).mpr (by linarith))
    have hBase : c₀ * (ℓ : ℝ) * (Real.log ((ℓ : ℝ) / ε)) ^ 2 ≤
        c * (ℓ : ℝ) * (Real.log (max ((ℓ : ℝ) / ε) 2)) ^ 2 := by
      rw [hMaxEq]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_trans (by linarith) (le_max_left _ _)) (by positivity)) (by positivity)
    exact hMain hℓ hε0 hεHalf hℳ
      ((pow_le_pow_left₀ (by rw [← hMaxEq]; positivity) hBase ℓ).trans hSize)
  · push Not at hεHalf
    by_cases hεOne : ε < 1
    · have hLogBound : Real.log ((ℓ : ℝ) / (1 / 2)) ≤ 2 * Real.log (max ((ℓ : ℝ) / ε) 2) := by
        have hLe : (ℓ : ℝ) / (1 / 2) ≤ (max ((ℓ : ℝ) / ε) 2) ^ 2 :=
          calc (ℓ : ℝ) / (1 / 2) = 2 * (ℓ : ℝ) := by ring
            _ ≤ 2 * ((ℓ : ℝ) / ε) := mul_le_mul_of_nonneg_left ((le_div_iff₀ hε0).mpr
                (by nlinarith)) zero_le_two
            _ ≤ (max ((ℓ : ℝ) / ε) 2) * (max ((ℓ : ℝ) / ε) 2) :=
              mul_le_mul (le_max_right _ _) (le_max_left _ _) (by positivity)
                (le_trans zero_le_two (le_max_right _ _))
            _ = (max ((ℓ : ℝ) / ε) 2) ^ 2 := (sq _).symm
        have hLogSq := Real.log_le_log (by positivity) hLe
        rwa [Real.log_pow, Nat.cast_ofNat] at hLogSq
      have hSqLe : (Real.log ((ℓ : ℝ) / (1 / 2))) ^ 2 ≤
          4 * (Real.log (max ((ℓ : ℝ) / ε) 2)) ^ 2 :=
        (pow_le_pow_left₀ (Real.log_nonneg ((le_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 2)).mpr
          (by linarith))) hLogBound 2).trans_eq (by ring)
      have hBase : c₀ * (ℓ : ℝ) * (Real.log ((ℓ : ℝ) / (1 / 2))) ^ 2 ≤
          c * (ℓ : ℝ) * (Real.log (max ((ℓ : ℝ) / ε) 2)) ^ 2 :=
        calc c₀ * (ℓ : ℝ) * (Real.log ((ℓ : ℝ) / (1 / 2))) ^ 2
            ≤ c₀ * (ℓ : ℝ) * (4 * (Real.log (max ((ℓ : ℝ) / ε) 2)) ^ 2) :=
              mul_le_mul_of_nonneg_left hSqLe (by positivity)
          _ = (4 * c₀) * (ℓ : ℝ) * (Real.log (max ((ℓ : ℝ) / ε) 2)) ^ 2 := by ring
          _ ≤ c * (ℓ : ℝ) * (Real.log (max ((ℓ : ℝ) / ε) 2)) ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
                (by positivity)) (by positivity)
      obtain ⟨ℳ', hℳ'Sub, hℳ'MS⟩ := hMain hℓ (by norm_num : (0 : ℝ) < 1 / 2) le_rfl hℳ
        ((pow_le_pow_left₀ (by positivity) hBase ℓ).trans hSize)
      exact ⟨ℳ', hℳ'Sub, hℳ'MS.mono_eps hεHalf.le⟩
    · push Not at hεOne
      have hTwoLeBase : (2 : ℝ) ≤ c * (ℓ : ℝ) * (Real.log (max ((ℓ : ℝ) / ε) 2)) ^ 2 :=
        calc (2 : ℝ) = (2 / (Real.log 2) ^ 2) * 1 * (Real.log 2) ^ 2 := by field_simp
          _ ≤ c * (ℓ : ℝ) * (Real.log (max ((ℓ : ℝ) / ε) 2)) ^ 2 :=
              mul_le_mul (mul_le_mul (le_max_right _ _) hℓ1 zero_le_one (by positivity))
                (pow_le_pow_left₀ hLog2.le (Real.log_le_log zero_lt_two (le_max_right _ _)) 2)
                (by positivity) (by positivity)
      have hTwoLePow : (2 : ℝ) ≤ (c * (ℓ : ℝ) * (Real.log (max ((ℓ : ℝ) / ε) 2)) ^ 2) ^ ℓ :=
        (show (2 : ℝ) ≤ (2 : ℝ) ^ ℓ by simpa using pow_le_pow_right₀ one_le_two hℓ).trans
          (pow_le_pow_left₀ zero_le_two hTwoLeBase ℓ)
      exact ⟨ℳ, Finset.Subset.rfl, by exact_mod_cast hTwoLePow.trans hSize,
        le_trans (by linarith) (oddCutProb_nonneg n _)⟩

end

end Papers.arxiv_2507_16105
