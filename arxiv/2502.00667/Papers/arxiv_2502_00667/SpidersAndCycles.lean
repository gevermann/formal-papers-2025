module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun-ichi Maezawa, Akira Saito, "Preorder
   induced by rainbow forbidden subgraphs", arXiv:2502.00667, https://arxiv.org/abs/2502.00667,
   DOI: https://doi.org/10.1016/j.disc.2025.114817. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2502_00667/README.md.
-/

public import Papers.arxiv_2502_00667.Domain

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Spiders Versus Cycles in the Rainbow-Forbidden Preorder

Formalizes the spider-vs-cycle results in Section 4.2 of `arXiv:2502.00667` together with shared
cyclic indexing and pattern-obstruction helpers used in the remainder of Section 4:
- $S_{2,2,1} \le C_k$ for every $k \ge 4$ (`rainbowPreorder_spider221_cycleGraph`) and its
  immediate consequence $P_5 \le C_4$ (`rainbowPreorder_pathGraph_five_cycleGraph_four`);
- $S_{3,1,1} \not\le C_4$ (`not_rainbowPreorder_spider311_cycleGraph_four`) and
  $S_{3,1,1} \le C_k$ for every $k \ge 5$ (`rainbowPreorder_spider311_cycleGraph`).

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_00667.rainbowPreorder_spider221_cycleGraph`
- `Papers.arxiv_2502_00667.rainbowPreorder_pathGraph_five_cycleGraph_four`
- `Papers.arxiv_2502_00667.not_rainbowPreorder_spider311_cycleGraph_four`
- `Papers.arxiv_2502_00667.rainbowPreorder_spider311_cycleGraph`

## Source correspondence

Corresponds to `rainbow_forbidden_for_arXiv.tex`, Section 4.2
(lines 1228–1556): Theorem `\label{S221_and_cycles}` (L1258–1405), Corollary `\label{P5C4}`
(L1409–1412), and Theorem `\label{S311_and_cycles}` (L1413–1556).

## Formalization Notes

- In the proof of Theorem `\label{S311_and_cycles}` (2) (L1524–1555), deducing
  $c(x_i z_2) \in \{i, i+1, b_2\}$ and $c(x_i z_2) \in \{i-1, i-2, b_2\}$ from $T_2$ assumes that
  $\{i, i+1, b_1, b_2\}$ and $\{i-1, i-2, b_1, b_2\}$ each consist of $4$ distinct colors, which
  fails when $b_2 \in \{i-2, i-1, i, i+1\}$ (in particular for $k = 5$ at $i = b_2 + 2$, where
  $T_1$ already forces $c(x_{b_2+2} z_2) \ne b_2$). The theorem statement holds as written for all
  $k \ge 5$ and is proved in `rainbowPreorder_spider311_cycleGraph` by inspecting $c(x_{j+2} z_2)$
  and $c(x_{j-1} z_2)$ when $b_2 = c(x_j x_{j+1})$.
-/

public section

namespace Papers.arxiv_2502_00667

open SimpleGraph

/-! ### 1. Cyclic Indexing and Rainbow Pattern Helpers -/

private lemma topGet_comm {V K : Type*} (C : TopEdgeLabeling V K) {u v : V}
    (huv : u ≠ v) (hvu : v ≠ u) : C.get u v huv = C.get v u hvu :=
  congrArg C (Subtype.ext Sym2.eq_swap)

private lemma topGet_congr {V K : Type*} (C : TopEdgeLabeling V K) {u₁ v₁ u₂ v₂ : V}
    (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂) (hu : u₁ = u₂) (hv : v₁ = v₂) :
    C.get u₁ v₁ h₁ = C.get u₂ v₂ h₂ := by subst hu; subst hv; rfl

private lemma topGet_eq {V K : Type*} (C : TopEdgeLabeling V K) {u₁ v₁ u₂ v₂ : V} {c : K}
    (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂) (hu : u₁ = u₂) (hv : v₁ = v₂) (hc : C.get u₂ v₂ h₂ = c) :
    C.get u₁ v₁ h₁ = c := (topGet_congr C h₁ h₂ hu hv).trans hc

private lemma topGet_swap_eq {V K : Type*} (C : TopEdgeLabeling V K) {u₁ v₁ u₂ v₂ : V} {c : K}
    (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂) (hu : u₁ = v₂) (hv : v₁ = u₂) (hc : C.get u₂ v₂ h₂ = c) :
    C.get u₁ v₁ h₁ = c := by subst hu; subst hv; exact (topGet_comm C h₁ h₂).trans hc

/-- Cyclic successor on `Fin k`. -/
def cycNext {k : ℕ} (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- Value of `cycNext i`. -/
lemma cycNext_val {k : ℕ} (i : Fin k) : (cycNext i).val = (i.val + 1) % k := by
  dsimp [cycNext]

/-- Cyclic predecessor on `Fin k`. -/
def cycPrev {k : ℕ} (i : Fin k) : Fin k :=
  ⟨(i.val + k - 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- Value of `cycPrev i`. -/
lemma cycPrev_val {k : ℕ} (i : Fin k) : (cycPrev i).val = (i.val + k - 1) % k := by
  dsimp [cycPrev]

lemma cycNext_cycPrev {k : ℕ} (i : Fin k) : cycNext (cycPrev i) = i := by
  have hi := i.isLt; apply Fin.ext; change ((i.val + k - 1) % k + 1) % k = i.val
  by_cases hi0 : i.val = 0
  · have hk1 : i.val + k - 1 = k - 1 := by omega
    rw [hk1, Nat.mod_eq_of_lt (show k - 1 < k by omega), show k - 1 + 1 = k by omega,
      Nat.mod_self, hi0]
  · rw [show i.val + k - 1 = (i.val - 1) + k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show i.val - 1 < k by omega), show i.val - 1 + 1 = i.val by omega,
      Nat.mod_eq_of_lt hi]

lemma cycNext_ne {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : cycNext i ≠ i := by
  intro h; have hv : (i.val + 1) % k = i.val := congrArg Fin.val h
  by_cases hlt : i.val + 1 < k
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · rw [show i.val + 1 = k by omega, Nat.mod_self] at hv; omega

lemma cycleGraph_adj_cycNext {k : ℕ} (hk : 3 ≤ k) (i : Fin k) :
    (cycleGraph k).Adj i (cycNext i) := by
  rw [cycleGraph_adj']; right; rw [Fin.sub_def]; change (k - i.val + (i.val + 1) % k) % k = 1
  by_cases hlt : i.val + 1 < k
  · rw [Nat.mod_eq_of_lt hlt, show k - i.val + (i.val + 1) = 1 + k by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [show i.val + 1 = k by omega, Nat.mod_self, show k - i.val + 0 = 1 by omega,
      Nat.mod_eq_of_lt (by omega)]

lemma cycleGraph_adj_iff_cycNext {k : ℕ} (hk : 3 ≤ k) {u v : Fin k} :
    (cycleGraph k).Adj u v ↔ v = cycNext u ∨ u = cycNext v := by
  have step : ∀ {a b : Fin k}, (b - a).val = 1 → b = cycNext a := fun {a b} h1 ↦ by
    apply Fin.ext; rw [Fin.sub_def] at h1
    change (k - a.val + b.val) % k = 1 at h1; change b.val = (a.val + 1) % k
    by_cases ha : a.val + 1 < k
    · rw [Nat.mod_eq_of_lt ha]
      by_cases hab : a.val ≤ b.val
      · rw [show k - a.val + b.val = (b.val - a.val) + k by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at h1; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
    · rw [show a.val + 1 = k by omega, Nat.mod_self]
      rw [show k - a.val + b.val = b.val + 1 by omega] at h1
      by_cases hb : b.val + 1 < k
      · rw [Nat.mod_eq_of_lt hb] at h1; omega
      · rw [show b.val + 1 = k by omega, Nat.mod_self] at h1; omega
  exact ⟨fun hadj ↦ (cycleGraph_adj'.mp hadj).elim (Or.inr ∘ step) (Or.inl ∘ step),
    fun h ↦ h.elim (fun e ↦ e ▸ cycleGraph_adj_cycNext hk u)
      (fun e ↦ e ▸ (cycleGraph_adj_cycNext hk v).symm)⟩

/-- Color of the `i`-th cycle edge `f i - f (cycNext i)` in a cycle copy `f`. -/
def cycEdgeColorFin {V K : Type*} {k : ℕ} (hk : 3 ≤ k) (C : TopEdgeLabeling V K)
    (f : Copy (cycleGraph k) (⊤ : SimpleGraph V)) (i : Fin k) : K :=
  C.get (f i) (f (cycNext i)) (f.injective.ne (cycNext_ne (by omega) i).symm)

lemma cycEdgeColorFin_eq {V K : Type*} {k : ℕ} (hk : 3 ≤ k) (C : TopEdgeLabeling V K)
    (f : Copy (cycleGraph k) (⊤ : SimpleGraph V)) (i : Fin k)
    (hne : f i ≠ f (cycNext i)) :
    cycEdgeColorFin hk C f i = C.get (f i) (f (cycNext i)) hne :=
  topGet_congr C _ hne rfl rfl

lemma cycEdgeColorFin_get_prev {V K : Type*} {k : ℕ} (hk : 3 ≤ k)
    (C : TopEdgeLabeling V K) (f : Copy (cycleGraph k) (⊤ : SimpleGraph V))
    (i : Fin k) (hne : f i ≠ f (cycPrev i)) :
    C.get (f i) (f (cycPrev i)) hne = cycEdgeColorFin hk C f (cycPrev i) :=
  topGet_swap_eq C hne _ (congrArg f (cycNext_cycPrev i).symm) rfl rfl

lemma cycEdgeColorFin_injective {V K : Type*} {k : ℕ} (hk : 3 ≤ k)
    (C : TopEdgeLabeling V K) (f : Copy (cycleGraph k) (⊤ : SimpleGraph V))
    (hf : C.IsRainbowGraphCopy f) : Function.Injective (cycEdgeColorFin hk C f) := by
  intro i j hij
  have hs := (EdgeLabeling.isRainbowGraphCopy_iff_get.mp hf)
    (cycleGraph_adj_cycNext hk i) (cycleGraph_adj_cycNext hk j) hij
  rcases Sym2.eq_iff.mp hs with ⟨h, _⟩ | ⟨h1, h2⟩
  · exact h
  · have hv1 : i.val = (j.val + 1) % k := congrArg Fin.val h1
    have hv2 : (i.val + 1) % k = j.val := congrArg Fin.val h2
    by_cases hj : j.val + 1 < k <;> by_cases hi : i.val + 1 < k
    · rw [Nat.mod_eq_of_lt hj] at hv1; rw [Nat.mod_eq_of_lt hi] at hv2; omega
    · rw [Nat.mod_eq_of_lt hj] at hv1
      rw [show i.val + 1 = k by omega, Nat.mod_self] at hv2; omega
    · rw [show j.val + 1 = k by omega, Nat.mod_self] at hv1
      rw [Nat.mod_eq_of_lt hi] at hv2; omega
    · exact Fin.ext (by omega)

lemma isRainbowCopy_cycle_of_injective {V K : Type*} {k : ℕ} (hk : 3 ≤ k)
    (C : TopEdgeLabeling V K) (f : Copy (cycleGraph k) (⊤ : SimpleGraph V))
    (hinj : Function.Injective (cycEdgeColorFin hk C f)) : C.IsRainbowGraphCopy f := by
  rw [EdgeLabeling.isRainbowGraphCopy_iff_get]; intro u₁ v₁ u₂ v₂ h₁ h₂ heq
  have step : ∀ {u v : Fin k} (h : (cycleGraph k).Adj u v),
      ∃ a : Fin k, s(u, v) = s(a, cycNext a) ∧
        C.get (f u) (f v) (f.toHom.map_adj h) = cycEdgeColorFin hk C f a := fun {u v} h ↦ by
    rcases (cycleGraph_adj_iff_cycNext hk).mp h with rfl | rfl
    · exact ⟨u, rfl, rfl⟩
    · exact ⟨v, Sym2.eq_swap, topGet_comm C _ _⟩
  obtain ⟨a₁, hs₁, hc₁⟩ := step h₁; obtain ⟨a₂, hs₂, hc₂⟩ := step h₂
  obtain rfl := hinj (hc₁.symm.trans (heq.trans hc₂))
  exact hs₁.trans hs₂.symm

/-- Integer-indexed vertex coordinate on `Fin k` modulo `k`. -/
def cycIdx {k : ℕ} (hk : 1 ≤ k) (n : ℤ) : Fin k :=
  ⟨(n % (k : ℤ)).toNat, by
    have := Int.emod_nonneg n (by omega : (k : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos n (by omega : (0 : ℤ) < k); omega⟩

lemma cycIdx_coe {k : ℕ} (hk : 1 ≤ k) (i : Fin k) : cycIdx hk (i.val : ℤ) = i := by
  apply Fin.ext; change ((i.val : ℤ) % (k : ℤ)).toNat = i.val
  rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega

lemma cycIdx_add_one {k : ℕ} (hk : 1 ≤ k) (n : ℤ) :
    cycIdx hk (n + 1) = cycNext (cycIdx hk n) := by
  apply Fin.ext; change ((n + 1) % (k : ℤ)).toNat = ((n % (k : ℤ)).toNat + 1) % k
  by_cases hk1 : k = 1
  · subst hk1; simp
  · have h0 := Int.emod_nonneg n (by omega : (k : ℤ) ≠ 0)
    have hlt := Int.emod_lt_of_pos n (by omega : (0 : ℤ) < k)
    rw [show (n + 1) % (k : ℤ) = (n % (k : ℤ) + 1) % (k : ℤ) by
      rw [Int.add_emod, Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ 1) (by omega)]]
    by_cases h1 : n % (k : ℤ) + 1 < (k : ℤ)
    · rw [Int.emod_eq_of_lt (by omega) h1, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [show n % (k : ℤ) + 1 = (k : ℤ) by omega, Int.emod_self,
        show (n % (k : ℤ)).toNat + 1 = k by omega, Nat.mod_self]; rfl

lemma cycIdx_ne {k : ℕ} (hk : 1 ≤ k) {a b : ℤ} (hne : a ≠ b)
    (h1 : -(k : ℤ) < a - b) (h2 : a - b < (k : ℤ)) : cycIdx hk a ≠ cycIdx hk b := by
  intro heq
  have hv : (a % (k : ℤ)).toNat = (b % (k : ℤ)).toNat := congrArg Fin.val heq
  have ha0 := Int.toNat_of_nonneg (Int.emod_nonneg a (by omega : (k : ℤ) ≠ 0))
  have hb0 := Int.toNat_of_nonneg (Int.emod_nonneg b (by omega : (k : ℤ) ≠ 0))
  have hab_mod : a % (k : ℤ) = b % (k : ℤ) := by omega
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hab_mod)
  have hq0 : q = 0 := by by_contra hq0; rcases lt_or_gt_of_ne hq0 with _ | _ <;> nlinarith
  rw [hq0, mul_zero] at hq; omega

/-- Integer-indexed cycle edge color `cycEdgeColorFin hk C f (cycIdx _ n)`. -/
def cycEdgeColor {V K : Type*} {k : ℕ} (hk : 3 ≤ k) (C : TopEdgeLabeling V K)
    (f : Copy (cycleGraph k) (⊤ : SimpleGraph V)) (n : ℤ) : K :=
  cycEdgeColorFin hk C f (cycIdx (by omega) n)

lemma cycEdgeColor_get_fwd {V K : Type*} {k : ℕ} (hk : 3 ≤ k) (C : TopEdgeLabeling V K)
    (f : Copy (cycleGraph k) (⊤ : SimpleGraph V)) (a b : ℤ)
    (hne : f (cycIdx (by omega) a) ≠ f (cycIdx (by omega) b)) (hab : b = a + 1 := by omega) :
    C.get (f (cycIdx (by omega) a)) (f (cycIdx (by omega) b)) hne = cycEdgeColor hk C f a := by
  subst hab; exact topGet_congr C hne _ rfl (congrArg f (cycIdx_add_one (by omega) a))

lemma cycEdgeColor_get_bwd {V K : Type*} {k : ℕ} (hk : 3 ≤ k) (C : TopEdgeLabeling V K)
    (f : Copy (cycleGraph k) (⊤ : SimpleGraph V)) (a b : ℤ)
    (hne : f (cycIdx (by omega) a) ≠ f (cycIdx (by omega) b)) (hab : a = b + 1 := by omega) :
    C.get (f (cycIdx (by omega) a)) (f (cycIdx (by omega) b)) hne = cycEdgeColor hk C f b :=
  (topGet_comm C hne hne.symm).trans (cycEdgeColor_get_fwd hk C f b a hne.symm hab)

lemma cycEdgeColor_ne {V K : Type*} {k : ℕ} (hk : 3 ≤ k) (C : TopEdgeLabeling V K)
    (f : Copy (cycleGraph k) (⊤ : SimpleGraph V)) (hf : C.IsRainbowGraphCopy f)
    {a b : ℤ} (hne : a ≠ b) (h1 : -(k : ℤ) < a - b) (h2 : a - b < (k : ℤ)) :
    cycEdgeColor hk C f a ≠ cycEdgeColor hk C f b :=
  (cycEdgeColorFin_injective hk C f hf).ne (cycIdx_ne (by omega) hne h1 h2)

lemma cyc_vne {V : Type*} {k : ℕ} (hk : 1 ≤ k) (f : Copy (cycleGraph k) (⊤ : SimpleGraph V))
    {p q : ℤ} (hpq : p ≠ q := by omega) (h1 : -(k : ℤ) < p - q := by omega)
    (h2 : p - q < (k : ℤ) := by omega) : f (cycIdx hk p) ≠ f (cycIdx hk q) :=
  f.injective.ne (cycIdx_ne hk hpq h1 h2)

lemma cyc_cne {V K : Type*} {k : ℕ} (hk : 3 ≤ k) (C : TopEdgeLabeling V K)
    (f : Copy (cycleGraph k) (⊤ : SimpleGraph V)) (hf : C.IsRainbowGraphCopy f) {p q : ℤ}
    (hpq : p ≠ q := by omega) (h1 : -(k : ℤ) < p - q := by omega)
    (h2 : p - q < (k : ℤ) := by omega) : cycEdgeColor hk C f p ≠ cycEdgeColor hk C f q :=
  cycEdgeColor_ne hk C f hf hpq h1 h2

lemma cyc_out_ne {V : Type*} {k : ℕ} (hk : 1 ≤ k)
    (f : Copy (cycleGraph k) (⊤ : SimpleGraph V)) (p : ℤ) {y : V}
    (hy : y ∉ Set.range f) : f (cycIdx hk p) ≠ y := fun h ↦ hy ⟨cycIdx hk p, h⟩

/-- Set of colors occurring on chords and edges between vertices of a cycle copy `f`. -/
def cycleChordColors {V K : Type*} {k : ℕ} (C : TopEdgeLabeling V K)
    (f : Copy (cycleGraph k) (⊤ : SimpleGraph V)) : Set K :=
  {c : K | ∃ (a b : Fin k) (hab : f a ≠ f b), C.get (f a) (f b) hab = c}

lemma mem_cycleChordColors_iff {V K : Type*} {k : ℕ} (C : TopEdgeLabeling V K)
    (f : Copy (cycleGraph k) (⊤ : SimpleGraph V)) {c : K} :
    c ∈ cycleChordColors C f ↔ ∃ (a b : Fin k) (hab : f a ≠ f b), C.get (f a) (f b) hab = c :=
  Iff.rfl

lemma cycEdgeColorFin_mem_cycleChordColors {V K : Type*} {k : ℕ} (hk : 3 ≤ k)
    (C : TopEdgeLabeling V K) (f : Copy (cycleGraph k) (⊤ : SimpleGraph V)) (i : Fin k) :
    cycEdgeColorFin hk C f i ∈ cycleChordColors C f :=
  ⟨i, cycNext i, f.injective.ne (cycNext_ne (by omega) i).symm, rfl⟩

lemma cycEdgeColor_mem_cycleChordColors {V K : Type*} {k : ℕ} (hk : 3 ≤ k)
    (C : TopEdgeLabeling V K) (f : Copy (cycleGraph k) (⊤ : SimpleGraph V)) (n : ℤ) :
    cycEdgeColor hk C f n ∈ cycleChordColors C f :=
  cycEdgeColorFin_mem_cycleChordColors hk C f (cycIdx (by omega) n)

lemma finite_and_ncard_cycleChordColors {V K : Type*} {k : ℕ} (C : TopEdgeLabeling V K)
    (f : Copy (cycleGraph k) (⊤ : SimpleGraph V)) :
    (cycleChordColors C f).Finite ∧ (cycleChordColors C f).ncard ≤ k * (k - 1) / 2 := by
  classical
  let g : (⊤ : SimpleGraph (Fin k)) →g (⊤ : SimpleGraph V) := ⟨f, fun hij ↦ f.injective.ne hij⟩
  have heq : cycleChordColors C f = (EdgeLabeling.pullback C g) '' Set.univ := by
    ext c
    refine ⟨fun ⟨a, b, hab, hc⟩ ↦ ⟨⟨s(a, b), fun h ↦ hab (congrArg f h)⟩, Set.mem_univ _, hc⟩,
      fun ⟨⟨s, hs⟩, _, hc⟩ ↦ ?_⟩
    induction s using Sym2.ind with | _ a b => exact ⟨a, b, f.injective.ne hs, hc⟩
  rw [heq]; refine ⟨Set.finite_univ.image _, ?_⟩
  calc ((EdgeLabeling.pullback C g) '' Set.univ).ncard
      ≤ (Set.univ : Set (⊤ : SimpleGraph (Fin k)).edgeSet).ncard :=
        Set.ncard_image_le Set.finite_univ
    _ = (⊤ : SimpleGraph (Fin k)).edgeFinset.card := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, (⊤ : SimpleGraph (Fin k)).card_edgeSet]
    _ = k * (k - 1) / 2 := by
        rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin,
          Nat.choose_two_right]

lemma cycleBadColors_spec {V K : Type*} [Finite V] {k r : ℕ} (C : TopEdgeLabeling V K)
    (f : Copy (cycleGraph k) (⊤ : SimpleGraph V))
    (hhigh_le : ∀ i : Fin k,
      ({c : K | c ∉ cycleChordColors C f ∧
        ∃ (y : V) (_ : y ∉ Set.range f) (hiy : f i ≠ y), C.get (f i) y hiy = c}).ncard ≤ r) :
    (cycleChordColors C f ∪ ⋃ i : Fin k,
      {c : K | c ∉ cycleChordColors C f ∧
        ∃ (y : V) (_ : y ∉ Set.range f) (hiy : f i ≠ y), C.get (f i) y hiy = c}).Finite ∧
    (cycleChordColors C f ∪ ⋃ i : Fin k,
      {c : K | c ∉ cycleChordColors C f ∧
        ∃ (y : V) (_ : y ∉ Set.range f) (hiy : f i ≠ y), C.get (f i) y hiy = c}).ncard ≤
      k * (k - 1) / 2 + r * k ∧
    ∀ {u v : V} (huv : u ≠ v), (u ∈ Set.range f ∨ v ∈ Set.range f) → C.get u v huv ∈
      cycleChordColors C f ∪ ⋃ i : Fin k,
        {c : K | c ∉ cycleChordColors C f ∧
          ∃ (y : V) (_ : y ∉ Set.range f) (hiy : f i ≠ y), C.get (f i) y hiy = c} := by
  classical
  let low := cycleChordColors C f
  let high : Fin k → Set K := fun i ↦
    {c : K | c ∉ low ∧ ∃ (y : V) (_ : y ∉ Set.range f) (hiy : f i ≠ y), C.get (f i) y hiy = c}
  have ⟨hlow_fin, hlow_card⟩ := finite_and_ncard_cycleChordColors C f
  have hhigh_fin : ∀ i : Fin k, (high i).Finite := fun i ↦
    C.finite_usedColors.subset fun c ⟨_, y, _, hiy, hc⟩ ↦ ⟨⟨s(f i, y), hiy⟩, hc⟩
  refine ⟨hlow_fin.union (Set.finite_iUnion hhigh_fin), ?_, ?_⟩
  · let highFinset : Finset K := Finset.univ.biUnion fun i ↦ (hhigh_fin i).toFinset
    have hu_le : (⋃ i : Fin k, high i).ncard ≤ r * k := by
      have hu_eq : (⋃ i : Fin k, high i) = (highFinset : Set K) := by ext c; simp [highFinset]
      rw [hu_eq, Set.ncard_coe_finset]
      calc highFinset.card
          ≤ ∑ i ∈ (Finset.univ : Finset (Fin k)), (hhigh_fin i).toFinset.card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ (Finset.univ : Finset (Fin k)), r := Finset.sum_le_sum fun i _ ↦ by
            rw [← Set.ncard_eq_toFinset_card _ (hhigh_fin i)]; exact hhigh_le i
        _ = r * k := by simp [Nat.mul_comm]
    exact (Set.ncard_union_le low _).trans (Nat.add_le_add hlow_card hu_le)
  · intro u v huv hor
    have step : ∀ {x y : V} (hxy : x ≠ y), x ∈ Set.range f →
        C.get x y hxy ∈ low ∪ ⋃ i : Fin k, high i := by
      rintro x y hxy ⟨i, rfl⟩
      by_cases hy : y ∈ Set.range f
      · obtain ⟨j, rfl⟩ := hy; exact Or.inl ⟨i, j, hxy, rfl⟩
      · by_cases hl : C.get (f i) y hxy ∈ low
        · exact Or.inl hl
        · exact Or.inr (Set.mem_iUnion.mpr ⟨i, hl, y, hy, hxy, rfl⟩)
    exact hor.elim (step huv) fun hv ↦ (topGet_comm C huv huv.symm) ▸ step huv.symm hv

lemma isRainbowCopy_of_five_edges {W V K : Type*} {H : SimpleGraph W}
    (C : TopEdgeLabeling V K) (g : Copy H (⊤ : SimpleGraph V))
    {s₁ s₂ s₃ s₄ s₅ : Sym2 W} {c₁ c₂ c₃ c₄ c₅ : K}
    (hval : ∀ e : H.edgeSet, (e.1 = s₁ ∧ EdgeLabeling.pullback C g.toHom e = c₁) ∨
      (e.1 = s₂ ∧ EdgeLabeling.pullback C g.toHom e = c₂) ∨
      (e.1 = s₃ ∧ EdgeLabeling.pullback C g.toHom e = c₃) ∨
      (e.1 = s₄ ∧ EdgeLabeling.pullback C g.toHom e = c₄) ∨
      (e.1 = s₅ ∧ EdgeLabeling.pullback C g.toHom e = c₅))
    (hne12 : c₁ ≠ c₂) (hne13 : c₁ ≠ c₃) (hne14 : c₁ ≠ c₄) (hne15 : c₁ ≠ c₅)
    (hne23 : c₂ ≠ c₃) (hne24 : c₂ ≠ c₄) (hne25 : c₂ ≠ c₅)
    (hne34 : c₃ ≠ c₄) (hne35 : c₃ ≠ c₅) (hne45 : c₄ ≠ c₅) : C.IsRainbowGraphCopy g := by
  intro e₁ e₂ heq
  rcases hval e₁ with ⟨hs₁, hd₁⟩ | ⟨hs₁, hd₁⟩ | ⟨hs₁, hd₁⟩ | ⟨hs₁, hd₁⟩ | ⟨hs₁, hd₁⟩ <;>
    rcases hval e₂ with ⟨hs₂, hd₂⟩ | ⟨hs₂, hd₂⟩ | ⟨hs₂, hd₂⟩ | ⟨hs₂, hd₂⟩ | ⟨hs₂, hd₂⟩ <;>
    rw [hd₁, hd₂] at heq
  all_goals
    first
    | exact Subtype.ext (hs₁.trans hs₂.symm)
    | exact absurd heq hne12 | exact absurd heq hne12.symm | exact absurd heq hne13
    | exact absurd heq hne13.symm | exact absurd heq hne14 | exact absurd heq hne14.symm
    | exact absurd heq hne15 | exact absurd heq hne15.symm | exact absurd heq hne23
    | exact absurd heq hne23.symm | exact absurd heq hne24 | exact absurd heq hne24.symm
    | exact absurd heq hne25 | exact absurd heq hne25.symm | exact absurd heq hne34
    | exact absurd heq hne34.symm | exact absurd heq hne35 | exact absurd heq hne35.symm
    | exact absurd heq hne45 | exact absurd heq hne45.symm

/-- Canonical `Fin 6` vertex indexing of `spiderGraph 2 2 1`: `0` is center `none`, `1, 2` are leg
`0`, `3, 4` are leg `1`, and `5` is leg `2`. -/
def s221Vert : Fin 6 → Option (Σ i : Fin 3, Fin (![2, 2, 1] i))
  | 0 => none
  | 1 => some ⟨0, ⟨0, by decide⟩⟩
  | 2 => some ⟨0, ⟨1, by decide⟩⟩
  | 3 => some ⟨1, ⟨0, by decide⟩⟩
  | 4 => some ⟨1, ⟨1, by decide⟩⟩
  | 5 => some ⟨2, ⟨0, by decide⟩⟩

/-- Definitional table for `s221Vert`. -/
lemma s221Vert_def :
    s221Vert = ![none, some ⟨0, ⟨0, by decide⟩⟩, some ⟨0, ⟨1, by decide⟩⟩,
      some ⟨1, ⟨0, by decide⟩⟩, some ⟨1, ⟨1, by decide⟩⟩, some ⟨2, ⟨0, by decide⟩⟩] := by
  funext k; fin_cases k <;> rfl

@[simp] lemma s221Vert_zero : s221Vert 0 = none := by rfl
@[simp] lemma s221Vert_one : s221Vert 1 = some ⟨0, ⟨0, by decide⟩⟩ := by rfl
@[simp] lemma s221Vert_two : s221Vert 2 = some ⟨0, ⟨1, by decide⟩⟩ := by rfl
@[simp] lemma s221Vert_three : s221Vert 3 = some ⟨1, ⟨0, by decide⟩⟩ := by rfl
@[simp] lemma s221Vert_four : s221Vert 4 = some ⟨1, ⟨1, by decide⟩⟩ := by rfl
@[simp] lemma s221Vert_five : s221Vert 5 = some ⟨2, ⟨0, by decide⟩⟩ := by rfl

/-- Canonical bijection between the vertices of `spiderGraph 2 2 1` and `Fin 6`. -/
def s221EquivFin6 : Option (Σ i : Fin 3, Fin (![2, 2, 1] i)) ≃ Fin 6 where
  toFun
    | none => 0
    | some ⟨i, j⟩ =>
      if i.val = 0 then (if j.val = 0 then 1 else 2)
      else if i.val = 1 then (if j.val = 0 then 3 else 4)
      else 5
  invFun := s221Vert
  left_inv x := by
    rcases x with _ | ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    · rfl
    · have hlen : ∀ k : Fin 3,
          ![2, 2, 1] k = if k.val = 0 then 2 else if k.val = 1 then 2 else 1 := fun k ↦ by
        fin_cases k <;> rfl
      rw [hlen ⟨i, hi⟩] at hj
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> dsimp at hj
      · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> rfl
      · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> rfl
      · rcases (by omega : j = 0) with rfl; rfl
  right_inv i := by fin_cases i <;> rfl

@[simp] lemma s221EquivFin6_symm_apply (k : Fin 6) : s221EquivFin6.symm k = s221Vert k := by rfl
@[simp] lemma s221EquivFin6_s221Vert (k : Fin 6) : s221EquivFin6 (s221Vert k) = k :=
  s221EquivFin6.right_inv k
@[simp] lemma s221Vert_s221EquivFin6 (x : Option (Σ i : Fin 3, Fin (![2, 2, 1] i))) :
    s221Vert (s221EquivFin6 x) = x := s221EquivFin6.left_inv x
@[simp] lemma s221EquivFin6_apply_none : s221EquivFin6 none = 0 := by rfl

lemma s221EquivFin6_apply_some (i : Fin 3) (j : Fin (![2, 2, 1] i)) :
    s221EquivFin6 (some ⟨i, j⟩) =
      if i.val = 0 then (if j.val = 0 then 1 else 2)
      else if i.val = 1 then (if j.val = 0 then 3 else 4)
      else 5 := by rfl

@[simp] lemma s221Vert_inj {i j : Fin 6} : s221Vert i = s221Vert j ↔ i = j :=
  s221EquivFin6.symm.injective.eq_iff

lemma s221Vert_injective : Function.Injective s221Vert := s221EquivFin6.symm.injective
lemma s221Vert_surjective : Function.Surjective s221Vert := s221EquivFin6.symm.surjective
lemma s221Vert_ne {i j : Fin 6} (hij : i ≠ j) : s221Vert i ≠ s221Vert j :=
  s221Vert_injective.ne hij

lemma s221Vert_adj_iff (i j : Fin 6) :
    (spiderGraph 2 2 1).Adj (s221Vert i) (s221Vert j) ↔
      s(i, j) = s(0, 1) ∨ s(i, j) = s(1, 2) ∨ s(i, j) = s(0, 3) ∨
      s(i, j) = s(3, 4) ∨ s(i, j) = s(0, 5) := by
  fin_cases i <;> fin_cases j <;> decide

lemma s221Vert_adj_01 : (spiderGraph 2 2 1).Adj (s221Vert 0) (s221Vert 1) := by decide
lemma s221Vert_adj_12 : (spiderGraph 2 2 1).Adj (s221Vert 1) (s221Vert 2) := by decide
lemma s221Vert_adj_03 : (spiderGraph 2 2 1).Adj (s221Vert 0) (s221Vert 3) := by decide
lemma s221Vert_adj_34 : (spiderGraph 2 2 1).Adj (s221Vert 3) (s221Vert 4) := by decide
lemma s221Vert_adj_05 : (spiderGraph 2 2 1).Adj (s221Vert 0) (s221Vert 5) := by decide

/-- Canonical `Fin 6` vertex indexing of `spiderGraph 3 1 1`: `0` is center `none`, `1, 2, 3` are
leg `0`, `4` is leg `1`, and `5` is leg `2`. -/
def s311Vert : Fin 6 → Option (Σ i : Fin 3, Fin (![3, 1, 1] i))
  | 0 => none
  | 1 => some ⟨0, ⟨0, by decide⟩⟩
  | 2 => some ⟨0, ⟨1, by decide⟩⟩
  | 3 => some ⟨0, ⟨2, by decide⟩⟩
  | 4 => some ⟨1, ⟨0, by decide⟩⟩
  | 5 => some ⟨2, ⟨0, by decide⟩⟩

/-- Definitional table for `s311Vert`. -/
lemma s311Vert_def :
    s311Vert = ![none, some ⟨0, ⟨0, by decide⟩⟩, some ⟨0, ⟨1, by decide⟩⟩,
      some ⟨0, ⟨2, by decide⟩⟩, some ⟨1, ⟨0, by decide⟩⟩, some ⟨2, ⟨0, by decide⟩⟩] := by
  funext k; fin_cases k <;> rfl

@[simp] lemma s311Vert_zero : s311Vert 0 = none := by rfl
@[simp] lemma s311Vert_one : s311Vert 1 = some ⟨0, ⟨0, by decide⟩⟩ := by rfl
@[simp] lemma s311Vert_two : s311Vert 2 = some ⟨0, ⟨1, by decide⟩⟩ := by rfl
@[simp] lemma s311Vert_three : s311Vert 3 = some ⟨0, ⟨2, by decide⟩⟩ := by rfl
@[simp] lemma s311Vert_four : s311Vert 4 = some ⟨1, ⟨0, by decide⟩⟩ := by rfl
@[simp] lemma s311Vert_five : s311Vert 5 = some ⟨2, ⟨0, by decide⟩⟩ := by rfl

/-- Canonical bijection between the vertices of `spiderGraph 3 1 1` and `Fin 6`. -/
def s311EquivFin6 : Option (Σ i : Fin 3, Fin (![3, 1, 1] i)) ≃ Fin 6 where
  toFun
    | none => 0
    | some ⟨i, j⟩ =>
      if i.val = 0 then (if j.val = 0 then 1 else if j.val = 1 then 2 else 3)
      else if i.val = 1 then 4
      else 5
  invFun := s311Vert
  left_inv x := by
    rcases x with _ | ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    · rfl
    · have hlen : ∀ k : Fin 3,
          ![3, 1, 1] k = if k.val = 0 then 3 else if k.val = 1 then 1 else 1 := fun k ↦ by
        fin_cases k <;> rfl
      rw [hlen ⟨i, hi⟩] at hj
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> dsimp at hj
      · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> rfl
      · rcases (by omega : j = 0) with rfl; rfl
      · rcases (by omega : j = 0) with rfl; rfl
  right_inv i := by fin_cases i <;> rfl

@[simp] lemma s311EquivFin6_symm_apply (k : Fin 6) : s311EquivFin6.symm k = s311Vert k := by rfl
@[simp] lemma s311EquivFin6_s311Vert (k : Fin 6) : s311EquivFin6 (s311Vert k) = k :=
  s311EquivFin6.right_inv k
@[simp] lemma s311Vert_s311EquivFin6 (x : Option (Σ i : Fin 3, Fin (![3, 1, 1] i))) :
    s311Vert (s311EquivFin6 x) = x := s311EquivFin6.left_inv x
@[simp] lemma s311EquivFin6_apply_none : s311EquivFin6 none = 0 := by rfl

lemma s311EquivFin6_apply_some (i : Fin 3) (j : Fin (![3, 1, 1] i)) :
    s311EquivFin6 (some ⟨i, j⟩) =
      if i.val = 0 then (if j.val = 0 then 1 else if j.val = 1 then 2 else 3)
      else if i.val = 1 then 4
      else 5 := by rfl

@[simp] lemma s311Vert_inj {i j : Fin 6} : s311Vert i = s311Vert j ↔ i = j :=
  s311EquivFin6.symm.injective.eq_iff

lemma s311Vert_injective : Function.Injective s311Vert := s311EquivFin6.symm.injective
lemma s311Vert_surjective : Function.Surjective s311Vert := s311EquivFin6.symm.surjective
lemma s311Vert_ne {i j : Fin 6} (hij : i ≠ j) : s311Vert i ≠ s311Vert j :=
  s311Vert_injective.ne hij

lemma s311Vert_adj_iff (i j : Fin 6) :
    (spiderGraph 3 1 1).Adj (s311Vert i) (s311Vert j) ↔
      s(i, j) = s(0, 1) ∨ s(i, j) = s(1, 2) ∨ s(i, j) = s(2, 3) ∨
      s(i, j) = s(0, 4) ∨ s(i, j) = s(0, 5) := by
  fin_cases i <;> fin_cases j <;> decide

lemma s311Vert_adj_01 : (spiderGraph 3 1 1).Adj (s311Vert 0) (s311Vert 1) := by decide
lemma s311Vert_adj_12 : (spiderGraph 3 1 1).Adj (s311Vert 1) (s311Vert 2) := by decide
lemma s311Vert_adj_23 : (spiderGraph 3 1 1).Adj (s311Vert 2) (s311Vert 3) := by decide
lemma s311Vert_adj_04 : (spiderGraph 3 1 1).Adj (s311Vert 0) (s311Vert 4) := by decide
lemma s311Vert_adj_05 : (spiderGraph 3 1 1).Adj (s311Vert 0) (s311Vert 5) := by decide

private lemma false_of_spider221 {V K : Type*} (C : TopEdgeLabeling V K)
    (hfree : C.IsRainbowFree (spiderGraph 2 2 1)) {v₀ v₁ v₂ v₃ v₄ v₅ : V} {c₁ c₂ c₃ c₄ c₅ : K}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄) (h05 : v₀ ≠ v₅)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅) (h23 : v₂ ≠ v₃)
    (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅) (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h45 : v₄ ≠ v₅)
    (hc1 : C.get v₀ v₁ h01 = c₁) (hc2 : C.get v₁ v₂ h12 = c₂) (hc3 : C.get v₀ v₃ h03 = c₃)
    (hc4 : C.get v₃ v₄ h34 = c₄) (hc5 : C.get v₀ v₅ h05 = c₅)
    (hne12 : c₁ ≠ c₂) (hne13 : c₁ ≠ c₃) (hne14 : c₁ ≠ c₄) (hne15 : c₁ ≠ c₅) (hne23 : c₂ ≠ c₃)
    (hne24 : c₂ ≠ c₄) (hne25 : c₂ ≠ c₅) (hne34 : c₃ ≠ c₄) (hne35 : c₃ ≠ c₅) (hne45 : c₄ ≠ c₅) :
    False := by
  let g := copySpider221 (G := (⊤ : SimpleGraph V))
    h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 h01 h12 h03 h34 h05
  have hg0 : g (s221Vert 0) = v₀ := by simp only [g, s221Vert_zero, copySpider221_none]
  have hg1 : g (s221Vert 1) = v₁ := by simp only [g, s221Vert_one, copySpider221_leg0_0]
  have hg2 : g (s221Vert 2) = v₂ := by simp only [g, s221Vert_two, copySpider221_leg0_1]
  have hg3 : g (s221Vert 3) = v₃ := by simp only [g, s221Vert_three, copySpider221_leg1_0]
  have hg4 : g (s221Vert 4) = v₄ := by simp only [g, s221Vert_four, copySpider221_leg1_1]
  have hg5 : g (s221Vert 5) = v₅ := by simp only [g, s221Vert_five, copySpider221_leg2_0]
  refine hfree g (isRainbowCopy_of_five_edges C g
    (s₁ := s(s221Vert 0, s221Vert 1)) (s₂ := s(s221Vert 1, s221Vert 2))
    (s₃ := s(s221Vert 0, s221Vert 3)) (s₄ := s(s221Vert 3, s221Vert 4))
    (s₅ := s(s221Vert 0, s221Vert 5)) ?_
    hne12 hne13 hne14 hne15 hne23 hne24 hne25 hne34 hne35 hne45)
  rintro ⟨s, hs⟩; induction s using Sym2.ind with | _ x y =>
  obtain ⟨i, rfl⟩ := s221Vert_surjective x
  obtain ⟨j, rfl⟩ := s221Vert_surjective y
  change (spiderGraph 2 2 1).Adj (s221Vert i) (s221Vert j) at hs
  change _ ∧ C.get (g (s221Vert i)) (g (s221Vert j)) (g.toHom.map_adj hs) = _ ∨ _
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd hs (by decide)
    | exact Or.inl ⟨rfl, topGet_eq C _ h01 hg0 hg1 hc1⟩
    | exact Or.inl ⟨Sym2.eq_swap, topGet_swap_eq C _ h01 hg1 hg0 hc1⟩
    | exact Or.inr (Or.inl ⟨rfl, topGet_eq C _ h12 hg1 hg2 hc2⟩)
    | exact Or.inr (Or.inl ⟨Sym2.eq_swap, topGet_swap_eq C _ h12 hg2 hg1 hc2⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨rfl, topGet_eq C _ h03 hg0 hg3 hc3⟩))
    | exact Or.inr (Or.inr (Or.inl ⟨Sym2.eq_swap, topGet_swap_eq C _ h03 hg3 hg0 hc3⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, topGet_eq C _ h34 hg3 hg4 hc4⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Sym2.eq_swap, topGet_swap_eq C _ h34 hg4 hg3 hc4⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, topGet_eq C _ h05 hg0 hg5 hc5⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Sym2.eq_swap, topGet_swap_eq C _ h05 hg5 hg0 hc5⟩)))

lemma false_of_spider311 {V K : Type*} (C : TopEdgeLabeling V K)
    (hfree : C.IsRainbowFree (spiderGraph 3 1 1)) {v₀ v₁ v₂ v₃ v₄ v₅ : V} {c₁ c₂ c₃ c₄ c₅ : K}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄) (h05 : v₀ ≠ v₅)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅) (h23 : v₂ ≠ v₃)
    (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅) (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h45 : v₄ ≠ v₅)
    (hc1 : C.get v₀ v₁ h01 = c₁) (hc2 : C.get v₁ v₂ h12 = c₂) (hc3 : C.get v₂ v₃ h23 = c₃)
    (hc4 : C.get v₀ v₄ h04 = c₄) (hc5 : C.get v₀ v₅ h05 = c₅)
    (hne12 : c₁ ≠ c₂) (hne13 : c₁ ≠ c₃) (hne14 : c₁ ≠ c₄) (hne15 : c₁ ≠ c₅) (hne23 : c₂ ≠ c₃)
    (hne24 : c₂ ≠ c₄) (hne25 : c₂ ≠ c₅) (hne34 : c₃ ≠ c₄) (hne35 : c₃ ≠ c₅) (hne45 : c₄ ≠ c₅) :
    False := by
  let g := copySpider311 (G := (⊤ : SimpleGraph V))
    h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 h01 h12 h23 h04 h05
  have hg0 : g (s311Vert 0) = v₀ := by simp only [g, s311Vert_zero, copySpider311_none]
  have hg1 : g (s311Vert 1) = v₁ := by simp only [g, s311Vert_one, copySpider311_leg0_0]
  have hg2 : g (s311Vert 2) = v₂ := by simp only [g, s311Vert_two, copySpider311_leg0_1]
  have hg3 : g (s311Vert 3) = v₃ := by simp only [g, s311Vert_three, copySpider311_leg0_2]
  have hg4 : g (s311Vert 4) = v₄ := by simp only [g, s311Vert_four, copySpider311_leg1_0]
  have hg5 : g (s311Vert 5) = v₅ := by simp only [g, s311Vert_five, copySpider311_leg2_0]
  refine hfree g (isRainbowCopy_of_five_edges C g
    (s₁ := s(s311Vert 0, s311Vert 1)) (s₂ := s(s311Vert 1, s311Vert 2))
    (s₃ := s(s311Vert 2, s311Vert 3)) (s₄ := s(s311Vert 0, s311Vert 4))
    (s₅ := s(s311Vert 0, s311Vert 5)) ?_
    hne12 hne13 hne14 hne15 hne23 hne24 hne25 hne34 hne35 hne45)
  rintro ⟨s, hs⟩; induction s using Sym2.ind with | _ x y =>
  obtain ⟨i, rfl⟩ := s311Vert_surjective x
  obtain ⟨j, rfl⟩ := s311Vert_surjective y
  change (spiderGraph 3 1 1).Adj (s311Vert i) (s311Vert j) at hs
  change _ ∧ C.get (g (s311Vert i)) (g (s311Vert j)) (g.toHom.map_adj hs) = _ ∨ _
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd hs (by decide)
    | exact Or.inl ⟨rfl, topGet_eq C _ h01 hg0 hg1 hc1⟩
    | exact Or.inl ⟨Sym2.eq_swap, topGet_swap_eq C _ h01 hg1 hg0 hc1⟩
    | exact Or.inr (Or.inl ⟨rfl, topGet_eq C _ h12 hg1 hg2 hc2⟩)
    | exact Or.inr (Or.inl ⟨Sym2.eq_swap, topGet_swap_eq C _ h12 hg2 hg1 hc2⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨rfl, topGet_eq C _ h23 hg2 hg3 hc3⟩))
    | exact Or.inr (Or.inr (Or.inl ⟨Sym2.eq_swap, topGet_swap_eq C _ h23 hg3 hg2 hc3⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, topGet_eq C _ h04 hg0 hg4 hc4⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Sym2.eq_swap, topGet_swap_eq C _ h04 hg4 hg0 hc4⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, topGet_eq C _ h05 hg0 hg5 hc5⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Sym2.eq_swap, topGet_swap_eq C _ h05 hg5 hg0 hc5⟩)))

/-! ### 2. $S_{2,2,1}$ and $P_5$ Versus Cycles -/

/-- The spider $S_{2,2,1}$ precedes every cycle $C_k$ of length $k \ge 4$ in the
rainbow-forbidden preorder. -/
theorem rainbowPreorder_spider221_cycleGraph {k : ℕ} (hk : 4 ≤ k) :
    RainbowPreorder (spiderGraph 2 2 1) (cycleGraph k) := by
  refine ⟨k * (k - 1) / 2 + 2 * k + 4, by omega, fun V _ C hcnt hfree f hf ↦ ?_⟩
  classical
  let U : Set V := Set.range f; let low : Set ℕ := cycleChordColors C f
  have hk3 : 3 ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  let vne {p q : ℤ} (hpq : p ≠ q := by omega) (h1 : -(k : ℤ) < p - q := by omega)
      (h2 : p - q < (k : ℤ) := by omega) := cyc_vne hk1 f hpq h1 h2
  let cne {p q : ℤ} (hpq : p ≠ q := by omega) (h1 : -(k : ℤ) < p - q := by omega)
      (h2 : p - q < (k : ℤ) := by omega) := cyc_cne hk3 C f hf hpq h1 h2
  let out (p : ℤ) {y : V} (hy : y ∉ U) := cyc_out_ne hk1 f p hy
  let fwd (a b : ℤ) hne (hab : b = a + 1 := by omega) :=
    cycEdgeColor_get_fwd hk3 C f a b hne hab
  let bwd (a b : ℤ) hne (hab : a = b + 1 := by omega) :=
    cycEdgeColor_get_bwd hk3 C f a b hne hab
  let high : Fin k → Set ℕ := fun i ↦
    {c : ℕ | c ∉ low ∧ ∃ (y : V) (_ : y ∉ U) (hiy : f i ≠ y), C.get (f i) y hiy = c}
  have hhigh_fin : ∀ i : Fin k, (high i).Finite := fun i ↦
    C.finite_usedColors.subset fun c ⟨_, y, _, hiy, hc⟩ ↦ ⟨⟨s(f i, y), hiy⟩, hc⟩
  have hhigh_le : ∀ i : Fin k, (high i).ncard ≤ 2 := fun i ↦ by
    by_contra hgt
    have h2lt : 2 < (hhigh_fin i).toFinset.card := by
      rw [← Set.ncard_eq_toFinset_card _ (hhigh_fin i)]; omega
    obtain ⟨a₁, ha₁_m, a₂, ha₂_m, a₃, ha₃_m, ha12, ha13, ha23⟩ := Finset.two_lt_card.mp h2lt
    rw [Set.Finite.mem_toFinset] at ha₁_m ha₂_m ha₃_m
    rcases ha₁_m with ⟨ha₁_low, y₁, hy₁U, _, hy₁c⟩
    rcases ha₂_m with ⟨ha₂_low, y₂, hy₂U, _, hy₂c⟩
    rcases ha₃_m with ⟨ha₃_low, y₃, hy₃U, _, hy₃c⟩
    have hy12 : y₁ ≠ y₂ := fun h ↦ ha12 (by subst h; exact hy₁c.symm.trans hy₂c)
    have hy13 : y₁ ≠ y₃ := fun h ↦ ha13 (by subst h; exact hy₁c.symm.trans hy₃c)
    have hy23 : y₂ ≠ y₃ := fun h ↦ ha23 (by subst h; exact hy₂c.symm.trans hy₃c)
    let n : ℤ := i.val; have hxn : cycIdx hk1 n = i := cycIdx_coe hk1 i
    have hc_y1 : C.get (f (cycIdx hk1 n)) y₁ (out n hy₁U) = a₁ :=
      (topGet_congr C _ _ (congrArg f hxn) rfl).trans hy₁c
    have hc_y2 : C.get (f (cycIdx hk1 n)) y₂ (out n hy₂U) = a₂ :=
      (topGet_congr C _ _ (congrArg f hxn) rfl).trans hy₂c
    have hc_y3 : C.get (f (cycIdx hk1 n)) y₃ (out n hy₃U) = a₃ :=
      (topGet_congr C _ _ (congrArg f hxn) rfl).trans hy₃c
    let c12 := C.get y₁ y₂ hy12
    have hm : ∀ p : ℤ, cycEdgeColor hk3 C f p ∈ low := cycEdgeColor_mem_cycleChordColors hk3 C f
    have hor1 : c12 = a₁ ∨ c12 = cycEdgeColor hk3 C f n ∨
        c12 = cycEdgeColor hk3 C f (n + 1) ∨ c12 = cycEdgeColor hk3 C f (n - 1) := by
      by_contra h; push Not at h
      exact false_of_spider221 C hfree (out n hy₁U) (out n hy₂U) vne vne vne
        hy12 (out _ hy₁U).symm (out _ hy₁U).symm (out _ hy₁U).symm (out _ hy₂U).symm
        (out _ hy₂U).symm (out _ hy₂U).symm vne vne vne
        hc_y1 rfl (fwd n (n + 1) _) (fwd (n + 1) (n + 2) _) (bwd n (n - 1) _)
        h.1.symm (ne_of_mem_of_not_mem (hm n) ha₁_low).symm
        (ne_of_mem_of_not_mem (hm (n + 1)) ha₁_low).symm
        (ne_of_mem_of_not_mem (hm (n - 1)) ha₁_low).symm h.2.1 h.2.2.1 h.2.2.2 cne cne cne
    have hor2 : c12 = a₂ ∨ c12 = cycEdgeColor hk3 C f (n - 1) ∨
        c12 = cycEdgeColor hk3 C f (n - 2) ∨ c12 = a₃ := by
      by_contra h; push Not at h
      exact false_of_spider221 C hfree (out n hy₂U) (out n hy₁U) vne vne (out n hy₃U)
        hy12.symm (out _ hy₂U).symm (out _ hy₂U).symm hy23 (out _ hy₁U).symm (out _ hy₁U).symm
        hy13 vne (out _ hy₃U) (out _ hy₃U)
        hc_y2 (topGet_comm C hy12.symm hy12) (bwd n (n - 1) _) (bwd (n - 1) (n - 2) _) hc_y3
        h.1.symm (ne_of_mem_of_not_mem (hm (n - 1)) ha₂_low).symm
        (ne_of_mem_of_not_mem (hm (n - 2)) ha₂_low).symm ha23 h.2.1 h.2.2.1 h.2.2.2 cne
        (ne_of_mem_of_not_mem (hm (n - 1)) ha₃_low) (ne_of_mem_of_not_mem (hm (n - 2)) ha₃_low)
    have hc12_eq : c12 = cycEdgeColor hk3 C f (n - 1) := by
      rcases hor2 with h2 | h2 | h2 | h2 <;> rcases hor1 with h1 | h1 | h1 | h1 <;>
        first
        | exact h1
        | exact h2
        | exact absurd (h1.symm.trans h2) ha12
        | exact absurd (h1.symm.trans h2) ha13
        | exact absurd (h2.symm.trans h1) cne
        | exact absurd (by rw [← h2, h1]; exact hm _ : a₂ ∈ low) ha₂_low
        | exact absurd (by rw [← h1, h2]; exact hm _ : a₁ ∈ low) ha₁_low
        | exact absurd (by rw [← h2, h1]; exact hm _ : a₃ ∈ low) ha₃_low
    exact false_of_spider221 C hfree (out n hy₁U) (out n hy₂U) vne vne (out n hy₃U)
      hy12 (out _ hy₁U).symm (out _ hy₁U).symm hy13 (out _ hy₂U).symm (out _ hy₂U).symm hy23
      vne (out _ hy₃U) (out _ hy₃U)
      hc_y1 hc12_eq (fwd n (n + 1) _) (fwd (n + 1) (n + 2) _) hc_y3
      (ne_of_mem_of_not_mem (hm (n - 1)) ha₁_low).symm (ne_of_mem_of_not_mem (hm n) ha₁_low).symm
      (ne_of_mem_of_not_mem (hm (n + 1)) ha₁_low).symm ha13 cne cne
      (ne_of_mem_of_not_mem (hm (n - 1)) ha₃_low) cne
      (ne_of_mem_of_not_mem (hm n) ha₃_low) (ne_of_mem_of_not_mem (hm (n + 1)) ha₃_low)
  obtain ⟨hbad_fin, hbad_card, hU_bad⟩ := cycleBadColors_spec C f hhigh_le
  let bad : Set ℕ := low ∪ ⋃ i : Fin k, high i
  obtain ⟨z₁, z₂, z₃, z₄, hz12, hz13, hz14, hz23, hz24, hz34,
      hz₁U, hz₂U, hz₃U, hz₄U, hb12, hb13, hb23, hb₁_bad, hnot_b23_bad⟩ :=
    exists_rainbow_path4_outside_of_colorCount C U bad hbad_fin
      (le_trans (Nat.add_le_add_right hbad_card 4) hcnt) hU_bad
  have cmem_bad : ∀ p : ℤ, cycEdgeColor hk3 C f p ∈ bad :=
    fun p ↦ Or.inl (cycEdgeColor_mem_cycleChordColors hk3 C f p)
  have hxz2 : ∀ n : ℤ,
      C.get (f (cycIdx hk1 n)) z₂ (out n hz₂U) = cycEdgeColor hk3 C f (n - 1) ∨
      C.get (f (cycIdx hk1 n)) z₂ (out n hz₂U) = cycEdgeColor hk3 C f n := fun n ↦ by
    have hcxz_bad := hU_bad (out n hz₂U) (Or.inl ⟨cycIdx hk1 n, rfl⟩)
    by_contra hnot; push Not at hnot
    have hcxz_eq1 : C.get (f (cycIdx hk1 n)) z₂ (out n hz₂U) = cycEdgeColor hk3 C f (n + 1) := by
      by_contra hne1
      exact false_of_spider221 C hfree (out n hz₂U) (out n hz₁U) vne vne vne
        hz12.symm (out _ hz₂U).symm (out _ hz₂U).symm (out _ hz₂U).symm
        (out _ hz₁U).symm (out _ hz₁U).symm (out _ hz₁U).symm vne vne vne
        rfl (topGet_comm C hz12.symm hz12) (fwd n (n + 1) _) (fwd (n + 1) (n + 2) _)
        (bwd n (n - 1) _) (ne_of_mem_of_not_mem hcxz_bad hb₁_bad) hnot.2 hne1 hnot.1
        (ne_of_mem_of_not_mem (cmem_bad n) hb₁_bad).symm
        (ne_of_mem_of_not_mem (cmem_bad (n + 1)) hb₁_bad).symm
        (ne_of_mem_of_not_mem (cmem_bad (n - 1)) hb₁_bad).symm cne cne cne
    exact false_of_spider221 C hfree (out n hz₂U) (out n hz₁U) vne vne vne
      hz12.symm (out _ hz₂U).symm (out _ hz₂U).symm (out _ hz₂U).symm
      (out _ hz₁U).symm (out _ hz₁U).symm (out _ hz₁U).symm vne vne vne
      hcxz_eq1 (topGet_comm C hz12.symm hz12) (bwd n (n - 1) _) (bwd (n - 1) (n - 2) _)
      (fwd n (n + 1) _) (ne_of_mem_of_not_mem (cmem_bad (n + 1)) hb₁_bad) cne cne cne
      (ne_of_mem_of_not_mem (cmem_bad (n - 1)) hb₁_bad).symm
      (ne_of_mem_of_not_mem (cmem_bad (n - 2)) hb₁_bad).symm
      (ne_of_mem_of_not_mem (cmem_bad n) hb₁_bad).symm cne cne cne
  have hmeet : ∀ m : ℤ, C.get z₂ z₃ hz23 = cycEdgeColor hk3 C f (m - 1) ∨
      C.get z₂ z₃ hz23 = cycEdgeColor hk3 C f m ∨
      C.get z₃ z₄ hz34 = cycEdgeColor hk3 C f (m - 1) ∨
      C.get z₃ z₄ hz34 = cycEdgeColor hk3 C f m := fun m ↦ by
    by_contra hdisj; push Not at hdisj; rcases hxz2 m with hcm | hcm
    · exact false_of_spider221 C hfree hz23 hz24 (out m hz₂U).symm (out (m + 1) hz₂U).symm
        hz12.symm hz34 (out m hz₃U).symm (out (m + 1) hz₃U).symm hz13.symm (out m hz₄U).symm
        (out (m + 1) hz₄U).symm hz14.symm vne (out m hz₁U) (out (m + 1) hz₁U)
        rfl rfl ((topGet_comm C _ _).trans hcm) (fwd m (m + 1) _) (topGet_comm C hz12.symm hz12)
        hb23 hdisj.1 hdisj.2.1 hb12.symm hdisj.2.2.1 hdisj.2.2.2 hb13.symm cne
        (ne_of_mem_of_not_mem (cmem_bad (m - 1)) hb₁_bad)
        (ne_of_mem_of_not_mem (cmem_bad m) hb₁_bad)
    · exact false_of_spider221 C hfree hz23 hz24 (out m hz₂U).symm (out (m - 1) hz₂U).symm
        hz12.symm hz34 (out m hz₃U).symm (out (m - 1) hz₃U).symm hz13.symm (out m hz₄U).symm
        (out (m - 1) hz₄U).symm hz14.symm vne (out m hz₁U) (out (m - 1) hz₁U)
        rfl rfl ((topGet_comm C _ _).trans hcm) (bwd m (m - 1) _) (topGet_comm C hz12.symm hz12)
        hb23 hdisj.2.1 hdisj.1 hb12.symm hdisj.2.2.2 hdisj.2.2.1 hb13.symm cne
        (ne_of_mem_of_not_mem (cmem_bad m) hb₁_bad)
        (ne_of_mem_of_not_mem (cmem_bad (m - 1)) hb₁_bad)
  have hex : (∃ j : ℤ, C.get z₂ z₃ hz23 = cycEdgeColor hk3 C f j) ∨
      (∃ j : ℤ, C.get z₃ z₄ hz34 = cycEdgeColor hk3 C f j) := by
    rcases hmeet 1 with h | h | h | h
    · exact Or.inl ⟨0, h⟩
    · exact Or.inl ⟨1, h⟩
    · exact Or.inr ⟨0, h⟩
    · exact Or.inr ⟨1, h⟩
  rcases hex with ⟨j, hj⟩ | ⟨j, hj⟩
  · have hb₃_nbad : C.get z₃ z₄ hz34 ∉ bad := fun h ↦ hnot_b23_bad ⟨hj ▸ cmem_bad j, h⟩
    rcases hmeet (j + 2) with h | h | h | h <;>
      first
      | exact cne (by omega) (by omega) (by omega) (hj.symm.trans h)
      | exact hb₃_nbad (by rw [h]; exact cmem_bad _)
  · have hb₂_nbad : C.get z₂ z₃ hz23 ∉ bad := fun h ↦ hnot_b23_bad ⟨h, hj ▸ cmem_bad j⟩
    rcases hmeet (j + 2) with h | h | h | h <;>
      first
      | exact cne (by omega) (by omega) (by omega) (hj.symm.trans h)
      | exact hb₂_nbad (by rw [h]; exact cmem_bad _)

/-- The $5$-vertex path $P_5$ precedes the $4$-cycle $C_4$ in the rainbow-forbidden preorder. -/
theorem rainbowPreorder_pathGraph_five_cycleGraph_four :
    RainbowPreorder (pathGraph 5) (cycleGraph 4) :=
  (RainbowPreorder.of_isContained pathGraph_five_isContained_spider221).trans
    (rainbowPreorder_spider221_cycleGraph (by omega))

/-! ### 3. $S_{3,1,1}$ Versus Cycles -/

/-- Edge-color function on `Fin k ⊕ (Fin m × Bool)` placing a rainbow `C_k` on `Fin k`, a
matching on `Fin m × Bool`, and default color `1` elsewhere. -/
def cyclePlusMatchingSym2 {k : ℕ} (hk : 3 ≤ k) (m : ℕ) :
    Sym2 (Fin k ⊕ (Fin m × Bool)) → ℕ :=
  Sym2.lift ⟨fun u v ↦ match u, v with
    | .inl a, .inl b =>
        if b.val = (a.val + 1) % k then a.val + 1
        else if a.val = (b.val + 1) % k then b.val + 1 else 1
    | .inr p, .inr q => if p.1 = q.1 ∧ p.2 ≠ q.2 then k + 1 + p.1.val else 1
    | _, _ => 1, by
    intro u v; rcases u with a | p <;> rcases v with b | q
    · dsimp
      have hnotboth : ¬ (b.val = (a.val + 1) % k ∧ a.val = (b.val + 1) % k) := by
        rintro ⟨h1, h2⟩; by_cases ha : a.val + 1 < k <;> by_cases hb : b.val + 1 < k
        · rw [Nat.mod_eq_of_lt ha] at h1; rw [Nat.mod_eq_of_lt hb] at h2; omega
        · rw [Nat.mod_eq_of_lt ha] at h1; rw [show b.val + 1 = k by omega, Nat.mod_self] at h2
          omega
        · rw [show a.val + 1 = k by omega, Nat.mod_self] at h1; rw [Nat.mod_eq_of_lt hb] at h2
          omega
        · rw [show a.val + 1 = k by omega, Nat.mod_self] at h1
          rw [show b.val + 1 = k by omega, Nat.mod_self] at h2; omega
      split_ifs <;> first | rfl | exact (hnotboth ⟨‹_›, ‹_›⟩).elim
    · rfl
    · rfl
    · dsimp; by_cases hpq : p.1 = q.1
      · rw [hpq]; by_cases hb : p.2 = q.2 <;> simp [hb, eq_comm]
      · simp [hpq, Ne.symm hpq]⟩

lemma cyclePlusMatching_colorCount_and_cycle {k : ℕ} (hk : 3 ≤ k) (m : ℕ) :
    let C : TopEdgeLabeling (Fin k ⊕ (Fin m × Bool)) ℕ :=
      EdgeLabeling.ofSym2 ⊤ (cyclePlusMatchingSym2 hk m)
    k + m ≤ C.colorCount ∧ ¬ C.IsRainbowFree (cycleGraph k) := by
  intro C; refine ⟨?_, ?_⟩
  · refine C.le_colorCount_of_injective_fin C.finite_usedColors
      (fun i : Fin (k + m) ↦ i.val + 1) (fun _ _ h ↦ Fin.ext (by dsimp at h; omega)) fun i ↦ ?_
    by_cases hik : i.val < k
    · let a : Fin k := ⟨i.val, hik⟩
      refine ⟨⟨s(.inl a, .inl (cycNext a)),
        Sum.inl_injective.ne (cycNext_ne (by omega) a).symm⟩, ?_⟩
      change cyclePlusMatchingSym2 hk m s(.inl a, .inl (cycNext a)) = i.val + 1
      dsimp [cyclePlusMatchingSym2, cycNext, a]; simp
    · let j : Fin m := ⟨i.val - k, by omega⟩
      refine ⟨⟨s(.inr (j, false), .inr (j, true)), by simp⟩, ?_⟩
      change cyclePlusMatchingSym2 hk m s(.inr (j, false), .inr (j, true)) = i.val + 1
      simpa [cyclePlusMatchingSym2, j] using (by omega : k + 1 + (i.val - k) = i.val + 1)
  · rw [EdgeLabeling.not_isRainbowFree_iff]
    let g := copyCycleTop (fun a : Fin k ↦ (Sum.inl a : Fin k ⊕ (Fin m × Bool))) Sum.inl_injective
    refine ⟨g, isRainbowCopy_cycle_of_injective hk C g ?_⟩
    have hval : ∀ a : Fin k, cycEdgeColorFin hk C g a = a.val + 1 := fun a ↦ by
      have hne : (Sum.inl a : Fin k ⊕ (Fin m × Bool)) ≠ Sum.inl (cycNext a) :=
        Sum.inl_injective.ne (cycNext_ne (by omega) a).symm
      rw [show cycEdgeColorFin hk C g a = C.get (.inl a) (.inl (cycNext a)) hne from
        topGet_congr C _ hne (copyCycleTop_apply _ _ a) (copyCycleTop_apply _ _ (cycNext a)),
        EdgeLabeling.ofSym2_get]
      dsimp [cyclePlusMatchingSym2, cycNext]; simp
    intro a b hab; rw [hval a, hval b] at hab; exact Fin.ext (by omega)

private lemma cyclePlusMatching_ne_one {k : ℕ} (hk : 3 ≤ k) {m : ℕ}
    {u v : Fin k ⊕ (Fin m × Bool)} (huv : u ≠ v)
    (hne1 : (EdgeLabeling.ofSym2 ⊤ (cyclePlusMatchingSym2 hk m)).get u v huv ≠ 1) :
    (∃ a b : Fin k, u = .inl a ∧ v = .inl b ∧
      ((b = cycNext a ∧ 1 ≤ a.val) ∨ (a = cycNext b ∧ 1 ≤ b.val))) ∨
    (∃ (j : Fin m) (b : Bool), u = .inr (j, b) ∧ v = .inr (j, !b)) := by
  rw [EdgeLabeling.ofSym2_get] at hne1
  rcases u with a | ⟨j₁, b₁⟩ <;> rcases v with b | ⟨j₂, b₂⟩
  · left; refine ⟨a, b, rfl, rfl, ?_⟩; dsimp [cyclePlusMatchingSym2] at hne1
    split_ifs at hne1 with h1 h2
    · exact Or.inl ⟨Fin.ext h1, by omega⟩
    · exact Or.inr ⟨Fin.ext h2, by omega⟩
    · exact (hne1 rfl).elim
  · exact (hne1 rfl).elim
  · exact (hne1 rfl).elim
  · right; dsimp [cyclePlusMatchingSym2] at hne1; split_ifs at hne1 with h
    · obtain ⟨rfl, hb⟩ := h; refine ⟨j₁, b₁, rfl, ?_⟩; cases b₁ <;> cases b₂ <;> simp_all
    · exact (hne1 rfl).elim

private lemma false_of_two_nondefault_of_unique {V K : Type*} (C : TopEdgeLabeling V K)
    {x u₁ u₂ y₀ : V} {d : K} (hu12 : u₁ ≠ u₂) (hxu₁ : x ≠ u₁) (hxu₂ : x ≠ u₂)
    (huniq : ∀ y (hxy : x ≠ y), C.get x y hxy ≠ d → y = y₀)
    (hc1 : C.get x u₁ hxu₁ ≠ d) (hc2 : C.get x u₂ hxu₂ ≠ d) : False :=
  hu12 ((huniq u₁ hxu₁ hc1).trans (huniq u₂ hxu₂ hc2).symm)

lemma false_of_three_rainbow_of_unique {V W K : Type*} {H : SimpleGraph W}
    (C : TopEdgeLabeling V K) {f : Copy H (⊤ : SimpleGraph V)} (hf : C.IsRainbowGraphCopy f)
    {w w₁ w₂ w₃ : W} (hw12 : w₁ ≠ w₂) (hw13 : w₁ ≠ w₃) (hw23 : w₂ ≠ w₃)
    (ew1 : H.Adj w w₁) (ew2 : H.Adj w w₂) (ew3 : H.Adj w w₃) {y₀ : V} {d : K}
    (huniq : ∀ y (hxy : f w ≠ y), C.get (f w) y hxy ≠ d → y = y₀) : False := by
  have hs : ∀ {p q : W}, p ≠ q → H.Adj w q → s(w, p) ≠ s(w, q) := fun hpq ewq h ↦
    (Sym2.eq_iff.mp h).elim (fun ⟨_, e⟩ ↦ hpq e) (fun ⟨e, _⟩ ↦ ewq.ne e)
  by_cases hc1 : C.get (f w) (f w₁) (f.toHom.map_adj ew1) = d
  · by_cases hc2 : C.get (f w) (f w₂) (f.toHom.map_adj ew2) = d
    · exact hf.ne_of_adj ew1 ew2 (hs hw12 ew2) (hc1.trans hc2.symm)
    · by_cases hc3 : C.get (f w) (f w₃) (f.toHom.map_adj ew3) = d
      · exact hf.ne_of_adj ew1 ew3 (hs hw13 ew3) (hc1.trans hc3.symm)
      · exact false_of_two_nondefault_of_unique C (f.injective.ne hw23) _ _ huniq hc2 hc3
  · by_cases hc2 : C.get (f w) (f w₂) (f.toHom.map_adj ew2) = d
    · by_cases hc3 : C.get (f w) (f w₃) (f.toHom.map_adj ew3) = d
      · exact hf.ne_of_adj ew2 ew3 (hs hw23 ew3) (hc2.trans hc3.symm)
      · exact false_of_two_nondefault_of_unique C (f.injective.ne hw13) _ _ huniq hc1 hc3
    · exact false_of_two_nondefault_of_unique C (f.injective.ne hw12) _ _ huniq hc1 hc2

lemma exists_default_of_three_of_two_nondefault {V K : Type*} (C : TopEdgeLabeling V K)
    {x u₁ u₂ u₃ : V} {d : K} (y₁ y₂ : V) (hu12 : u₁ ≠ u₂) (hu13 : u₁ ≠ u₃) (hu23 : u₂ ≠ u₃)
    (hx1 : x ≠ u₁) (hx2 : x ≠ u₂) (hx3 : x ≠ u₃)
    (htwo : ∀ y (hxy : x ≠ y), C.get x y hxy ≠ d → y = y₁ ∨ y = y₂) :
    C.get x u₁ hx1 = d ∨ C.get x u₂ hx2 = d ∨ C.get x u₃ hx3 = d := by
  by_contra hnot; push Not at hnot
  rcases htwo u₁ hx1 hnot.1 with e1 | e1 <;> rcases htwo u₂ hx2 hnot.2.1 with e2 | e2 <;>
    rcases htwo u₃ hx3 hnot.2.2 with e3 | e3 <;>
    first
    | exact hu12 (e1.trans e2.symm) | exact hu13 (e1.trans e3.symm) | exact hu23 (e2.trans e3.symm)

lemma cyclePlusMatching_unique_non_one_of_not_ge_two {k : ℕ} (hk : 3 ≤ k) {m : ℕ}
    {x : Fin k ⊕ (Fin m × Bool)} (hx : ¬ ∃ a : Fin k, 2 ≤ a.val ∧ x = .inl a) :
    ∃ y₀ : Fin k ⊕ (Fin m × Bool), ∀ y (hxy : x ≠ y),
      (EdgeLabeling.ofSym2 ⊤ (cyclePlusMatchingSym2 hk m)).get x y hxy ≠ 1 → y = y₀ := by
  rcases x with a | ⟨j, b⟩
  · have ha2 : a.val = 0 ∨ a.val = 1 := by by_contra h; exact hx ⟨a, by omega, rfl⟩
    rcases ha2 with ha0 | ha1
    · refine ⟨.inl ⟨k - 1, by omega⟩, fun y hxy hne1 ↦ ?_⟩
      rcases cyclePlusMatching_ne_one hk hxy hne1 with
        ⟨a', b', ha', rfl, ⟨_, hge⟩ | ⟨hb', _⟩⟩ | ⟨_, _, h, _⟩
      · cases ha'; omega
      · cases ha'; apply congrArg Sum.inl; apply Fin.ext
        have hv : a.val = (b'.val + 1) % k := congrArg Fin.val hb'; change b'.val = k - 1
        by_cases hlt : b'.val + 1 < k
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · omega
      · cases h
    · refine ⟨.inl ⟨2, by omega⟩, fun y hxy hne1 ↦ ?_⟩
      rcases cyclePlusMatching_ne_one hk hxy hne1 with
        ⟨a', b', ha', rfl, ⟨hb', _⟩ | ⟨hb', hge⟩⟩ | ⟨_, _, h, _⟩
      · cases ha'; apply congrArg Sum.inl; rw [hb']; apply Fin.ext
        change (a.val + 1) % k = 2; rw [ha1, Nat.mod_eq_of_lt (by omega)]
      · cases ha'; exfalso; have hv : a.val = (b'.val + 1) % k := congrArg Fin.val hb'
        by_cases hlt : b'.val + 1 < k
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · rw [ha1, show b'.val + 1 = k by omega, Nat.mod_self] at hv; omega
      · cases h
  · refine ⟨.inr (j, !b), fun y hxy hne1 ↦ ?_⟩
    rcases cyclePlusMatching_ne_one hk hxy hne1 with ⟨_, _, h, _⟩ | ⟨_, _, h1, h2⟩
    · cases h
    · injection h1 with hp; injection hp with hj hb; subst hj; subst hb; exact h2

lemma cyclePlusMatching_two_non_one_of_inl {k : ℕ} (hk : 3 ≤ k) {m : ℕ} (a : Fin k) :
    ∀ y (hxy : (Sum.inl a : Fin k ⊕ (Fin m × Bool)) ≠ y),
      (EdgeLabeling.ofSym2 ⊤ (cyclePlusMatchingSym2 hk m)).get (.inl a) y hxy ≠ 1 →
      y = .inl (cycPrev a) ∨ y = .inl (cycNext a) := by
  intro y hxy hne1
  rcases cyclePlusMatching_ne_one hk hxy hne1 with
    ⟨a', b', ha', rfl, ⟨hb', _⟩ | ⟨hb', _⟩⟩ | ⟨_, _, h, _⟩
  · injection ha' with ha'; subst ha'; exact Or.inr (congrArg Sum.inl hb')
  · injection ha' with ha'; subst ha'; left; apply congrArg Sum.inl; rw [hb']; apply Fin.ext
    change b'.val = ((b'.val + 1) % k + k - 1) % k
    by_cases hlt : b'.val + 1 < k
    · rw [Nat.mod_eq_of_lt hlt, show b'.val + 1 + k - 1 = b'.val + k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt b'.isLt]
    · rw [show b'.val + 1 = k by omega, Nat.mod_self, show 0 + k - 1 = b'.val by omega,
        Nat.mod_eq_of_lt b'.isLt]
  · cases h

/-- The spider $S_{3,1,1}$ does not precede the $4$-cycle $C_4$ in the rainbow-forbidden
preorder. -/
theorem not_rainbowPreorder_spider311_cycleGraph_four :
    ¬ RainbowPreorder (spiderGraph 3 1 1) (cycleGraph 4) := by
  refine not_rainbowPreorder_of_forall_finite fun t _ ↦ ?_
  have hk4 : 3 ≤ 4 := by omega
  let C : TopEdgeLabeling (Fin 4 ⊕ (Fin t × Bool)) ℕ :=
    EdgeLabeling.ofSym2 ⊤ (cyclePlusMatchingSym2 hk4 t)
  obtain ⟨hcnt, hcyc⟩ := cyclePlusMatching_colorCount_and_cycle hk4 t
  refine ⟨Fin 4 ⊕ (Fin t × Bool), inferInstance, ℕ, C,
    le_trans (by omega : t ≤ 4 + t) hcnt, fun f hf ↦ ?_, hcyc⟩
  have hf0_ge2 : ∃ a : Fin 4, 2 ≤ a.val ∧ f (s311Vert 0) = .inl a := by
    by_contra hnot
    obtain ⟨y₀, hy₀⟩ := cyclePlusMatching_unique_non_one_of_not_ge_two hk4 hnot
    exact false_of_three_rainbow_of_unique C hf
      (w := s311Vert 0) (w₁ := s311Vert 1) (w₂ := s311Vert 4) (w₃ := s311Vert 5)
      (s311Vert_ne (by decide)) (s311Vert_ne (by decide)) (s311Vert_ne (by decide))
      s311Vert_adj_01 s311Vert_adj_04 s311Vert_adj_05 hy₀
  obtain ⟨a₀, ha₀, hfa₀⟩ := hf0_ge2
  have h1_at_0 : C.get (f (s311Vert 0)) (f (s311Vert 1)) (f.toHom.map_adj s311Vert_adj_01) = 1 ∨
      C.get (f (s311Vert 0)) (f (s311Vert 4)) (f.toHom.map_adj s311Vert_adj_04) = 1 ∨
      C.get (f (s311Vert 0)) (f (s311Vert 5)) (f.toHom.map_adj s311Vert_adj_05) = 1 :=
    exists_default_of_three_of_two_nondefault C (.inl (cycPrev a₀)) (.inl (cycNext a₀))
      (f.injective.ne (s311Vert_ne (by decide)))
      (f.injective.ne (s311Vert_ne (by decide)))
      (f.injective.ne (s311Vert_ne (by decide))) _ _ _
      fun y hxy hne1 ↦ cyclePlusMatching_two_non_one_of_inl hk4 a₀ y (hfa₀ ▸ hxy)
        (fun h ↦ hne1 ((topGet_congr C hxy (hfa₀ ▸ hxy) hfa₀ rfl).trans h))
  have not_one_leg : ∀ {p q : Option (Σ i : Fin 3, Fin (![3, 1, 1] i))}
      (hpq : (spiderGraph 3 1 1).Adj p q),
      s(p, q) ≠ s(s311Vert 0, s311Vert 1) →
      s(p, q) ≠ s(s311Vert 0, s311Vert 4) →
      s(p, q) ≠ s(s311Vert 0, s311Vert 5) →
      C.get (f p) (f q) (f.toHom.map_adj hpq) ≠ 1 := fun hpq h1 h4 h5 hc ↦ by
    rcases h1_at_0 with h | h | h
    · exact hf.ne_of_adj s311Vert_adj_01 hpq h1.symm (h.trans hc.symm)
    · exact hf.ne_of_adj s311Vert_adj_04 hpq h4.symm (h.trans hc.symm)
    · exact hf.ne_of_adj s311Vert_adj_05 hpq h5.symm (h.trans hc.symm)
  have hc21_ne1 : C.get (f (s311Vert 2)) (f (s311Vert 1))
      (f.injective.ne (s311Vert_ne (by decide))) ≠ 1 := fun h ↦
    not_one_leg s311Vert_adj_12 (by simp) (by simp) (by simp) ((topGet_comm C _ _).trans h)
  have hc23_ne1 := not_one_leg s311Vert_adj_23 (by simp) (by simp) (by simp)
  have hf2_ge2 : ∃ a₂ : Fin 4, 2 ≤ a₂.val ∧ f (s311Vert 2) = .inl a₂ := by
    by_contra hnot
    obtain ⟨y₀, hy₀⟩ := cyclePlusMatching_unique_non_one_of_not_ge_two hk4 hnot
    exact false_of_two_nondefault_of_unique C
      (f.injective.ne (s311Vert_ne (by decide : (1 : Fin 6) ≠ 3))) _ _ hy₀ hc21_ne1 hc23_ne1
  obtain ⟨a₂, ha₂, hfa₂⟩ := hf2_ge2
  have ha₀_cases : a₀ = 2 ∨ a₀ = 3 := by fin_cases a₀ <;> simp_all
  have ha₂_cases : a₂ = 2 ∨ a₂ = 3 := by fin_cases a₂ <;> simp_all
  have hf1_mem : f (s311Vert 1) = .inl (cycPrev a₂) ∨ f (s311Vert 1) = .inl (cycNext a₂) :=
    cyclePlusMatching_two_non_one_of_inl hk4 a₂ (f (s311Vert 1))
      (hfa₂ ▸ f.injective.ne (s311Vert_ne (by decide : (2 : Fin 6) ≠ 1)))
      (fun h ↦ hc21_ne1 ((topGet_congr C
        (f.injective.ne (s311Vert_ne (by decide : (2 : Fin 6) ≠ 1)))
        (hfa₂ ▸ f.injective.ne (s311Vert_ne (by decide : (2 : Fin 6) ≠ 1)))
        hfa₂ rfl).trans h))
  have hf3_mem : f (s311Vert 3) = .inl (cycPrev a₂) ∨ f (s311Vert 3) = .inl (cycNext a₂) :=
    cyclePlusMatching_two_non_one_of_inl hk4 a₂ (f (s311Vert 3))
      (hfa₂ ▸ f.injective.ne (s311Vert_ne (by decide : (2 : Fin 6) ≠ 3)))
      (fun h ↦ hc23_ne1 ((topGet_congr C (f.toHom.map_adj s311Vert_adj_23)
        (hfa₂ ▸ f.injective.ne (s311Vert_ne (by decide : (2 : Fin 6) ≠ 3)))
        hfa₂ rfl).trans h))
  rcases ha₀_cases with rfl | rfl <;> rcases ha₂_cases with rfl | rfl
  · exact f.injective.ne (s311Vert_ne (by decide : (0 : Fin 6) ≠ 2)) (hfa₀.trans hfa₂.symm)
  · rw [show cycPrev (3 : Fin 4) = 2 by decide] at hf1_mem hf3_mem
    rcases hf1_mem with h1 | h1 <;> rcases hf3_mem with h3 | h3 <;>
      first
      | exact f.injective.ne (s311Vert_ne (by decide : (0 : Fin 6) ≠ 1)) (hfa₀.trans h1.symm)
      | exact f.injective.ne (s311Vert_ne (by decide : (0 : Fin 6) ≠ 3)) (hfa₀.trans h3.symm)
      | exact f.injective.ne (s311Vert_ne (by decide : (1 : Fin 6) ≠ 3)) (h1.trans h3.symm)
  · rw [show cycNext (2 : Fin 4) = 3 by decide] at hf1_mem hf3_mem
    rcases hf1_mem with h1 | h1 <;> rcases hf3_mem with h3 | h3 <;>
      first
      | exact f.injective.ne (s311Vert_ne (by decide : (0 : Fin 6) ≠ 1)) (hfa₀.trans h1.symm)
      | exact f.injective.ne (s311Vert_ne (by decide : (0 : Fin 6) ≠ 3)) (hfa₀.trans h3.symm)
      | exact f.injective.ne (s311Vert_ne (by decide : (1 : Fin 6) ≠ 3)) (h1.trans h3.symm)
  · exact f.injective.ne (s311Vert_ne (by decide : (0 : Fin 6) ≠ 2)) (hfa₀.trans hfa₂.symm)

/-- The spider $S_{3,1,1}$ precedes every cycle $C_k$ of length $k \ge 5$ in the
rainbow-forbidden preorder. -/
theorem rainbowPreorder_spider311_cycleGraph {k : ℕ} (hk : 5 ≤ k) :
    RainbowPreorder (spiderGraph 3 1 1) (cycleGraph k) := by
  refine ⟨k * (k - 1) / 2 + 4, by omega, fun V _ C hcnt hfree f hf ↦ ?_⟩
  classical
  let U : Set V := Set.range f; let bad : Set ℕ := cycleChordColors C f
  have ⟨hbad_fin, hbad_card⟩ := finite_and_ncard_cycleChordColors C f
  have hk3 : 3 ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  let vne {p q : ℤ} (hpq : p ≠ q := by omega) (h1 : -(k : ℤ) < p - q := by omega)
      (h2 : p - q < (k : ℤ) := by omega) := cyc_vne hk1 f hpq h1 h2
  let cne {p q : ℤ} (hpq : p ≠ q := by omega) (h1 : -(k : ℤ) < p - q := by omega)
      (h2 : p - q < (k : ℤ) := by omega) := cyc_cne hk3 C f hf hpq h1 h2
  let out (p : ℤ) {y : V} (hy : y ∉ U) := cyc_out_ne hk1 f p hy
  let fwd (a b : ℤ) hne (hab : b = a + 1 := by omega) :=
    cycEdgeColor_get_fwd hk3 C f a b hne hab
  let bwd (a b : ℤ) hne (hab : a = b + 1 := by omega) :=
    cycEdgeColor_get_bwd hk3 C f a b hne hab
  have cmem : ∀ p : ℤ, cycEdgeColor hk3 C f p ∈ bad := cycEdgeColor_mem_cycleChordColors hk3 C f
  have hT1_cyc : ∀ (n : ℤ) {y : V} (hy : y ∉ U),
      ∃ m : ℤ, C.get (f (cycIdx hk1 n)) y (out n hy) = cycEdgeColor hk3 C f m := by
    intro n y hy; by_contra hno; push Not at hno
    exact false_of_spider311 C hfree vne vne vne vne (out n hy)
      vne vne vne (out (n + 1) hy) vne vne (out (n + 2) hy) vne (out (n + 3) hy) (out (n - 1) hy)
      (fwd n (n + 1) _) (fwd (n + 1) (n + 2) _) (fwd (n + 2) (n + 3) _) (bwd n (n - 1) _) rfl
      cne cne cne (hno n).symm cne cne (hno (n + 1)).symm cne (hno (n + 2)).symm (hno (n - 1)).symm
  have hU_bad : ∀ {u v : V} (huv : u ≠ v), (u ∈ U ∨ v ∈ U) → C.get u v huv ∈ bad := by
    intro u v huv hor
    have step : ∀ {x y : V} (hxy : x ≠ y), x ∈ U → C.get x y hxy ∈ bad := by
      rintro x y hxy ⟨i, rfl⟩
      by_cases hy : y ∈ U
      · obtain ⟨j, rfl⟩ := hy; exact ⟨i, j, hxy, rfl⟩
      · obtain ⟨m, hm⟩ := hT1_cyc i.val hy
        rw [topGet_congr C hxy (out i.val hy) (congrArg f (cycIdx_coe hk1 i).symm) rfl, hm]
        exact cmem m
    exact hor.elim (step huv) fun hv ↦ (topGet_comm C huv huv.symm) ▸ step huv.symm hv
  obtain ⟨z₁, z₂, z₃, z₄, hz12, hz13, hz14, hz23, hz24, hz34,
      hz₁U, hz₂U, hz₃U, hz₄U, hb12, _, _, hb₁_bad, hnot_b23_bad⟩ :=
    exists_rainbow_path4_outside_of_colorCount C U bad hbad_fin
      (le_trans (Nat.add_le_add_right hbad_card 4) hcnt) hU_bad
  have hT2_fwd : ∀ n : ℤ, C.get z₂ z₃ hz23 ≠ cycEdgeColor hk3 C f n →
      C.get z₂ z₃ hz23 ≠ cycEdgeColor hk3 C f (n + 1) →
      C.get z₂ (f (cycIdx hk1 n)) (out n hz₂U).symm = cycEdgeColor hk3 C f n ∨
      C.get z₂ (f (cycIdx hk1 n)) (out n hz₂U).symm = cycEdgeColor hk3 C f (n + 1) ∨
      C.get z₂ (f (cycIdx hk1 n)) (out n hz₂U).symm = C.get z₂ z₃ hz23 := by
    intro n hbn0 hbn1
    have hcz_bad := hU_bad (out n hz₂U).symm (Or.inr ⟨cycIdx hk1 n, rfl⟩)
    by_contra hnot; push Not at hnot
    exact false_of_spider311 C hfree (out n hz₂U).symm (out (n + 1) hz₂U).symm
      (out (n + 2) hz₂U).symm hz12.symm hz23 vne vne (out n hz₁U) (out n hz₃U)
      vne (out _ hz₁U) (out _ hz₃U) (out _ hz₁U) (out _ hz₃U) hz13
      rfl (fwd n (n + 1) _) (fwd (n + 1) (n + 2) _) (topGet_comm C hz12.symm hz12) rfl
      hnot.1 hnot.2.1 (ne_of_mem_of_not_mem hcz_bad hb₁_bad) hnot.2.2 cne
      (ne_of_mem_of_not_mem (cmem n) hb₁_bad) hbn0.symm
      (ne_of_mem_of_not_mem (cmem (n + 1)) hb₁_bad) hbn1.symm hb12
  have hT2_bwd : ∀ n : ℤ, C.get z₂ z₃ hz23 ≠ cycEdgeColor hk3 C f (n - 1) →
      C.get z₂ z₃ hz23 ≠ cycEdgeColor hk3 C f (n - 2) →
      C.get z₂ (f (cycIdx hk1 n)) (out n hz₂U).symm = cycEdgeColor hk3 C f (n - 1) ∨
      C.get z₂ (f (cycIdx hk1 n)) (out n hz₂U).symm = cycEdgeColor hk3 C f (n - 2) ∨
      C.get z₂ (f (cycIdx hk1 n)) (out n hz₂U).symm = C.get z₂ z₃ hz23 := by
    intro n hbm1 hbm2
    have hcz_bad := hU_bad (out n hz₂U).symm (Or.inr ⟨cycIdx hk1 n, rfl⟩)
    by_contra hnot; push Not at hnot
    exact false_of_spider311 C hfree (out n hz₂U).symm (out (n - 1) hz₂U).symm
      (out (n - 2) hz₂U).symm hz12.symm hz23 vne vne (out n hz₁U) (out n hz₃U)
      vne (out _ hz₁U) (out _ hz₃U) (out _ hz₁U) (out _ hz₃U) hz13
      rfl (bwd n (n - 1) _) (bwd (n - 1) (n - 2) _) (topGet_comm C hz12.symm hz12) rfl
      hnot.1 hnot.2.1 (ne_of_mem_of_not_mem hcz_bad hb₁_bad) hnot.2.2 cne
      (ne_of_mem_of_not_mem (cmem (n - 1)) hb₁_bad) hbm1.symm
      (ne_of_mem_of_not_mem (cmem (n - 2)) hb₁_bad) hbm2.symm hb12
  have hb₂_cyc : ∃ j : ℤ, C.get z₂ z₃ hz23 = cycEdgeColor hk3 C f j := by
    by_contra hno; push Not at hno
    have heq_b2 : C.get z₂ (f (cycIdx hk1 0)) (out 0 hz₂U).symm = C.get z₂ z₃ hz23 := by
      rcases hT2_fwd 0 (hno 0) (hno (0 + 1)) with h1 | h1 | h1 <;>
        rcases hT2_bwd 0 (hno (0 - 1)) (hno (0 - 2)) with h2 | h2 | h2 <;>
        first | exact h1 | exact h2 | exact absurd (h1.symm.trans h2) cne
    obtain ⟨m, hm⟩ := hT1_cyc 0 hz₂U
    exact hno m (heq_b2.symm.trans ((topGet_comm C _ _).trans hm))
  obtain ⟨j, hj⟩ := hb₂_cyc
  have hb₃_nbad : C.get z₃ z₄ hz34 ∉ bad := fun h ↦ hnot_b23_bad ⟨hj ▸ cmem j, h⟩
  rcases hT2_fwd (j + 2) (hj ▸ cne) (hj ▸ cne) with hcz_j2 | hcz_j3 | hcz_b2
  · rcases hT2_bwd (j - 1) (hj ▸ cne) (hj ▸ cne) with hcz_m2 | hcz_m3 | hcz_mb2
    · exact false_of_spider311 C hfree (out (j + 2) hz₂U).symm (out (j + 1) hz₂U).symm
        (out j hz₂U).symm hz12.symm (out (j - 1) hz₂U).symm vne vne (out _ hz₁U) vne
        vne (out _ hz₁U) vne (out _ hz₁U) vne (out (j - 1) hz₁U).symm
        hcz_j2 (bwd (j + 2) (j + 1) _) (bwd (j + 1) j _) (topGet_comm C hz12.symm hz12) hcz_m2
        cne cne (ne_of_mem_of_not_mem (cmem (j + 2)) hb₁_bad) cne cne
        (ne_of_mem_of_not_mem (cmem (j + 1)) hb₁_bad) cne (ne_of_mem_of_not_mem (cmem j) hb₁_bad)
        cne (ne_of_mem_of_not_mem (cmem (j - 1 - 1)) hb₁_bad).symm
    · exact false_of_spider311 C hfree (out (j - 1) hz₂U) (out (j - 1) hz₃U) (out (j - 1) hz₄U)
        vne vne hz23 hz24 (out j hz₂U).symm (out (j - 2) hz₂U).symm hz34 (out j hz₃U).symm
        (out (j - 2) hz₃U).symm (out j hz₄U).symm (out (j - 2) hz₄U).symm vne
        ((topGet_comm C _ _).trans hcz_m3) hj rfl (fwd (j - 1) j _) (bwd (j - 1) (j - 2) _)
        cne (ne_of_mem_of_not_mem (cmem (j - 1 - 2)) hb₃_nbad) cne cne
        (ne_of_mem_of_not_mem (cmem j) hb₃_nbad) cne cne
        (ne_of_mem_of_not_mem (cmem (j - 1)) hb₃_nbad).symm
        (ne_of_mem_of_not_mem (cmem (j - 2)) hb₃_nbad).symm cne
    · exact false_of_spider311 C hfree vne vne vne vne (out (j - 1) hz₂U)
        vne vne vne (out (j - 2) hz₂U) vne vne (out (j - 3) hz₂U) vne (out (j - 4) hz₂U)
        (out j hz₂U) (bwd (j - 1) (j - 2) _) (bwd (j - 2) (j - 3) _) (bwd (j - 3) (j - 4) _)
        (fwd (j - 1) j _) (((topGet_comm C _ _).trans hcz_mb2).trans hj)
        cne cne cne cne cne cne cne cne cne cne
  · exact false_of_spider311 C hfree (out (j + 2) hz₂U) (out (j + 2) hz₃U) (out (j + 2) hz₄U)
      vne vne hz23 hz24 (out (j + 1) hz₂U).symm (out (j + 3) hz₂U).symm hz34
      (out (j + 1) hz₃U).symm (out (j + 3) hz₃U).symm (out (j + 1) hz₄U).symm
      (out (j + 3) hz₄U).symm vne ((topGet_comm C _ _).trans hcz_j3) hj rfl
      (bwd (j + 2) (j + 1) _) (fwd (j + 2) (j + 3) _)
      cne (ne_of_mem_of_not_mem (cmem (j + 2 + 1)) hb₃_nbad) cne cne
      (ne_of_mem_of_not_mem (cmem j) hb₃_nbad) cne cne
      (ne_of_mem_of_not_mem (cmem (j + 1)) hb₃_nbad).symm
      (ne_of_mem_of_not_mem (cmem (j + 2)) hb₃_nbad).symm cne
  · exact false_of_spider311 C hfree vne vne vne vne (out (j + 2) hz₂U)
      vne vne vne (out (j + 3) hz₂U) vne vne (out (j + 4) hz₂U) vne (out (j + 5) hz₂U)
      (out (j + 1) hz₂U) (fwd (j + 2) (j + 3) _) (fwd (j + 3) (j + 4) _) (fwd (j + 4) (j + 5) _)
      (bwd (j + 2) (j + 1) _) (((topGet_comm C _ _).trans hcz_b2).trans hj)
      cne cne cne cne cne cne cne cne cne cne

end Papers.arxiv_2502_00667
