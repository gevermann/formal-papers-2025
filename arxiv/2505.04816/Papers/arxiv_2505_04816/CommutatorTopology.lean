module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Segal, "On some relatively free pro-p
   groups", arXiv:2505.04816, https://arxiv.org/abs/2505.04816. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04816.Defs
public import TauCeti.Topology.Algebra.Group.Profinite.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Subgroup
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Extension
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.LowerCentralSeries
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Commutative
public import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Existence
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.Free.ProP

/-!
# Commutator Topology and Pro-$p$ Module Criterion

This module establishes the foundational commutator-topology results from Subsection 1.1 and
Section 2 of Dan Segal's *On some relatively free pro-$p$ groups* (`arXiv:2505.04816`):

1. **Segal's Lemma (`\ref{xy}`)**: For any closed normal subgroup $N$ of a pro-$p$ group
   $G = \overline{\langle x, y \rangle}$, the abstract commutator subgroup $[N, G]$ coincides with
   the compact set $[N, x][N, y] = \{[n_1, x][n_2, y] \mid n_1, n_2 \in N\}$ and is therefore
   closed. In particular, $D = [F, F] = [F, x][F, y]$ and $Q = [D_2, F] = [D_2, x][D_2, y]$ in the
   free pro-$p$ group $F$ on $\{x, y\}$.
2. **Normal generation of $D$ and decomposition of $D_2$ modulo $Q$ (`\ref{genD_2modQ}`)**:
   $D$ is the closed normal closure of $u = [y, x]$, and $D_2 = [D, u] \cdot Q$.
3. **Pro-$p$ criterion for profinite $G$-modules (`\ref{prof}`, Segal 2023 Lemma 4.6)**:
   A profinite $G$-module $M$ satisfying $pM + M(G - 1) \neq M$,
   $\bigcap_{g \in G \setminus C_G(M)} M(g - 1) = 0$, and $C_G(a) = C_G(M)$ for all $a \neq 0$
   is necessarily a pro-$p$ group.

## Main declarations

* `Papers.arxiv_2505_04816.relLowerCentral`: relative lower central series
  $L_0(N) = N$, $L_{k+1}(N) = [L_k(N), G]$.
* `Papers.arxiv_2505_04816.twoGenCommSet_eq_commutator`,
  `Papers.arxiv_2505_04816.isClosed_commutator_of_isClosed_normal`: Lemma `\ref{xy}` showing
  $[N, G] = [N, x][N, y]$ is closed for any closed normal subgroup $N$ of a 2-generated pro-$p$
  group.
* `Papers.arxiv_2505_04816.derivedSubgroup_eq_commutator_top`,
  `Papers.arxiv_2505_04816.centerByMetabelianKernel_eq_commutator`: closedness without closure of
  $D = [F, F]$ and $Q = [D_2, F]$.
* `Papers.arxiv_2505_04816.derivedSubgroup_eq_topologicalClosure_normalClosure_commU`,
  `Papers.arxiv_2505_04816.secondDerivedSubgroup_eq_comm_u_mul_Q`: Equation (`\ref{genD_2modQ}`),
  $D_2 = [D, u] \cdot Q$.
* `Papers.arxiv_2505_04816.actionComm`, `Papers.arxiv_2505_04816.actionCentralizer`,
  `Papers.arxiv_2505_04816.isProP_of_prof_criterion`: Lemma `\ref{prof}` (`[S]`, Lemma 4.6).

## Source correspondence

* `main.tex` (`arXiv:2505.04816`):
  - Subsection 1.1 (`\label{gtr}`, lines 59–99, 151–162): Lemma `\ref{xy}` and Equation
    (`\ref{genD_2modQ}`).
  - Section 2 (lines 363–376): Lemma `\ref{prof}` (citing `[S]`, Lemma 4.6).

## Formalization Notes

None.
-/

@[expose] public section

open TauCeti
open scoped commutatorElement

namespace Papers.arxiv_2505_04816

/-! ### 1. Commutator Identities and Segal's Lemma `\ref{xy}` -/

section CommutatorIdentities

variable {G : Type*} [Group G]

/-- Right-normed expansion `[u * v, g] = [u, g] * [[u, g], v] * [v, g]`. -/
theorem commElem_mul_left (u v g : G) :
    commElem (u * v) g = commElem u g * commElem (commElem u g) v * commElem v g := by
  simp only [commElem_def]
  group

/-- Left-argument inversion `[u⁻¹, g] = [u, g]⁻¹ * [[u, g]⁻¹, u⁻¹]`. -/
theorem commElem_inv_left (u g : G) :
    commElem u⁻¹ g = (commElem u g)⁻¹ * commElem (commElem u g)⁻¹ u⁻¹ := by
  simp only [commElem_def]
  group

/-- Right-argument product `[a, g * h] = [a, h] * [a, g] * [[a, g], h]`. -/
theorem commElem_mul_right (a g h : G) :
    commElem a (g * h) = commElem a h * commElem a g * commElem (commElem a g) h := by
  simp only [commElem_def]
  group

/-- Right-argument inversion `[a, g⁻¹] = [a, g]⁻¹ * [[a, g]⁻¹, g⁻¹]`. -/
theorem commElem_inv_right (a g : G) :
    commElem a g⁻¹ = (commElem a g)⁻¹ * commElem (commElem a g)⁻¹ g⁻¹ := by
  simp only [commElem_def]
  group

/-- Conjugation of a commutator `[a, f * g * f⁻¹] = f * [f⁻¹ * a * f, g] * f⁻¹`. -/
theorem commElem_conj_right (a f g : G) :
    commElem a (f * g * f⁻¹) = f * commElem (f⁻¹ * a * f) g * f⁻¹ := by
  simp only [commElem_def]
  group

/-- Conjugating a commutator `[w, f⁻¹]` gives `f * w * f⁻¹ = w * [w, f⁻¹]`. -/
theorem conj_eq_mul_commElem (f w : G) :
    f * w * f⁻¹ = w * commElem w f⁻¹ := by
  simp only [commElem_def]
  group

/-- When `M` is an abelian normal subgroup of `G`, `m ↦ [m, g]` is multiplicative on `M`. -/
theorem commElem_mul_left_of_abelian_normal {M : Subgroup G} [M.Normal]
    (hcomm : ∀ a ∈ M, ∀ b ∈ M, Commute a b) {m₁ m₂ : M} (g : G) :
    commElem ((m₁ : G) * m₂) g = commElem (m₁ : G) g * commElem (m₂ : G) g := by
  have hc1 : commElem (m₁ : G) g ∈ M := by
    have h1 : (m₁ : G)⁻¹ ∈ M := M.inv_mem m₁.2
    have h2 : g⁻¹ * (m₁ : G) * g ∈ M := by
      simpa [mul_assoc] using ‹M.Normal›.conj_mem (m₁ : G) m₁.2 g⁻¹
    simpa [commElem_def, mul_assoc] using M.mul_mem h1 h2
  have htriv : commElem (commElem (m₁ : G) g) (m₂ : G) = 1 := by
    have hcm := hcomm _ hc1 _ m₂.2
    simp only [commElem_def]
    calc (commElem (m₁ : G) g)⁻¹ * (m₂ : G)⁻¹ * commElem (m₁ : G) g * (m₂ : G)
        = (commElem (m₁ : G) g)⁻¹ * ((m₂ : G)⁻¹ * commElem (m₁ : G) g) * (m₂ : G) := by
          simp [mul_assoc]
      _ = (commElem (m₁ : G) g)⁻¹ * (commElem (m₁ : G) g * (m₂ : G)⁻¹) * (m₂ : G) := by
          rw [hcm.inv_right.eq]
      _ = 1 := by group
  rw [commElem_mul_left, htriv, mul_one]

/-- Relative lower central series of a subgroup `N ≤ G`:
`L_0(N) = N`, `L_{k+1}(N) = [L_k(N), G]`. -/
def relLowerCentral (N : Subgroup G) : ℕ → Subgroup G
  | 0 => N
  | k + 1 => ⁅relLowerCentral N k, (⊤ : Subgroup G)⁆

@[simp]
theorem relLowerCentral_zero (N : Subgroup G) : relLowerCentral N 0 = N := rfl

@[simp]
theorem relLowerCentral_succ (N : Subgroup G) (k : ℕ) :
    relLowerCentral N (k + 1) = ⁅relLowerCentral N k, (⊤ : Subgroup G)⁆ := rfl

instance instNormal_relLowerCentral (N : Subgroup G) [N.Normal] (k : ℕ) :
    (relLowerCentral N k).Normal := by
  induction k with
  | zero => exact ‹N.Normal›
  | succ k ih => exact Subgroup.commutator_normal (relLowerCentral N k) ⊤

theorem relLowerCentral_succ_le (N : Subgroup G) [N.Normal] (k : ℕ) :
    relLowerCentral N (k + 1) ≤ relLowerCentral N k :=
  Subgroup.commutator_le_left (relLowerCentral N k) ⊤

theorem relLowerCentral_le_lowerCentralSeries (N : Subgroup G) (k : ℕ) :
    relLowerCentral N k ≤ (⊤ : Subgroup G).lowerCentralSeries k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [relLowerCentral_succ, Subgroup.lowerCentralSeries_succ]
    exact Subgroup.commutator_mono ih le_rfl

/-- Three-subgroup inclusion `[[H₁, H₂], H₃] ≤ L` for normal `L` when `[[H₂, H₃], H₁] ≤ L` and
`[[H₃, H₁], H₂] ≤ L`. -/
theorem commutator_commutator_le_of_rotate {H₁ H₂ H₃ L : Subgroup G} [L.Normal]
    (h231 : ⁅⁅H₂, H₃⁆, H₁⁆ ≤ L) (h312 : ⁅⁅H₃, H₁⁆, H₂⁆ ≤ L) :
    ⁅⁅H₁, H₂⁆, H₃⁆ ≤ L := by
  rw [← QuotientGroup.ker_mk' L, ← Subgroup.map_eq_bot_iff,
    Subgroup.map_commutator, Subgroup.map_commutator]
  refine Subgroup.commutator_commutator_eq_bot_of_rotate ?_ ?_
  · rw [← Subgroup.map_commutator, ← Subgroup.map_commutator,
      Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    exact h231
  · rw [← Subgroup.map_commutator, ← Subgroup.map_commutator,
      Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    exact h312

/-- Three-subgroup inclusion `[L_1(N), L_k(N)] ≤ L_{k+2}(N)` for normal `N`. -/
theorem commutator_relLowerCentral_one_le (N : Subgroup G) [N.Normal] (k : ℕ) :
    ⁅relLowerCentral N 1, relLowerCentral N k⁆ ≤ relLowerCentral N (k + 2) := by
  rw [relLowerCentral_succ, relLowerCentral_zero,
    show k + 2 = (k + 1) + 1 from by omega, relLowerCentral_succ]
  refine commutator_commutator_le_of_rotate ?_ ?_
  · rw [Subgroup.commutator_comm ⊤ (relLowerCentral N k), ← relLowerCentral_succ]
    exact Subgroup.commutator_mono le_rfl le_top
  · exact Subgroup.commutator_mono
      ((Subgroup.commutator_mono le_rfl le_top).trans (relLowerCentral_succ N k).symm.le) le_rfl

/-- Every element of `[K, G]` decomposes as `[u₁, x] * [u₂, y] * r'` with `u₁, u₂ ∈ K` and
`r' ∈ [[K, G], G]` whenever `G = ⟨x, y⟩` and `K` is normal. -/
theorem commutator_top_subset_twoGenCommSet_mul_double_comm
    {x y : G} (hgen : Subgroup.closure ({x, y} : Set G) = ⊤)
    {K : Subgroup G} [K.Normal] {z : G} (hz : z ∈ ⁅K, (⊤ : Subgroup G)⁆) :
    ∃ u₁ ∈ K, ∃ u₂ ∈ K, ∃ r' ∈ ⁅⁅K, (⊤ : Subgroup G)⁆, (⊤ : Subgroup G)⁆,
      z = commElem u₁ x * commElem u₂ y * r' := by
  let L : Subgroup G := ⁅⁅K, (⊤ : Subgroup G)⁆, (⊤ : Subgroup G)⁆
  let _ : L.Normal := Subgroup.commutator_normal _ ⊤
  have hcentral {w : G} (hw : w ∈ ⁅K, (⊤ : Subgroup G)⁆) (g : G) :
      commElem w g ∈ L :=
    commElem_mem_commutator hw (Subgroup.mem_top g)
  let S : Set G :=
    {w | ∃ u₁ ∈ K, ∃ u₂ ∈ K, ∃ r' ∈ L, w = commElem u₁ x * commElem u₂ y * r'}
  have h1S : (1 : G) ∈ S := ⟨1, K.one_mem, 1, K.one_mem, 1, L.one_mem, by simp⟩
  have hmulS : ∀ {a b : G}, a ∈ S → b ∈ S → a * b ∈ S := by
    rintro a b ⟨u₁, hu₁, u₂, hu₂, r₁, hr₁, rfl⟩ ⟨v₁, hv₁, v₂, hv₂, r₂, hr₂, rfl⟩
    refine ⟨u₁ * v₁, K.mul_mem hu₁ hv₁, u₂ * v₂, K.mul_mem hu₂ hv₂, ?_⟩
    let q := QuotientGroup.mk' L
    have hq_eq :
        q (commElem u₁ x * commElem u₂ y * r₁ * (commElem v₁ x * commElem v₂ y * r₂)) =
        q (commElem (u₁ * v₁) x * commElem (u₂ * v₂) y) := by
      have hr₁' : q r₁ = 1 := (QuotientGroup.eq_one_iff r₁).mpr hr₁
      have hr₂' : q r₂ = 1 := (QuotientGroup.eq_one_iff r₂).mpr hr₂
      have hc1 : q (commElem (commElem u₁ x) v₁) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr
          (hcentral (commElem_mem_commutator hu₁ (Subgroup.mem_top x)) v₁)
      have hc2 : q (commElem (commElem u₂ y) v₂) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr
          (hcentral (commElem_mem_commutator hu₂ (Subgroup.mem_top y)) v₂)
      have hcomm21 : Commute (q (commElem u₂ y)) (q (commElem v₁ x)) := by
        rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
        have hmem : ⁅commElem u₂ y, commElem v₁ x⁆ ∈ L := by
          have heq : ⁅commElem u₂ y, commElem v₁ x⁆ =
              commElem (commElem u₂ y)⁻¹ (commElem v₁ x)⁻¹ := by
            simp [commElem_def, commutatorElement_def]
          rw [heq]
          exact hcentral
            (Subgroup.inv_mem _ (commElem_mem_commutator hu₂ (Subgroup.mem_top y))) _
        exact (QuotientGroup.eq_one_iff _).mpr hmem
      simp only [map_mul, hr₁', hr₂', mul_one, commElem_mul_left, hc1, hc2]
      calc q (commElem u₁ x) * q (commElem u₂ y) * (q (commElem v₁ x) * q (commElem v₂ y))
          = q (commElem u₁ x) * (q (commElem u₂ y) * q (commElem v₁ x)) * q (commElem v₂ y) := by
            simp [mul_assoc]
        _ = q (commElem u₁ x) * (q (commElem v₁ x) * q (commElem u₂ y)) * q (commElem v₂ y) := by
            rw [hcomm21.eq]
        _ = q (commElem u₁ x) * q (commElem v₁ x) * (q (commElem u₂ y) * q (commElem v₂ y)) := by
            simp [mul_assoc]
    have hr' : (commElem (u₁ * v₁) x * commElem (u₂ * v₂) y)⁻¹ *
        (commElem u₁ x * commElem u₂ y * r₁ * (commElem v₁ x * commElem v₂ y * r₂)) ∈ L :=
      QuotientGroup.eq.mp hq_eq.symm
    exact ⟨_, hr', by group⟩
  have hinvS : ∀ {a : G}, a ∈ S → a⁻¹ ∈ S := by
    rintro a ⟨u₁, hu₁, u₂, hu₂, r₁, hr₁, rfl⟩
    refine ⟨u₁⁻¹, K.inv_mem hu₁, u₂⁻¹, K.inv_mem hu₂, ?_⟩
    let q := QuotientGroup.mk' L
    have hq_eq :
        q ((commElem u₁ x * commElem u₂ y * r₁)⁻¹) =
        q (commElem u₁⁻¹ x * commElem u₂⁻¹ y) := by
      have hr₁' : q r₁ = 1 := (QuotientGroup.eq_one_iff r₁).mpr hr₁
      have hc1 : q (commElem (commElem u₁ x)⁻¹ u₁⁻¹) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr
          (hcentral (Subgroup.inv_mem _ (commElem_mem_commutator hu₁ (Subgroup.mem_top x))) u₁⁻¹)
      have hc2 : q (commElem (commElem u₂ y)⁻¹ u₂⁻¹) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr
          (hcentral (Subgroup.inv_mem _ (commElem_mem_commutator hu₂ (Subgroup.mem_top y))) u₂⁻¹)
      have hcomm12 : Commute (q (commElem u₁ x)) (q (commElem u₂ y)) := by
        rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
        have hmem : ⁅commElem u₁ x, commElem u₂ y⁆ ∈ L := by
          have heq : ⁅commElem u₁ x, commElem u₂ y⁆ =
              commElem (commElem u₁ x)⁻¹ (commElem u₂ y)⁻¹ := by
            simp [commElem_def, commutatorElement_def]
          rw [heq]
          exact hcentral
            (Subgroup.inv_mem _ (commElem_mem_commutator hu₁ (Subgroup.mem_top x))) _
        exact (QuotientGroup.eq_one_iff _).mpr hmem
      rw [commElem_inv_left u₁ x, commElem_inv_left u₂ y]
      simp only [map_inv, map_mul, hr₁', hc1, hc2, mul_one]
      rw [mul_inv_rev, hcomm12.inv_left.inv_right.eq]
    have hr' : (commElem u₁⁻¹ x * commElem u₂⁻¹ y)⁻¹ *
        (commElem u₁ x * commElem u₂ y * r₁)⁻¹ ∈ L :=
      QuotientGroup.eq.mp hq_eq.symm
    exact ⟨_, hr', by group⟩
  let H_S : Subgroup G :=
    { carrier := S
      one_mem' := h1S
      mul_mem' := hmulS
      inv_mem' := hinvS }
  have hL_le : L ≤ H_S := fun r hr ↦ ⟨1, K.one_mem, 1, K.one_mem, r, hr, by simp⟩
  have hcomm_mem : ∀ a ∈ K, ∀ g : G, commElem a g ∈ H_S := by
    intro a ha
    let H_a : Subgroup G :=
      { carrier := {g | commElem a g ∈ H_S}
        one_mem' := by simp [H_S, h1S]
        mul_mem' := fun {g h} hg hh ↦ by
          change commElem a (g * h) ∈ H_S
          rw [commElem_mul_right]
          exact H_S.mul_mem (H_S.mul_mem hh hg)
            (hL_le (hcentral (commElem_mem_commutator ha (Subgroup.mem_top g)) h))
        inv_mem' := fun {g} hg ↦ by
          change commElem a g⁻¹ ∈ H_S
          rw [commElem_inv_right]
          exact H_S.mul_mem (H_S.inv_mem hg)
            (hL_le (hcentral
              (Subgroup.inv_mem _ (commElem_mem_commutator ha (Subgroup.mem_top g))) g⁻¹)) }
    have htop : H_a = ⊤ := by
      rw [eq_top_iff, ← hgen, Subgroup.closure_le]
      rintro g (rfl | rfl)
      · exact ⟨a, ha, 1, K.one_mem, 1, L.one_mem, by simp⟩
      · exact ⟨1, K.one_mem, a, ha, 1, L.one_mem, by simp⟩
    intro g
    have hg : g ∈ H_a := htop ▸ Subgroup.mem_top g
    exact hg
  have hle : ⁅K, (⊤ : Subgroup G)⁆ ≤ H_S := by
    rw [Subgroup.commutator_le]
    intro a ha g _
    have h := hcomm_mem a⁻¹ (K.inv_mem ha) g⁻¹
    have heq : ⁅a, g⁆ = commElem a⁻¹ g⁻¹ := by simp [commElem_def, commutatorElement_def]
    rwa [heq]
  exact hle hz

/-- **Finite $p$-group case of Segal's Lemma `\ref{xy}`**: if `P = ⟨x, y⟩` is a finite $p$-group
and `N` is a normal subgroup of `P`, then `[N, P] = [N, x][N, y]`. -/
theorem commutator_eq_twoGenCommSet_of_isPGroup
    {p : ℕ} [Fact p.Prime] {P : Type*} [Group P] [Finite P] (hP : IsPGroup p P)
    {x y : P} (hgen : Subgroup.closure ({x, y} : Set P) = ⊤)
    {N : Subgroup P} [N.Normal] :
    ((⁅N, (⊤ : Subgroup P)⁆ : Subgroup P) : Set P) = twoGenCommSet (N : Set P) x y := by
  have hrel_le : ∀ j : ℕ, relLowerCentral N j ≤ N := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ihj => exact (relLowerCentral_succ_le N j).trans ihj
  apply Set.Subset.antisymm
  · intro z hz
    have hind : ∀ k : ℕ, ∃ m₁ ∈ N, ∃ m₂ ∈ N, ∃ r ∈ relLowerCentral N (k + 1),
        z = commElem m₁ x * commElem m₂ y * r := by
      intro k
      induction k with
      | zero => exact ⟨1, N.one_mem, 1, N.one_mem, z, hz, by simp⟩
      | succ k ih =>
        obtain ⟨m₁, hm₁, m₂, hm₂, r, hr, rfl⟩ := ih
        obtain ⟨u₁, hu₁, u₂, hu₂, r', hr', rfl⟩ :=
          commutator_top_subset_twoGenCommSet_mul_double_comm hgen hr
        refine ⟨m₁ * u₁, N.mul_mem hm₁ (hrel_le k hu₁),
          m₂ * u₂, N.mul_mem hm₂ (hrel_le k hu₂), ?_⟩
        let L := relLowerCentral N (k + 2)
        let _ : L.Normal := instNormal_relLowerCentral N (k + 2)
        have hcentral {w : P} (hw : w ∈ relLowerCentral N (k + 1)) (g : P) :
            commElem w g ∈ L :=
          commElem_mem_commutator hw (Subgroup.mem_top g)
        let q := QuotientGroup.mk' L
        have hq_eq :
            q (commElem m₁ x * commElem m₂ y * (commElem u₁ x * commElem u₂ y * r')) =
            q (commElem (m₁ * u₁) x * commElem (m₂ * u₂) y) := by
          have hr'' : q r' = 1 := (QuotientGroup.eq_one_iff r').mpr hr'
          have hc1 : q (commElem (commElem m₁ x) u₁) = 1 :=
            (QuotientGroup.eq_one_iff _).mpr
              (commutator_relLowerCentral_one_le N k
                (commElem_mem_commutator
                  (commElem_mem_commutator hm₁ (Subgroup.mem_top x)) hu₁))
          have hc2 : q (commElem (commElem m₂ y) u₂) = 1 :=
            (QuotientGroup.eq_one_iff _).mpr
              (commutator_relLowerCentral_one_le N k
                (commElem_mem_commutator
                  (commElem_mem_commutator hm₂ (Subgroup.mem_top y)) hu₂))
          have hcomm21 : Commute (q (commElem m₂ y)) (q (commElem u₁ x)) := by
            rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
            have hmem : ⁅commElem m₂ y, commElem u₁ x⁆ ∈ L := by
              have heq : ⁅commElem m₂ y, commElem u₁ x⁆ =
                  commElem (commElem m₂ y)⁻¹ (commElem u₁ x)⁻¹ := by
                simp only [commElem_def, commutatorElement_def, inv_inv]
              rw [heq]
              have hm₂y : (commElem m₂ y)⁻¹ ∈ relLowerCentral N 1 := by
                refine (relLowerCentral N 1).inv_mem ?_
                rw [relLowerCentral_succ, relLowerCentral_zero]
                exact commElem_mem_commutator hm₂ (Subgroup.mem_top y)
              have hu₁x : (commElem u₁ x)⁻¹ ∈ relLowerCentral N k :=
                relLowerCentral_succ_le N k ((relLowerCentral N (k + 1)).inv_mem
                  (commElem_mem_commutator hu₁ (Subgroup.mem_top x)))
              exact commutator_relLowerCentral_one_le N k (commElem_mem_commutator hm₂y hu₁x)
            exact (QuotientGroup.eq_one_iff _).mpr hmem
          simp only [map_mul, hr'', mul_one, commElem_mul_left, hc1, hc2]
          calc q (commElem m₁ x) * q (commElem m₂ y) * (q (commElem u₁ x) * q (commElem u₂ y))
              = q (commElem m₁ x) * (q (commElem m₂ y) * q (commElem u₁ x)) *
                  q (commElem u₂ y) := by simp [mul_assoc]
            _ = q (commElem m₁ x) * (q (commElem u₁ x) * q (commElem m₂ y)) *
                  q (commElem u₂ y) := by rw [hcomm21.eq]
            _ = q (commElem m₁ x) * q (commElem u₁ x) *
                  (q (commElem m₂ y) * q (commElem u₂ y)) := by simp [mul_assoc]
        have hr'' : (commElem (m₁ * u₁) x * commElem (m₂ * u₂) y)⁻¹ *
            (commElem m₁ x * commElem m₂ y * (commElem u₁ x * commElem u₂ y * r')) ∈ L :=
          QuotientGroup.eq.mp hq_eq.symm
        exact ⟨_, hr'', by group⟩
    have : Group.IsNilpotent P := hP.isNilpotent
    obtain ⟨n, hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp this
    obtain ⟨m₁, hm₁, m₂, hm₂, r, hr, hzeq⟩ := hind n
    have hrbot : r = 1 := by
      have hle : relLowerCentral N (n + 1) ≤ (⊤ : Subgroup P).lowerCentralSeries n :=
        (relLowerCentral_succ_le N n).trans (relLowerCentral_le_lowerCentralSeries N n)
      rw [hn] at hle
      exact Subgroup.mem_bot.mp (hle hr)
    exact ⟨m₁, hm₁, m₂, hm₂, by simpa [hrbot] using hzeq⟩
  · rintro _ ⟨m₁, hm₁, m₂, hm₂, rfl⟩
    exact Subgroup.mul_mem _
      (commElem_mem_commutator hm₁ (Subgroup.mem_top x))
      (commElem_mem_commutator hm₂ (Subgroup.mem_top y))

end CommutatorIdentities

section ProfiniteCommutator

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- For a closed subgroup `N` of a compact group `G`, `[N, x][N, y]` is compact. -/
theorem twoGenCommSet_isCompact_of_isClosed [CompactSpace G]
    (N : Subgroup G) (hN : IsClosed (N : Set G)) (x y : G) :
    IsCompact (twoGenCommSet (N : Set G) x y) := by
  have himg : twoGenCommSet (N : Set G) x y =
      (fun p : G × G ↦ commElem p.1 x * commElem p.2 y) '' ((N : Set G) ×ˢ (N : Set G)) := by
    ext z
    simp only [twoGenCommSet_def, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Prod.exists]
    exact ⟨fun ⟨a, ha, b, hb, hz⟩ ↦ ⟨a, b, ⟨ha, hb⟩, hz.symm⟩,
      fun ⟨a, b, ⟨ha, hb⟩, hz⟩ ↦ ⟨a, ha, b, hb, hz.symm⟩⟩
  rw [himg]
  refine (hN.isCompact.prod hN.isCompact).image ?_
  simp only [commElem_def]
  fun_prop

/-- For a closed subgroup `N` of a compact Hausdorff group `G`, `[N, x][N, y]` is closed. -/
theorem twoGenCommSet_isClosed_of_isClosed [CompactSpace G] [T2Space G]
    (N : Subgroup G) (hN : IsClosed (N : Set G)) (x y : G) :
    IsClosed (twoGenCommSet (N : Set G) x y) :=
  (twoGenCommSet_isCompact_of_isClosed N hN x y).isClosed

/-- **Segal's Lemma `\ref{xy}`**: If `N` is a closed normal subgroup of a 2-generated pro-$p$
group `G = closure ⟨x, y⟩`, then `[N, G] = [N, x][N, y]`. -/
theorem twoGenCommSet_eq_commutator
    {p : ℕ} [Fact p.Prime] [CompactSpace G] [TotallyDisconnectedSpace G]
    (hG : IsProP p G) {x y : G}
    (hgen : (Subgroup.closure ({x, y} : Set G)).topologicalClosure = ⊤)
    (N : Subgroup G) [N.Normal] (hN : IsClosed (N : Set G)) :
    ((⁅N, (⊤ : Subgroup G)⁆ : Subgroup G) : Set G) = twoGenCommSet (N : Set G) x y := by
  have hclosed : IsClosed (twoGenCommSet (N : Set G) x y) :=
    twoGenCommSet_isClosed_of_isClosed N hN x y
  apply Set.Subset.antisymm
  · intro z hz
    rw [← hclosed.closure_eq, mem_closure_iff_nhds]
    intro W hW
    have hW1 : (fun g : G ↦ z * g) ⁻¹' W ∈ nhds (1 : G) := by
      have hcont : Continuous (fun g : G ↦ z * g) := continuous_const.mul continuous_id
      refine hcont.continuousAt.preimage_mem_nhds ?_
      simpa using hW
    obtain ⟨V, ⟨hV1, hVopen⟩, hVW⟩ := (nhds_basis_opens (1 : G)).mem_iff.mp hW1
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hVopen hV1
    let P := G ⧸ U.toSubgroup
    let q : G →* P := QuotientGroup.mk' U.toSubgroup
    have hPfin : Finite P := Subgroup.quotient_finite_of_isOpen _ U.isOpen
    have hPp : IsPGroup p P := isProP_iff.mp hG U
    have hgenP : Subgroup.closure ({q x, q y} : Set P) = ⊤ := by
      have himg : q '' ({x, y} : Set G) = {q x, q y} := by simp [Set.image_insert_eq]
      rw [← himg]
      exact closure_image_eq_top_of_discreteTopology hgen QuotientGroup.continuous_mk
        (QuotientGroup.mk'_surjective U.toSubgroup)
    let M : Subgroup P := N.map q
    have hMnorm : M.Normal := Subgroup.Normal.map inferInstance q
      (QuotientGroup.mk'_surjective U.toSubgroup)
    have hqz : q z ∈ ⁅M, (⊤ : Subgroup P)⁆ := by
      have hmap : ⁅N, (⊤ : Subgroup G)⁆.map q ≤ ⁅M, (⊤ : Subgroup P)⁆ := by
        rw [Subgroup.map_commutator, Subgroup.map_top_of_surjective _
          (QuotientGroup.mk'_surjective U.toSubgroup)]
      exact hmap (Subgroup.mem_map_of_mem q hz)
    obtain ⟨m₁, hm₁, m₂, hm₂, hqz_eq⟩ :=
      (commutator_eq_twoGenCommSet_of_isPGroup hPp hgenP (N := M)).subset hqz
    obtain ⟨n₁, hn₁, rfl⟩ := Subgroup.mem_map.mp hm₁
    obtain ⟨n₂, hn₂, rfl⟩ := Subgroup.mem_map.mp hm₂
    let w := commElem n₁ x * commElem n₂ y
    refine ⟨w, ?_, ⟨n₁, hn₁, n₂, hn₂, rfl⟩⟩
    have hqw : q w = q z := by
      simp only [w, map_mul, map_commElem]
      exact hqz_eq.symm
    have hdiff : z⁻¹ * w ∈ U.toSubgroup := QuotientGroup.eq.mp hqw.symm
    have hmemW : z * (z⁻¹ * w) ∈ W := hVW (hU hdiff)
    simpa [mul_assoc] using hmemW
  · rintro _ ⟨n₁, hn₁, n₂, hn₂, rfl⟩
    exact Subgroup.mul_mem _
      (commElem_mem_commutator hn₁ (Subgroup.mem_top x))
      (commElem_mem_commutator hn₂ (Subgroup.mem_top y))

/-- **Closedness of `[N, G]` (Segal, Subsection 1.1)**: for any closed normal subgroup `N` of a
2-generated pro-$p$ group `G`, `[N, G]` is closed in `G`. -/
theorem isClosed_commutator_of_isClosed_normal
    {p : ℕ} [Fact p.Prime] [CompactSpace G] [TotallyDisconnectedSpace G]
    (hG : IsProP p G) {x y : G}
    (hgen : (Subgroup.closure ({x, y} : Set G)).topologicalClosure = ⊤)
    (N : Subgroup G) [N.Normal] (hN : IsClosed (N : Set G)) :
    IsClosed ((⁅N, (⊤ : Subgroup G)⁆ : Subgroup G) : Set G) := by
  rw [twoGenCommSet_eq_commutator hG hgen N hN]
  exact twoGenCommSet_isClosed_of_isClosed N hN x y

/-- Abelian-module specialization of Lemma `\ref{xy}`: for a closed abelian normal subgroup `M`
of `G = closure ⟨x, y⟩`, `[M, G]` equals `[M, x][M, y]`. -/
theorem commutator_abelian_normal_eq_twoGenCommSet
    {p : ℕ} [Fact p.Prime] [CompactSpace G] [TotallyDisconnectedSpace G]
    (hG : IsProP p G) {x y : G}
    (hgen : (Subgroup.closure ({x, y} : Set G)).topologicalClosure = ⊤)
    (M : Subgroup G) [M.Normal] (hM : IsClosed (M : Set G))
    (_hcomm : ∀ a ∈ M, ∀ b ∈ M, Commute a b) :
    ((⁅M, (⊤ : Subgroup G)⁆ : Subgroup G) : Set G) = twoGenCommSet (M : Set G) x y :=
  twoGenCommSet_eq_commutator hG hgen M hM

end ProfiniteCommutator

section FreeProPTwoCommutators

variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
/-- The canonical generators `genX p` and `genY p` topologically generate `F = freeProPTwo p`. -/
theorem topologicalClosure_closure_genX_genY :
    (Subgroup.closure ({genX p, genY p} : Set (freeProPTwo p))).topologicalClosure = ⊤ := by
  have hrange : Set.range (freeProP.of : Fin 2 → freeProPTwo p) = {genX p, genY p} := by
    ext z
    simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff,
      genX_def, genY_def]
    exact ⟨fun h ↦ h.imp Eq.symm Eq.symm, fun h ↦ h.imp Eq.symm Eq.symm⟩
  rw [← hrange]
  exact freeProP.topologicalClosure_closure_range_of_eq_top p (Fin 2)

/-- In `F = freeProPTwo p`, `D = [F, F]` is already closed without taking topological closure. -/
theorem derivedSubgroup_eq_commutator_top :
    derivedSubgroup p = ⁅(⊤ : Subgroup (freeProPTwo p)), (⊤ : Subgroup (freeProPTwo p))⁆ := by
  rw [derivedSubgroup_def]
  exact (isClosed_commutator_of_isClosed_normal (isProP_freeProP p (Fin 2))
    (topologicalClosure_closure_genX_genY p) ⊤ isClosed_univ).subgroup_topologicalClosure_eq

/-- Every element of `D` in `F = freeProPTwo p` has the form `[d₁, x] * [d₂, y]`. -/
theorem derivedSubgroup_coe_eq_twoGenCommSet :
    (derivedSubgroup p : Set (freeProPTwo p)) = twoGenCommSet Set.univ (genX p) (genY p) := by
  rw [derivedSubgroup_eq_commutator_top, ← Subgroup.coe_top]
  exact twoGenCommSet_eq_commutator (isProP_freeProP p (Fin 2))
    (topologicalClosure_closure_genX_genY p) ⊤ isClosed_univ

/-- In `F = freeProPTwo p`, `Q = [D₂, F]` is already closed without taking topological closure. -/
theorem centerByMetabelianKernel_eq_commutator :
    centerByMetabelianKernel p =
      ⁅secondDerivedSubgroup p, (⊤ : Subgroup (freeProPTwo p))⁆ := by
  rw [centerByMetabelianKernel_def]
  exact (isClosed_commutator_of_isClosed_normal (isProP_freeProP p (Fin 2))
    (topologicalClosure_closure_genX_genY p) (secondDerivedSubgroup p)
    (isClosed_secondDerivedSubgroup p)).subgroup_topologicalClosure_eq

/-- Every element of `Q` in `F = freeProPTwo p` has the form `[w₁, x] * [w₂, y]` with
`w₁, w₂ ∈ D₂`. -/
theorem centerByMetabelianKernel_coe_eq_twoGenCommSet :
    (centerByMetabelianKernel p : Set (freeProPTwo p)) =
      twoGenCommSet (secondDerivedSubgroup p : Set (freeProPTwo p)) (genX p) (genY p) := by
  rw [centerByMetabelianKernel_eq_commutator]
  exact twoGenCommSet_eq_commutator (isProP_freeProP p (Fin 2))
    (topologicalClosure_closure_genX_genY p) (secondDerivedSubgroup p)
    (isClosed_secondDerivedSubgroup p)

/-! ### 2. Normal Generation of `D` by `u = [y, x]` and Equation (`\ref{genD_2modQ}`) -/

/-- The derived subgroup `D` of `F = freeProPTwo p` is the closed normal closure of `u = [y, x]`. -/
theorem derivedSubgroup_eq_topologicalClosure_normalClosure_commU :
    derivedSubgroup p =
      (Subgroup.normalClosure ({commU p} : Set (freeProPTwo p))).topologicalClosure := by
  let N := (Subgroup.normalClosure ({commU p} : Set (freeProPTwo p))).topologicalClosure
  let _ : N.Normal := TauCeti.instNormal_topologicalClosure_normalClosure _
  have huN : commU p ∈ N :=
    Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure (Set.mem_singleton _))
  apply le_antisymm
  · rw [derivedSubgroup_def]
    refine Subgroup.topologicalClosure_commutator_le_of_forall_commutatorElement_mem
      (topologicalClosure_closure_genX_genY p) (Subgroup.isClosed_topologicalClosure _) ?_
    rintro a (rfl | rfl) b (rfl | rfl)
    · simp
    · have hconj : ⁅genY p, genX p⁆ =
          (genY p * genX p) * commU p * (genY p * genX p)⁻¹ := by
        simp [commU_def, commElem_def, commutatorElement_def, mul_assoc]
      have hyx : ⁅genY p, genX p⁆ ∈ N := by
        rw [hconj]
        exact ‹N.Normal›.conj_mem (commU p) huN (genY p * genX p)
      have hxy : ⁅genX p, genY p⁆ = ⁅genY p, genX p⁆⁻¹ := by
        simp [commutatorElement_def, mul_assoc]
      rw [hxy]
      exact N.inv_mem hyx
    · have hconj : ⁅genY p, genX p⁆ =
          (genY p * genX p) * commU p * (genY p * genX p)⁻¹ := by
        simp [commU_def, commElem_def, commutatorElement_def, mul_assoc]
      rw [hconj]
      exact ‹N.Normal›.conj_mem (commU p) huN (genY p * genX p)
    · simp
  · rw [Subgroup.topologicalClosure_normalClosure_le_iff (isClosed_derivedSubgroup p),
      Set.singleton_subset_iff, derivedSubgroup_eq_commutator_top]
    exact commElem_mem_commutator (Subgroup.mem_top (genY p)) (Subgroup.mem_top (genX p))

/-- **Segal's Equation (`\ref{genD_2modQ}`)**: in `F = freeProPTwo p`, `D₂ = [D, u] · Q`, i.e.,
every element of `D₂` is `[d, u] * q` for some `d ∈ D` and `q ∈ Q`. -/
theorem secondDerivedSubgroup_eq_comm_u_mul_Q :
    (secondDerivedSubgroup p : Set (freeProPTwo p)) =
      {z : freeProPTwo p | ∃ d ∈ derivedSubgroup p, ∃ q ∈ centerByMetabelianKernel p,
        z = commElem d (commU p) * q} := by
  let D := derivedSubgroup p
  let D₂ := secondDerivedSubgroup p
  let Q := centerByMetabelianKernel p
  let S : Set (freeProPTwo p) :=
    {z | ∃ d ∈ D, ∃ q ∈ Q, z = commElem d (commU p) * q}
  have hQ_eq : Q = ⁅D₂, (⊤ : Subgroup (freeProPTwo p))⁆ :=
    centerByMetabelianKernel_eq_commutator p
  have hcentral {w : freeProPTwo p} (hw : w ∈ D₂) (g : freeProPTwo p) :
      commElem w g ∈ Q := by
    rw [hQ_eq]
    exact commElem_mem_commutator hw (Subgroup.mem_top g)
  have huD : commU p ∈ D := by
    change commU p ∈ derivedSubgroup p
    rw [derivedSubgroup_eq_commutator_top]
    exact commElem_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hS_sub : S ⊆ (D₂ : Set (freeProPTwo p)) := by
    rintro _ ⟨d, hd, q, hq, rfl⟩
    have hc : commElem d (commU p) ∈ D₂ :=
      Subgroup.le_topologicalClosure _ (commElem_mem_commutator hd huD)
    exact D₂.mul_mem hc (centerByMetabelianKernel_le_secondDerivedSubgroup p hq)
  have hS_closed : IsClosed S := by
    have himg : S = (fun pair : freeProPTwo p × freeProPTwo p ↦
        commElem pair.1 (commU p) * pair.2) '' ((D : Set _) ×ˢ (Q : Set _)) := by
      ext z
      simp only [S, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Prod.exists]
      exact ⟨fun ⟨d, hd, q, hq, hz⟩ ↦ ⟨d, q, ⟨hd, hq⟩, hz.symm⟩,
        fun ⟨d, q, ⟨hd, hq⟩, hz⟩ ↦ ⟨d, hd, q, hq, hz.symm⟩⟩
    rw [himg]
    refine ((isClosed_derivedSubgroup p).isCompact.prod
      (isClosed_centerByMetabelianKernel p).isCompact).image ?_ |>.isClosed
    simp only [commElem_def]
    fun_prop
  -- `S` is a closed subgroup of `freeProPTwo p` containing `Q`.
  let H_S : Subgroup (freeProPTwo p) :=
    { carrier := S
      one_mem' := ⟨1, D.one_mem, 1, Q.one_mem, by simp⟩
      mul_mem' := by
        rintro a b ⟨d₁, hd₁, q₁, hq₁, rfl⟩ ⟨d₂, hd₂, q₂, hq₂, rfl⟩
        refine ⟨d₁ * d₂, D.mul_mem hd₁ hd₂, ?_⟩
        let π := QuotientGroup.mk' Q
        have hπ_eq :
            π (commElem d₁ (commU p) * q₁ * (commElem d₂ (commU p) * q₂)) =
            π (commElem (d₁ * d₂) (commU p)) := by
          have hq₁' : π q₁ = 1 := (QuotientGroup.eq_one_iff q₁).mpr hq₁
          have hq₂' : π q₂ = 1 := (QuotientGroup.eq_one_iff q₂).mpr hq₂
          have hc1 : commElem d₁ (commU p) ∈ D₂ :=
            Subgroup.le_topologicalClosure _ (commElem_mem_commutator hd₁ huD)
          have hc : π (commElem (commElem d₁ (commU p)) d₂) = 1 :=
            (QuotientGroup.eq_one_iff _).mpr (hcentral hc1 d₂)
          simp only [map_mul, hq₁', hq₂', mul_one, commElem_mul_left, hc]
        have hq' : (commElem (d₁ * d₂) (commU p))⁻¹ *
            (commElem d₁ (commU p) * q₁ * (commElem d₂ (commU p) * q₂)) ∈ Q :=
          QuotientGroup.eq.mp hπ_eq.symm
        exact ⟨_, hq', by group⟩
      inv_mem' := by
        rintro a ⟨d, hd, q, hq, rfl⟩
        refine ⟨d⁻¹, D.inv_mem hd, ?_⟩
        let π := QuotientGroup.mk' Q
        have hπ_eq :
            π ((commElem d (commU p) * q)⁻¹) = π (commElem d⁻¹ (commU p)) := by
          have hq' : π q = 1 := (QuotientGroup.eq_one_iff q).mpr hq
          have hc1 : commElem d (commU p) ∈ D₂ :=
            Subgroup.le_topologicalClosure _ (commElem_mem_commutator hd huD)
          have hc : π (commElem (commElem d (commU p))⁻¹ d⁻¹) = 1 :=
            (QuotientGroup.eq_one_iff _).mpr (hcentral (D₂.inv_mem hc1) d⁻¹)
          rw [commElem_inv_left d (commU p)]
          simp only [map_inv, map_mul, hq', hc, mul_one]
        have hq' : (commElem d⁻¹ (commU p))⁻¹ * (commElem d (commU p) * q)⁻¹ ∈ Q :=
          QuotientGroup.eq.mp hπ_eq.symm
        exact ⟨_, hq', by group⟩ }
  have hQ_le : Q ≤ H_S := fun q hq ↦ ⟨1, D.one_mem, q, hq, by simp⟩
  -- `K = {g | ∀ d ∈ D, [d, g] ∈ H_S}` is a closed normal subgroup containing `u`, hence `D ≤ K`.
  let K : Subgroup (freeProPTwo p) :=
    { carrier := {g | ∀ d ∈ D, commElem d g ∈ H_S}
      one_mem' := fun d _ ↦ by simp [H_S]
      mul_mem' := fun {g h} hg hh d hd ↦ by
        rw [commElem_mul_right]
        have hdg : commElem d g ∈ D₂ := hS_sub (hg d hd)
        exact H_S.mul_mem (H_S.mul_mem (hh d hd) (hg d hd)) (hQ_le (hcentral hdg h))
      inv_mem' := fun {g} hg d hd ↦ by
        rw [commElem_inv_right]
        have hdg : commElem d g ∈ D₂ := hS_sub (hg d hd)
        exact H_S.mul_mem (H_S.inv_mem (hg d hd)) (hQ_le (hcentral (D₂.inv_mem hdg) g⁻¹)) }
  have hK_norm : K.Normal := by
    refine ⟨fun g hg f d hd ↦ ?_⟩
    rw [commElem_conj_right, conj_eq_mul_commElem]
    have hd' : f⁻¹ * d * f ∈ D := by
      simpa [mul_assoc] using (instNormal_derivedSubgroup p).conj_mem d hd f⁻¹
    have hw : commElem (f⁻¹ * d * f) g ∈ H_S := hg _ hd'
    exact H_S.mul_mem hw (hQ_le (hcentral (hS_sub hw) f⁻¹))
  have hK_closed : IsClosed (K : Set (freeProPTwo p)) := by
    have hK_eq : (K : Set (freeProPTwo p)) =
        ⋂ d ∈ D, (fun g : freeProPTwo p ↦ commElem d g) ⁻¹' S := by
      ext g
      simp [K, H_S]
    rw [hK_eq]
    refine isClosed_biInter fun d _ ↦ hS_closed.preimage ?_
    simp only [commElem_def]
    fun_prop
  have huK : commU p ∈ K := fun d hd ↦ ⟨d, hd, 1, Q.one_mem, by simp⟩
  have hDK : D ≤ K := by
    change derivedSubgroup p ≤ K
    rw [derivedSubgroup_eq_topologicalClosure_normalClosure_commU p,
      Subgroup.topologicalClosure_normalClosure_le_iff hK_closed, Set.singleton_subset_iff]
    exact huK
  have hD₂_le : D₂ ≤ H_S := by
    refine Subgroup.topologicalClosure_minimal _ ?_ hS_closed
    rw [Subgroup.commutator_le]
    intro d hd g hg
    have heq : ⁅d, g⁆ = commElem d⁻¹ g⁻¹ := by simp [commElem_def, commutatorElement_def]
    rw [heq]
    exact hDK (D.inv_mem hg) d⁻¹ (D.inv_mem hd)
  exact Set.Subset.antisymm (fun z hz ↦ hD₂_le hz) hS_sub

end FreeProPTwoCommutators

/-! ### 3. Profinite $G$-Module Pro-$p$ Criterion (Segal, Lemma `\ref{prof}` / `[S]` Lemma 4.6) -/

section ProfiniteModuleCriterion

/-- Commutator `[a, g] = a⁻¹ * (g • a)` of `a : M` with an operator `g : G` on a multiplicative
`G`-module `M` (corresponding to `a(g - 1)` in additive notation). -/
def actionComm {G M : Type*} [Group G] [CommGroup M] [MulDistribMulAction G M]
    (a : M) (g : G) : M :=
  a⁻¹ * (g • a)

@[simp]
theorem actionComm_one_left {G M : Type*} [Group G] [CommGroup M] [MulDistribMulAction G M]
    (g : G) : actionComm (1 : M) g = 1 := by simp [actionComm]

@[simp]
theorem actionComm_one_right {G M : Type*} [Group G] [CommGroup M] [MulDistribMulAction G M]
    (a : M) : actionComm a (1 : G) = 1 := by simp [actionComm]

theorem actionComm_mul_left {G M : Type*} [Group G] [CommGroup M] [MulDistribMulAction G M]
    (a b : M) (g : G) : actionComm (a * b) g = actionComm a g * actionComm b g := by
  simp only [actionComm, smul_mul', mul_inv_rev]; ac_rfl

theorem actionComm_inv_left {G M : Type*} [Group G] [CommGroup M] [MulDistribMulAction G M]
    (a : M) (g : G) : actionComm a⁻¹ g = (actionComm a g)⁻¹ := by
  simp only [actionComm, smul_inv', mul_inv_rev, inv_inv]; ac_rfl

theorem actionComm_eq_one_iff {G M : Type*} [Group G] [CommGroup M] [MulDistribMulAction G M]
    (a : M) (g : G) : actionComm a g = 1 ↔ g • a = a := by
  simp [actionComm, inv_mul_eq_one, eq_comm]

/-- Continuous endomorphism `a ↦ a⁻¹ * (g • a)` of a topological `G`-module `M`. -/
def actionCommEnd {G M : Type*} [Group G] [TopologicalSpace G] [CommGroup M] [TopologicalSpace M]
    [IsTopologicalGroup M] [MulDistribMulAction G M] [ContinuousSMul G M] (g : G) :
    M →ₜ* M where
  toFun a := actionComm a g
  map_one' := actionComm_one_left g
  map_mul' a b := actionComm_mul_left a b g
  continuous_toFun := by simp only [actionComm]; fun_prop

/-- The centralizer subgroup `C_G(M) = {g : G | ∀ m : M, g • m = m}`. -/
def actionCentralizer (G M : Type*) [Group G] [CommGroup M] [MulDistribMulAction G M] :
    Subgroup G where
  carrier := {g : G | ∀ m : M, g • m = m}
  one_mem' m := one_smul G m
  mul_mem' {g h} hg hh m := by rw [mul_smul, hh m, hg m]
  inv_mem' {g} hg m := by have h := hg (g⁻¹ • m); rw [smul_inv_smul] at h; exact h.symm

instance instNormal_actionCentralizer (G M : Type*) [Group G] [CommGroup M]
    [MulDistribMulAction G M] : (actionCentralizer G M).Normal where
  conj_mem g hg x m := by rw [mul_smul, mul_smul, hg (x⁻¹ • m), smul_inv_smul]

theorem isClosed_actionCentralizer (G M : Type*) [Group G] [TopologicalSpace G]
    [CommGroup M] [TopologicalSpace M] [T2Space M]
    [MulDistribMulAction G M] [ContinuousSMul G M] :
    IsClosed (actionCentralizer G M : Set G) := by
  have heq : (actionCentralizer G M : Set G) = ⋂ m : M, {g : G | g • m = m} := by
    ext g; simp [actionCentralizer]
  rw [heq]
  exact isClosed_iInter fun m ↦ isClosed_eq (continuous_id.smul continuous_const) continuous_const

/-- In a finite commutative group `A` with an automorphism `σ` satisfying `σ ^ m = 1` and
`Nat.Coprime m (Nat.card A)`, every element `a : A` decomposes as `y * (z⁻¹ * σ z)` with
`σ y = y`. -/
theorem exists_fixed_mul_actionComm_mod
    {A : Type*} [CommGroup A] [Finite A] (σ : A ≃* A) {m : ℕ}
    (hm : ∀ a : A, (σ ^ m) a = a) (hcop : Nat.Coprime m (Nat.card A)) (a : A) :
    ∃ y z : A, σ y = y ∧ a = y * (z⁻¹ * σ z) := by
  let _ : Fintype A := Fintype.ofFinite A
  let d : ℤ := Nat.gcdA m (Nat.card A)
  let e : ℤ := Nat.gcdB m (Nat.card A)
  let S : A := ∏ j ∈ Finset.range m, (σ ^ j) a
  let Z : A := ∏ j ∈ Finset.range m, ((σ ^ j) a) ^ (j : ℤ)
  have hσ_succ : ∀ j : ℕ, σ ((σ ^ j) a) = (σ ^ (j + 1)) a := fun _ ↦ by rw [pow_succ']; rfl
  have hS_fix : σ S = S := by
    have h1 : (∏ j ∈ Finset.range m, (σ ^ j) a) * (σ ^ m) a =
        (∏ j ∈ Finset.range m, (σ ^ (j + 1)) a) * (σ ^ 0) a := by
      rw [← Finset.prod_range_succ (fun j ↦ (σ ^ j) a) m,
        Finset.prod_range_succ' (fun j ↦ (σ ^ j) a) m]
    have h0 : (σ ^ 0) a = a := rfl
    rw [hm a, h0] at h1
    have hσS : σ S = ∏ j ∈ Finset.range m, (σ ^ (j + 1)) a := by
      rw [map_prod]; exact Finset.prod_congr rfl fun j _ ↦ hσ_succ j
    rw [hσS]; exact (mul_right_cancel h1).symm
  have hZS : Z * a ^ (m : ℤ) = σ Z * S := by
    have h1 : (∏ j ∈ Finset.range m, ((σ ^ j) a) ^ (j : ℤ)) * ((σ ^ m) a) ^ (m : ℤ) =
        (∏ j ∈ Finset.range m, ((σ ^ (j + 1)) a) ^ ((j + 1 : ℕ) : ℤ)) *
          ((σ ^ 0) a) ^ ((0 : ℕ) : ℤ) := by
      rw [← Finset.prod_range_succ (fun j ↦ ((σ ^ j) a) ^ (j : ℤ)) m,
        Finset.prod_range_succ' (fun j ↦ ((σ ^ j) a) ^ (j : ℤ)) m]
    rw [hm a, Nat.cast_zero, zpow_zero, mul_one] at h1
    have h2 : (∏ j ∈ Finset.range m, ((σ ^ (j + 1)) a) ^ ((j + 1 : ℕ) : ℤ)) = σ Z * σ S := by
      have hprod : (∏ j ∈ Finset.range m, ((σ ^ (j + 1)) a) ^ ((j + 1 : ℕ) : ℤ)) =
          (∏ j ∈ Finset.range m, ((σ ^ (j + 1)) a) ^ (j : ℤ)) *
            (∏ j ∈ Finset.range m, (σ ^ (j + 1)) a) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ ↦ by rw [Nat.cast_add_one, zpow_add_one]
      rw [hprod]; congr 1
      · rw [map_prod]; exact Finset.prod_congr rfl fun j _ ↦ by rw [map_zpow, hσ_succ]
      · rw [map_prod]; exact Finset.prod_congr rfl fun j _ ↦ (hσ_succ j).symm
    rw [h1, h2, hS_fix]
  have hSZ : S * (Z⁻¹ * σ Z) = a ^ (m : ℤ) := by
    calc S * (Z⁻¹ * σ Z) = Z⁻¹ * (σ Z * S) := by ac_rfl
      _ = Z⁻¹ * (Z * a ^ (m : ℤ)) := by rw [hZS]
      _ = a ^ (m : ℤ) := inv_mul_cancel_left Z _
  refine ⟨S ^ d, Z ^ d, by rw [map_zpow, hS_fix], ?_⟩
  have hbez : (m : ℤ) * d + (Nat.card A : ℤ) * e = 1 := by
    have h := Nat.gcd_eq_gcd_ab m (Nat.card A)
    rw [hcop.gcd_eq_one, Nat.cast_one] at h; exact h.symm
  have hkill : a ^ ((Nat.card A : ℤ) * e) = 1 := by
    rw [zpow_mul, zpow_natCast, Nat.card_eq_fintype_card, pow_card_eq_one, one_zpow]
  calc a = a ^ (1 : ℤ) := (zpow_one a).symm
    _ = a ^ ((m : ℤ) * d + (Nat.card A : ℤ) * e) := by rw [hbez]
    _ = a ^ ((m : ℤ) * d) * a ^ ((Nat.card A : ℤ) * e) := zpow_add a _ _
    _ = a ^ ((m : ℤ) * d) := by rw [hkill, mul_one]
    _ = (a ^ (m : ℤ)) ^ d := zpow_mul a (m : ℤ) d
    _ = (S * (Z⁻¹ * σ Z)) ^ d := by rw [hSZ]
    _ = S ^ d * (Z⁻¹ * σ Z) ^ d := mul_zpow S _ d
    _ = S ^ d * (Z⁻¹ ^ d * (σ Z) ^ d) := by rw [(Commute.all Z⁻¹ (σ Z)).mul_zpow]
    _ = S ^ d * ((Z ^ d)⁻¹ * σ (Z ^ d)) := by rw [inv_zpow, map_zpow]

/-- If `proPKernel p R = ⊤` for a commutative profinite group `R`, then `p` does not divide
`Nat.card (R ⧸ W.toSubgroup)` for any open normal subgroup `W : OpenNormalSubgroup R`. -/
theorem not_prime_dvd_card_quotient_of_proPKernel_eq_top
    {p : ℕ} [Fact p.Prime] {R : Type*} [CommGroup R] [TopologicalSpace R]
    [IsTopologicalGroup R] [CompactSpace R]
    (hR : proPKernel p R = ⊤) (W : OpenNormalSubgroup R) :
    ¬ p ∣ Nat.card (R ⧸ W.toSubgroup) := by
  intro hdvd
  let Q := R ⧸ W.toSubgroup
  let _ : Finite Q := Subgroup.quotient_finite_of_isOpen _ W.isOpen
  let _ : Fintype Q := Fintype.ofFinite Q
  let S : Sylow p Q := default
  let m := S.toSubgroup.index
  let φ : Q →* Q := powMonoidHom m
  have hφ_p : IsPGroup p φ.range := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp S.isPGroup
    rintro ⟨_, x, rfl⟩
    refine ⟨k, Subtype.ext ?_⟩
    change (x ^ m) ^ (p ^ k) = 1
    rw [← hk, ← pow_mul, Subgroup.index_mul_card S.toSubgroup, Nat.card_eq_fintype_card,
      pow_card_eq_one]
  have hS_dvd : p ∣ Nat.card S.toSubgroup := by
    rw [← Subgroup.index_mul_card S.toSubgroup] at hdvd
    exact ((Fact.out : p.Prime).dvd_mul.mp hdvd).resolve_left S.not_dvd_index
  have hS_nontriv : Nontrivial S.toSubgroup :=
    Finite.one_lt_card_iff_nontrivial.mp
      ((Fact.out : p.Prime).one_lt.trans_le (Nat.le_of_dvd Nat.card_pos hS_dvd))
  obtain ⟨s, hs_ne⟩ := exists_ne (1 : S.toSubgroup)
  have hφ_nontriv : Nontrivial φ.range := by
    refine ⟨⟨⟨φ (s : Q), ⟨(s : Q), rfl⟩⟩, 1, fun h1 ↦ ?_⟩⟩
    have hsm : s ^ m = 1 := Subtype.ext (congrArg (Subtype.val : φ.range → Q) h1)
    obtain ⟨j, hj⟩ := S.isPGroup s
    obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Fact.out).mp (orderOf_dvd_of_pow_eq_one hj)
    have hi_ne : i ≠ 0 := fun hi0 ↦ hs_ne (orderOf_eq_one_iff.mp (by rwa [hi0, pow_zero] at hi))
    have hp_dvd_m : p ∣ m := by
      calc p = p ^ 1 := (pow_one p).symm
        _ ∣ p ^ i := pow_dvd_pow p (Nat.one_le_iff_ne_zero.mpr hi_ne)
        _ = orderOf s := hi.symm
        _ ∣ m := orderOf_dvd_of_pow_eq_one hsm
    exact S.not_dvd_index hp_dvd_m
  let e : (Q ⧸ φ.ker) ≃* φ.range := QuotientGroup.quotientKerEquivRange φ
  have hQφ_p : IsPGroup p (Q ⧸ φ.ker) := IsPGroup.of_equiv hφ_p e.symm
  have hQφ_nontriv : Nontrivial (Q ⧸ φ.ker) := Equiv.nontrivial e.toEquiv
  let _ : DiscreteTopology Q := by
    refine discreteTopology_of_isOpen_singleton_one
      ((QuotientGroup.isQuotientMap_mk W.toSubgroup).isOpen_preimage.mp ?_)
    have hpre : (QuotientGroup.mk : R → Q) ⁻¹' {1} = (W.toSubgroup : Set R) := by
      ext x; simp [QuotientGroup.eq_one_iff]
    rw [hpre]; exact W.isOpen
  let π : R →* Q ⧸ φ.ker := (QuotientGroup.mk' φ.ker).comp (QuotientGroup.mk' W.toSubgroup)
  have hπ_cont : Continuous π :=
    QuotientGroup.continuous_mk.comp (QuotientGroup.continuous_mk (N := W.toSubgroup))
  have hπ_surj : Function.Surjective π :=
    (QuotientGroup.mk'_surjective φ.ker).comp (QuotientGroup.mk'_surjective W.toSubgroup)
  have hle : proPKernel p R ≤ π.ker := proPKernel_le_ker hQφ_p.isProP π hπ_cont
  rw [hR] at hle
  obtain ⟨z, hz_ne⟩ := exists_ne (1 : Q ⧸ φ.ker)
  obtain ⟨r, rfl⟩ := hπ_surj z
  exact hz_ne (hle (Subgroup.mem_top r))

/-- If `proPKernel p R = ⊤` for a commutative profinite group `R`, then `x ↦ x ^ p` is
surjective on `R`. -/
theorem pow_prime_surjective_of_proPKernel_eq_top
    {p : ℕ} [Fact p.Prime] {R : Type*} [CommGroup R] [TopologicalSpace R]
    [IsTopologicalGroup R] [CompactSpace R] [TotallyDisconnectedSpace R]
    (hR : proPKernel p R = ⊤) (a : R) :
    ∃ c : R, c ^ p = a := by
  let F : OpenNormalSubgroup R → Set R := fun W ↦
    {c : R | ((c ^ p : R) : R ⧸ W.toSubgroup) = (a : R ⧸ W.toSubgroup)}
  have hF_closed (W : OpenNormalSubgroup R) : IsClosed (F W) := by
    have _ : DiscreteTopology (R ⧸ W.toSubgroup) := by
      refine discreteTopology_of_isOpen_singleton_one
        ((QuotientGroup.isQuotientMap_mk W.toSubgroup).isOpen_preimage.mp ?_)
      have hpre : (QuotientGroup.mk : R → R ⧸ W.toSubgroup) ⁻¹' {1} = (W.toSubgroup : Set R) := by
        ext x
        simp [QuotientGroup.eq_one_iff]
      rw [hpre]
      exact W.isOpen
    exact isClosed_singleton.preimage
      ((QuotientGroup.continuous_mk (N := W.toSubgroup)).comp (continuous_pow p))
  have hF_nonempty (W : OpenNormalSubgroup R) : (F W).Nonempty := by
    let Q := R ⧸ W.toSubgroup
    let _ : Finite Q := Subgroup.quotient_finite_of_isOpen _ W.isOpen
    let _ : Fintype Q := Fintype.ofFinite Q
    have hndvd : ¬ p ∣ Nat.card Q := not_prime_dvd_card_quotient_of_proPKernel_eq_top hR W
    have hcop : Nat.Coprime p (Nat.card Q) := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hndvd
    let d : ℤ := Nat.gcdA p (Nat.card Q)
    let e : ℤ := Nat.gcdB p (Nat.card Q)
    have hbez : (p : ℤ) * d + (Nat.card Q : ℤ) * e = 1 := by
      have h := Nat.gcd_eq_gcd_ab p (Nat.card Q)
      rw [hcop.gcd_eq_one, Nat.cast_one] at h; exact h.symm
    obtain ⟨c, hc⟩ := QuotientGroup.mk'_surjective W.toSubgroup ((a : Q) ^ d)
    refine ⟨c, ?_⟩
    change ((c ^ p : R) : Q) = (a : Q)
    rw [QuotientGroup.mk_pow, ← QuotientGroup.mk'_apply, hc, ← zpow_natCast, ← zpow_mul, mul_comm d]
    have hkill : (a : Q) ^ ((Nat.card Q : ℤ) * e) = 1 := by
      rw [zpow_mul, zpow_natCast, Nat.card_eq_fintype_card, pow_card_eq_one, one_zpow]
    calc (a : Q) ^ ((p : ℤ) * d)
        = (a : Q) ^ ((p : ℤ) * d) * (a : Q) ^ ((Nat.card Q : ℤ) * e) := by rw [hkill, mul_one]
      _ = (a : Q) ^ ((p : ℤ) * d + (Nat.card Q : ℤ) * e) := (zpow_add _ _ _).symm
      _ = (a : Q) := by rw [hbez, zpow_one]
  have hdir : Directed (· ⊇ ·) F := by
    intro W₁ W₂
    refine ⟨W₁ ⊓ W₂, ?_, ?_⟩
    · intro c (hc : ((c ^ p : R) : R ⧸ (W₁ ⊓ W₂).toSubgroup) = (a : R ⧸ (W₁ ⊓ W₂).toSubgroup))
      change ((c ^ p : R) : R ⧸ W₁.toSubgroup) = (a : R ⧸ W₁.toSubgroup)
      simpa using congrArg (QuotientGroup.mapOfLE inf_le_left) hc
    · intro c (hc : ((c ^ p : R) : R ⧸ (W₁ ⊓ W₂).toSubgroup) = (a : R ⧸ (W₁ ⊓ W₂).toSubgroup))
      change ((c ^ p : R) : R ⧸ W₂.toSubgroup) = (a : R ⧸ W₂.toSubgroup)
      simpa using congrArg (QuotientGroup.mapOfLE inf_le_right) hc
  obtain ⟨c₀, hc₀⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F hdir
    hF_nonempty (fun W ↦ (hF_closed W).isCompact) hF_closed
  refine ⟨c₀, ?_⟩
  rw [← mul_inv_eq_one]
  apply Subgroup.eq_one_of_mem_iInf_openNormalSubgroup
  intro W
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one]
  exact Set.mem_iInter.mp hc₀ W

/-- Compactness lifting of `exists_fixed_mul_actionComm_mod` to a closed `G`-invariant subgroup
`N ≤ M` whenever finite quotients of `(Subgroup.zpowers (g : G ⧸ C)).topologicalClosure` and
`N` have coprime orders. -/
theorem exists_fixed_mul_actionComm_of_coprime_quotients
    {G M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G]
    [CommGroup M] [TopologicalSpace M] [IsTopologicalGroup M]
    [CompactSpace M] [TotallyDisconnectedSpace M]
    [MulDistribMulAction G M] [ContinuousSMul G M]
    {g : G} {N : Subgroup M} (hN_closed : IsClosed (N : Set M))
    (hN_inv : ∀ g' : G, ∀ x ∈ N, g' • x ∈ N)
    (hcop : ∀ (U : OpenNormalSubgroup N)
      (V : OpenNormalSubgroup
        (Subgroup.zpowers (g : G ⧸ actionCentralizer G M)).topologicalClosure),
      Nat.Coprime
        (Nat.card
          ((Subgroup.zpowers (g : G ⧸ actionCentralizer G M)).topologicalClosure ⧸
            V.toSubgroup))
        (Nat.card (N ⧸ U.toSubgroup)))
    (a : N) :
    ∃ y z : N, g • (y : M) = (y : M) ∧ (a : M) = (y : M) * actionComm (z : M) g := by
  classical
  let _ : CompactSpace N := isCompact_iff_compactSpace.mp hN_closed.isCompact
  let _ : MulDistribMulAction G N :=
    { smul := fun g' x ↦ ⟨g' • (x : M), hN_inv g' x.1 x.2⟩
      one_smul := fun x ↦ Subtype.ext (one_smul G (x : M))
      mul_smul := fun g₁ g₂ x ↦ Subtype.ext (mul_smul g₁ g₂ (x : M))
      smul_mul := fun g' x y ↦ Subtype.ext (smul_mul' g' (x : M) (y : M))
      smul_one := fun g' ↦ Subtype.ext (smul_one g') }
  let _ : ContinuousSMul G N :=
    ⟨continuous_induced_rng.mpr
      (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))⟩
  let C := actionCentralizer G M
  let _ : C.Normal := instNormal_actionCentralizer G M
  let _ : IsClosed (C : Set G) := isClosed_actionCentralizer G M
  let H := G ⧸ C
  let gh : H := (g : H)
  let K_g : Subgroup H := (Subgroup.zpowers gh).topologicalClosure
  have hK_closed : IsClosed (K_g : Set H) := Subgroup.isClosed_topologicalClosure _
  let _ : CompactSpace K_g := isCompact_iff_compactSpace.mp hK_closed.isCompact
  let hsmul : H → N → N := fun h x ↦
    Quotient.liftOn' h (fun g' : G ↦ g' • x) fun g₁ g₂ hrel ↦ Subtype.ext <| by
      rw [QuotientGroup.leftRel_apply] at hrel
      calc g₁ • (x : M) = g₁ • ((g₁⁻¹ * g₂) • (x : M)) := by rw [hrel x.1]
        _ = g₁ • (g₁⁻¹ • (g₂ • (x : M))) := by rw [mul_smul]
        _ = g₂ • (x : M) := smul_inv_smul g₁ _
  have hhsmul_cont : Continuous (fun p : H × N ↦ hsmul p.1 p.2) := by
    let π_GN : G × N → H × N := Prod.map QuotientGroup.mk id
    have hπ_cont : Continuous π_GN := QuotientGroup.continuous_mk.prodMap continuous_id
    have hπ_surj : Function.Surjective π_GN :=
      QuotientGroup.mk_surjective.prodMap Function.surjective_id
    have hqm : Topology.IsQuotientMap π_GN :=
      hπ_cont.isClosedMap.isQuotientMap hπ_cont hπ_surj
    refine hqm.continuous_iff.mpr ?_
    change Continuous (fun p : G × N ↦ p.1 • p.2)
    exact continuous_smul
  let _ : MulDistribMulAction K_g N :=
    { smul := fun k x ↦ hsmul (k : H) x
      one_smul := fun x ↦ one_smul G x
      mul_smul := fun k₁ k₂ x ↦ by
        obtain ⟨g₁, hg₁⟩ := QuotientGroup.mk'_surjective C (k₁ : H)
        obtain ⟨g₂, hg₂⟩ := QuotientGroup.mk'_surjective C (k₂ : H)
        change hsmul ((k₁ : H) * (k₂ : H)) x = hsmul (k₁ : H) (hsmul (k₂ : H) x)
        rw [← hg₁, ← hg₂, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
          ← QuotientGroup.mk_mul]
        exact mul_smul g₁ g₂ x
      smul_mul := fun k x y ↦ by
        obtain ⟨g', hg'⟩ := QuotientGroup.mk'_surjective C (k : H)
        change hsmul (k : H) (x * y) = hsmul (k : H) x * hsmul (k : H) y
        rw [← hg', QuotientGroup.mk'_apply]
        exact smul_mul' g' x y
      smul_one := fun k ↦ by
        obtain ⟨g', hg'⟩ := QuotientGroup.mk'_surjective C (k : H)
        change hsmul (k : H) 1 = 1
        rw [← hg', QuotientGroup.mk'_apply]
        exact smul_one g' }
  let _ : ContinuousSMul K_g N :=
    ⟨hhsmul_cont.comp (continuous_subtype_val.prodMap continuous_id)⟩
  let F : OpenNormalSubgroup N → Set (N × N) := fun U ↦
    {p : N × N | ((g • p.1 : N) : N ⧸ U.toSubgroup) = (p.1 : N ⧸ U.toSubgroup) ∧
      ((p.1 * ⟨actionComm (p.2 : M) g,
        N.mul_mem (N.inv_mem p.2.2) (hN_inv g p.2.1 p.2.2)⟩ : N) : N ⧸ U.toSubgroup) =
        (a : N ⧸ U.toSubgroup)}
  have hdisc (U : OpenNormalSubgroup N) : DiscreteTopology (N ⧸ U.toSubgroup) := by
    refine discreteTopology_of_isOpen_singleton_one
      ((QuotientGroup.isQuotientMap_mk U.toSubgroup).isOpen_preimage.mp ?_)
    have hpre : (QuotientGroup.mk : N → N ⧸ U.toSubgroup) ⁻¹' {1} = (U.toSubgroup : Set N) := by
      ext x
      simp [QuotientGroup.eq_one_iff]
    rw [hpre]
    exact U.isOpen
  have hF_closed (U : OpenNormalSubgroup N) : IsClosed (F U) := by
    have _ := hdisc U
    let qU := QuotientGroup.continuous_mk (N := U.toSubgroup)
    have h1 : IsClosed {p : N × N | ((g • p.1 : N) : N ⧸ U.toSubgroup) =
        (p.1 : N ⧸ U.toSubgroup)} :=
      isClosed_eq (qU.comp ((continuous_const_smul g).comp continuous_fst))
        (qU.comp continuous_fst)
    have hcomm_cont : Continuous (fun y : N ↦ (⟨actionComm (y : M) g,
        N.mul_mem (N.inv_mem y.2) (hN_inv g y.1 y.2)⟩ : N)) := by
      refine continuous_induced_rng.mpr ?_
      change Continuous (fun y : N ↦ (y : M)⁻¹ * (g • (y : M)))
      exact (continuous_subtype_val.inv).mul
        ((continuous_const_smul g).comp continuous_subtype_val)
    have h2 : IsClosed {p : N × N | ((p.1 * ⟨actionComm (p.2 : M) g,
        N.mul_mem (N.inv_mem p.2.2) (hN_inv g p.2.1 p.2.2)⟩ : N) : N ⧸ U.toSubgroup) =
        (a : N ⧸ U.toSubgroup)} :=
      isClosed_eq
        (qU.comp (continuous_fst.mul (hcomm_cont.comp continuous_snd))) continuous_const
    exact h1.inter h2
  have hF_nonempty (U : OpenNormalSubgroup N) : (F U).Nonempty := by
    have hnhds : (fun p : K_g × N ↦ p.1 • p.2) ⁻¹' (U.toSubgroup : Set N) ∈
        nhds ((1 : K_g), (1 : N)) := by
      refine ContinuousAt.preimage_mem_nhds continuous_smul.continuousAt ?_
      rw [one_smul]
      exact U.isOpen.mem_nhds U.toSubgroup.one_mem
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
    obtain ⟨S_K, hSK, S_N, hSN, hsub⟩ := hnhds
    obtain ⟨O_K, hOK_sub, hOK_open, h1_OK⟩ := mem_nhds_iff.mp hSK
    obtain ⟨O_N, hON_sub, hON_open, h1_ON⟩ := mem_nhds_iff.mp hSN
    obtain ⟨V_K, hVK⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hOK_open h1_OK
    obtain ⟨V_N, hVN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hON_open h1_ON
    let W0 : Subgroup N := ⨅ k : K_g, U.toSubgroup.comap (MulDistribMulAction.toMonoidHom N k)
    have hW0_le : W0 ≤ U.toSubgroup := fun _ hn ↦ by simpa using Subgroup.mem_iInf.mp hn 1
    have hW0_inv : ∀ k : K_g, ∀ n ∈ W0, k • n ∈ W0 := by
      intro k n hn
      refine Subgroup.mem_iInf.mpr fun k' ↦ ?_
      change k' • (k • n) ∈ U.toSubgroup
      rw [← mul_smul]
      exact Subgroup.mem_iInf.mp hn (k' * k)
    have _ : Finite (K_g ⧸ V_K.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ V_K.isOpen
    let _ : Fintype (K_g ⧸ V_K.toSubgroup) := Fintype.ofFinite _
    let T : Finset K_g := Finset.univ.image (Quotient.out : K_g ⧸ V_K.toSubgroup → K_g)
    let W_open : Subgroup N :=
      ⨅ t ∈ T, V_N.toSubgroup.comap (MulDistribMulAction.toMonoidHom N t)
    have hW_open : IsOpen (W_open : Set N) := by
      have hcoe : ((W_open : Subgroup N) : Set N) =
          ⋂ t ∈ T, (MulDistribMulAction.toMonoidHom N t) ⁻¹' (V_N.toSubgroup : Set N) := by
        ext n
        simp [W_open]
      rw [hcoe]
      exact T.finite_toSet.isOpen_biInter fun t _ ↦ V_N.isOpen.preimage (continuous_const_smul t)
    have hW_open_le : W_open ≤ W0 := by
      intro n hn
      refine Subgroup.mem_iInf.mpr fun k ↦ ?_
      let qk : K_g ⧸ V_K.toSubgroup := (k : K_g ⧸ V_K.toSubgroup)
      let t : K_g := qk.out
      have htT : t ∈ T := Finset.mem_image_of_mem _ (Finset.mem_univ qk)
      have htk : (t : K_g ⧸ V_K.toSubgroup) = (k : K_g ⧸ V_K.toSubgroup) := Quotient.out_eq' qk
      have hv_mem : k * t⁻¹ ∈ V_K.toSubgroup := by
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, htk,
          mul_inv_cancel]
      have htn : t • n ∈ V_N.toSubgroup :=
        Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hn t) htT
      have hkn : k • n = (k * t⁻¹) • (t • n) := by
        calc k • n = ((k * t⁻¹) * t) • n := by simp
          _ = (k * t⁻¹) • (t • n) := mul_smul (k * t⁻¹) t n
      change k • n ∈ U.toSubgroup
      rw [hkn]
      exact hsub (Set.mk_mem_prod (hOK_sub (hVK hv_mem)) (hON_sub (hVN htn)))
    let W : OpenNormalSubgroup N :=
      { toOpenSubgroup := ⟨W0, Subgroup.isOpen_mono hW_open_le hW_open⟩
        isNormal' := inferInstance }
    let Q := N ⧸ W.toSubgroup
    have _ : Finite Q := Subgroup.quotient_finite_of_isOpen _ W.isOpen
    have _ := hdisc W
    have hW_map (k : K_g) :
        W.toSubgroup.map (MulDistribMulAction.toMonoidHom N k) = W.toSubgroup := by
      refine le_antisymm (fun _ ⟨n, hn, hEq⟩ ↦ hEq ▸ hW0_inv k n hn) fun n hn ↦ ?_
      refine ⟨k⁻¹ • n, hW0_inv k⁻¹ n hn, ?_⟩
      change k • (k⁻¹ • n) = n
      exact smul_inv_smul k n
    let σ_of (k : K_g) : Q ≃* Q :=
      QuotientGroup.congr W.toSubgroup W.toSubgroup
        (MulDistribMulAction.toMulEquiv N k) (hW_map k)
    have hσ_mk (k : K_g) (n : N) :
        σ_of k (QuotientGroup.mk' W.toSubgroup n) = QuotientGroup.mk' W.toSubgroup (k • n) :=
      QuotientGroup.congr_mk' _ _ _ _ n
    have hσ_mul (k₁ k₂ : K_g) (q : Q) : σ_of (k₁ * k₂) q = σ_of k₁ (σ_of k₂ q) := by
      obtain ⟨n, rfl⟩ := QuotientGroup.mk'_surjective W.toSubgroup q
      rw [hσ_mk, hσ_mk, hσ_mk, mul_smul]
    let Ker : Subgroup K_g :=
      { carrier := {k : K_g | ∀ q : Q, σ_of k q = q}
        mul_mem' := fun hk₁ hk₂ q ↦ by rw [hσ_mul, hk₂, hk₁]
        one_mem' := fun q ↦ by
          obtain ⟨n, rfl⟩ := QuotientGroup.mk'_surjective W.toSubgroup q
          rw [hσ_mk, one_smul]
        inv_mem' := fun {k} hk q ↦ by
          have h := hk (σ_of k⁻¹ q)
          rw [← hσ_mul, mul_inv_cancel] at h
          obtain ⟨n, rfl⟩ := QuotientGroup.mk'_surjective W.toSubgroup q
          rw [hσ_mk, one_smul] at h
          exact h.symm }
    let rep (q : Q) : N := Classical.choose (QuotientGroup.mk'_surjective W.toSubgroup q)
    have hrep (q : Q) : QuotientGroup.mk' W.toSubgroup (rep q) = q :=
      Classical.choose_spec (QuotientGroup.mk'_surjective W.toSubgroup q)
    have hKer_open : IsOpen (Ker : Set K_g) := by
      have heq : (Ker : Set K_g) =
          ⋂ q : Q, {k : K_g | QuotientGroup.mk' W.toSubgroup (k • rep q) = q} := by
        ext k
        simp only [Set.mem_iInter, Set.mem_ofPred_eq, Ker]
        refine ⟨fun hk q ↦ ?_, fun hq q ↦ ?_⟩
        · rw [← hσ_mk, hrep]
          exact hk q
        · conv_lhs => rw [← hrep q]
          rw [hσ_mk]
          exact hq q
      rw [heq]
      refine isOpen_iInter_of_finite fun q ↦ (isOpen_discrete ({q} : Set Q)).preimage
        ((QuotientGroup.continuous_mk (N := W.toSubgroup)).comp
          (continuous_id.smul continuous_const))
    obtain ⟨V_Ker, hVKer⟩ :=
      ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hKer_open Ker.one_mem
    let k_g : K_g := ⟨gh, Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers gh)⟩
    let m := Nat.card (K_g ⧸ V_Ker.toSubgroup)
    have _ : Finite (K_g ⧸ V_Ker.toSubgroup) :=
      Subgroup.quotient_finite_of_isOpen _ V_Ker.isOpen
    let _ : Fintype (K_g ⧸ V_Ker.toSubgroup) := Fintype.ofFinite _
    have hkm : k_g ^ m ∈ Ker := by
      refine hVKer ?_
      change k_g ^ m ∈ V_Ker.toSubgroup
      dsimp [m]
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, Nat.card_eq_fintype_card]
      exact pow_card_eq_one
    have hm_fix : ∀ q : Q, ((σ_of k_g) ^ m) q = q := by
      have hpow_eq : ∀ j : ℕ, ∀ q : Q, ((σ_of k_g) ^ j) q = σ_of (k_g ^ j) q := by
        intro j
        induction j with
        | zero =>
          intro q
          obtain ⟨n, rfl⟩ := QuotientGroup.mk'_surjective W.toSubgroup q
          rw [pow_zero, pow_zero, hσ_mk, one_smul]
          rfl
        | succ j ih =>
          intro q
          rw [pow_succ', pow_succ']
          exact (congrArg (σ_of k_g) (ih q)).trans (hσ_mul k_g (k_g ^ j) q).symm
      intro q
      rw [hpow_eq]
      exact hkm q
    obtain ⟨yQ, zQ, hyQ, haQ⟩ :=
      exists_fixed_mul_actionComm_mod (σ_of k_g) hm_fix (hcop W V_Ker) (a : Q)
    obtain ⟨yN, hyN⟩ := QuotientGroup.mk'_surjective W.toSubgroup yQ
    obtain ⟨zN, hzN⟩ := QuotientGroup.mk'_surjective W.toSubgroup zQ
    refine ⟨(yN, zN), ?_, ?_⟩
    · rw [← mul_inv_eq_one, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
        QuotientGroup.eq_one_iff]
      refine hW0_le ?_
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one]
      have hσy : σ_of k_g (QuotientGroup.mk' W.toSubgroup yN) =
          QuotientGroup.mk' W.toSubgroup yN := by rw [hyN, hyQ]
      rw [hσ_mk] at hσy
      exact hσy
    · rw [← mul_inv_eq_one, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
        QuotientGroup.eq_one_iff]
      refine hW0_le ?_
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one]
      have haW : (a : Q) = ((yN * ⟨actionComm (zN : M) g,
          N.mul_mem (N.inv_mem zN.2) (hN_inv g zN.1 zN.2)⟩ : N) : Q) := by
        rw [haQ, ← hyN, ← hzN, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
          QuotientGroup.mk_mul]
        congr 1
      exact haW.symm
  have hdir : Directed (· ⊇ ·) F := by
    intro U₁ U₂
    refine ⟨U₁ ⊓ U₂, ?_, ?_⟩
    · rintro ⟨y, z⟩ ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · have h1' := congrArg (QuotientGroup.mapOfLE inf_le_left) h1
        simpa using h1'
      · have h2' := congrArg (QuotientGroup.mapOfLE inf_le_left) h2
        simpa using h2'
    · rintro ⟨y, z⟩ ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · have h1' := congrArg (QuotientGroup.mapOfLE inf_le_right) h1
        simpa using h1'
      · have h2' := congrArg (QuotientGroup.mapOfLE inf_le_right) h2
        simpa using h2'
  obtain ⟨⟨y₀, z₀⟩, hyz₀⟩ :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F hdir
      hF_nonempty (fun U ↦ (hF_closed U).isCompact) hF_closed
  refine ⟨y₀, z₀, ?_, ?_⟩
  · have hy1 : (g • y₀) * y₀⁻¹ = 1 := by
      apply Subgroup.eq_one_of_mem_iInf_openNormalSubgroup
      intro U
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one]
      exact (Set.mem_iInter.mp hyz₀ U).1
    exact congrArg Subtype.val (mul_inv_eq_one.mp hy1)
  · have ha1 : (y₀ * ⟨actionComm (z₀ : M) g,
        N.mul_mem (N.inv_mem z₀.2) (hN_inv g z₀.1 z₀.2)⟩) * a⁻¹ = 1 := by
      apply Subgroup.eq_one_of_mem_iInf_openNormalSubgroup
      intro U
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one]
      exact (Set.mem_iInter.mp hyz₀ U).2
    exact (congrArg Subtype.val (mul_inv_eq_one.mp ha1)).symm

/-- **Segal's Lemma `\ref{prof}` (`[S]`, Lemma 4.6)**: Let `G` be a profinite group and `M` a
profinite `G`-module with centralizer `C = C_G(M)`. If `pM + M(G - 1) ≠ M`,
`⋂_{g ∈ G \ C} M(g - 1) = 0`, and `C_G(a) = C` for every `1 ≠ a ∈ M`, then `M` is pro-$p$. -/
theorem isProP_of_prof_criterion
    {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G]
    {M : Type*} [CommGroup M] [TopologicalSpace M] [IsTopologicalGroup M]
    [CompactSpace M] [TotallyDisconnectedSpace M]
    [MulDistribMulAction G M] [ContinuousSMul G M]
    (h1 : ∃ m : M, ∀ (a : M) (k : ℕ) (gs : Fin k → G) (bs : Fin k → M),
      m ≠ a ^ p * ∏ i, actionComm (bs i) (gs i))
    (h2 : ∀ m : M,
      (∀ g : G, g ∉ actionCentralizer G M → ∃ a : M, m = actionComm a g) → m = 1)
    (h3 : ∀ m : M, m ≠ 1 → ∀ g : G, g • m = m → g ∈ actionCentralizer G M) :
    IsProP p M := by
  let C := actionCentralizer G M
  let _ : C.Normal := instNormal_actionCentralizer G M
  let _ : IsClosed (C : Set G) := isClosed_actionCentralizer G M
  let H := G ⧸ C
  let N := proPKernel p M
  have hN_closed : IsClosed (N : Set M) := isClosed_proPKernel
  let _ : CompactSpace N := isCompact_iff_compactSpace.mp hN_closed.isCompact
  let actEquiv (g' : G) : M ≃ₜ* M :=
    ContinuousMulEquiv.mk (MulDistribMulAction.toMulEquiv M g')
      (continuous_const_smul g') (continuous_const_smul g'⁻¹)
  have hN_inv : ∀ g' : G, ∀ x ∈ N, g' • x ∈ N := by
    intro g' x hx
    have hmap : N.map (actEquiv g' : M →* M) = N := map_proPKernel_eq (actEquiv g')
    rw [← hmap]
    exact ⟨x, hx, rfl⟩
  -- Step 1: Extract a Sylow pro-`p` subgroup `P_p` of `M`, show it is `G`-invariant, and split
  -- `M = P_p * N`.
  obtain ⟨P_p, hP_p⟩ := exists_isProPSylow p M
  let _ : CompactSpace P_p := isCompact_iff_compactSpace.mp hP_p.isClosed.isCompact
  have hPp_inv : ∀ g' : G, ∀ x ∈ P_p, g' • x ∈ P_p := by
    intro g' x hx
    let Q := P_p.map (actEquiv g' : M →* M)
    have hQ : IsProPSylow p Q := hP_p.map_continuousMulEquiv (actEquiv g')
    let _ : CompactSpace Q := isCompact_iff_compactSpace.mp hQ.isClosed.isCompact
    let y : M := g' • x
    have hyQ : y ∈ Q := ⟨x, hx, rfl⟩
    obtain ⟨⟨a, haP⟩, ha_eq⟩ :=
      hP_p.bijective_domRestrict_maximalProPQuotient_mk.2 (maximalProPQuotient.mk p M y)
    have hyaN : y * a⁻¹ ∈ N := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one]
      exact ha_eq.symm
    let R := P_p ⊔ Q
    let mulPQ : P_p × Q →* R :=
      { toFun := fun u ↦ ⟨(u.1 : M) * (u.2 : M),
          R.mul_mem (Subgroup.mem_sup_left u.1.2) (Subgroup.mem_sup_right u.2.2)⟩
        map_one' := Subtype.ext (mul_one 1)
        map_mul' := fun u v ↦ Subtype.ext (mul_mul_mul_comm u.1.1 v.1.1 u.2.1 v.2.1) }
    have hmul_cont : Continuous mulPQ :=
      continuous_induced_rng.mpr
        ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp continuous_snd))
    have hmul_surj : Function.Surjective mulPQ := by
      rintro ⟨z, hz⟩
      obtain ⟨u, hu, v, hv, rfl⟩ := Subgroup.mem_sup.mp hz
      exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), rfl⟩
    have hR_proP : IsProP p R :=
      (IsProP.prod hP_p.isProP hQ.isProP).of_surjective mulPQ hmul_cont hmul_surj
    have hyaR : y * a⁻¹ ∈ R :=
      R.mul_mem (Subgroup.mem_sup_right hyQ) (R.inv_mem (Subgroup.mem_sup_left haP))
    have hya1 : y * a⁻¹ = 1 :=
      Subgroup.disjoint_def.mp hR_proP.disjoint_proPKernel hyaR hyaN
    rw [← mul_inv_eq_one.mp hya1] at haP
    exact haP
  have hsplit : ∀ m : M, ∃ a ∈ P_p, ∃ n ∈ N, m = a * n := by
    intro m
    obtain ⟨⟨a, haP⟩, ha_eq⟩ :=
      hP_p.bijective_domRestrict_maximalProPQuotient_mk.2 (maximalProPQuotient.mk p M m)
    refine ⟨a, haP, a⁻¹ * m, ?_, (mul_inv_cancel_left a m).symm⟩
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      inv_mul_eq_one]
    exact ha_eq
  -- Step 2: Prove `H = G ⧸ C` is pro-$p$.
  have hH_proP : IsProP p H := by
    by_contra hH_not
    rw [isProP_iff] at hH_not
    push Not at hH_not
    obtain ⟨U_H, hUH_not_p⟩ := hH_not
    have _ : Finite (H ⧸ U_H.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ U_H.isOpen
    let _ : Fintype (H ⧸ U_H.toSubgroup) := Fintype.ofFinite _
    have hUH_pos : 0 < Nat.card (H ⧸ U_H.toSubgroup) := Nat.card_pos
    have hq_ex : ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ q ∣ Nat.card (H ⧸ U_H.toSubgroup) := by
      by_contra hall
      push Not at hall
      have hpow_of_all : ∀ m : ℕ, 0 < m → (∀ q : ℕ, q.Prime → q ∣ m → q = p) → ∃ k, m = p ^ k := by
        intro m
        induction m using Nat.strong_induction_on with
        | ind m ih =>
          intro hm_pos hm_primes
          by_cases hm1 : m = 1
          · exact ⟨0, hm1⟩
          · have hmin_prime : m.minFac.Prime := Nat.minFac_prime hm1
            have hmin_eq : m.minFac = p := hm_primes m.minFac hmin_prime (Nat.minFac_dvd m)
            obtain ⟨r, rfl⟩ := hmin_eq ▸ Nat.minFac_dvd m
            have hr_pos : 0 < r := Nat.pos_of_mul_pos_left hm_pos
            have hr_lt : r < p * r := by nlinarith [(Fact.out : p.Prime).one_lt]
            obtain ⟨k, hk⟩ := ih r hr_lt hr_pos fun q hq hdvd ↦
              hm_primes q hq (dvd_mul_of_dvd_right hdvd p)
            exact ⟨k + 1, by rw [hk, pow_succ']⟩
      obtain ⟨k, hk⟩ := hpow_of_all (Nat.card (H ⧸ U_H.toSubgroup)) hUH_pos fun q hq hdvd ↦ by
        by_contra hne; exact hall q hq hne hdvd
      exact hUH_not_p (IsPGroup.of_card hk)
    obtain ⟨q, hq_prime, hqp, hq_dvd⟩ := hq_ex
    let _ : Fact q.Prime := ⟨hq_prime⟩
    rw [Nat.card_eq_fintype_card] at hq_dvd
    obtain ⟨xbar, hxbar⟩ := exists_prime_orderOf_dvd_card q hq_dvd
    obtain ⟨h_init, hh_init⟩ := QuotientGroup.mk'_surjective U_H.toSubgroup xbar
    let K_init : Subgroup H := (Subgroup.zpowers h_init).topologicalClosure
    have hK_init_closed : IsClosed (K_init : Set H) := Subgroup.isClosed_topologicalClosure _
    let _ : CompactSpace K_init := isCompact_iff_compactSpace.mp hK_init_closed.isCompact
    obtain ⟨Q₀, hQ₀⟩ := exists_isProPSylow q K_init
    have hQ₀_ne_bot : Q₀ ≠ ⊥ := by
      intro hQ₀_bot
      have _ : DiscreteTopology (H ⧸ U_H.toSubgroup) := by
        refine discreteTopology_of_isOpen_singleton_one
          ((QuotientGroup.isQuotientMap_mk U_H.toSubgroup).isOpen_preimage.mp ?_)
        have hpre : (QuotientGroup.mk : H → H ⧸ U_H.toSubgroup) ⁻¹' {1} =
            (U_H.toSubgroup : Set H) := by ext x; simp [QuotientGroup.eq_one_iff]
        rw [hpre]; exact U_H.isOpen
      let P_q : Subgroup (H ⧸ U_H.toSubgroup) := Subgroup.zpowers xbar
      have hPq_proQ : IsProP q P_q :=
        (IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hxbar, pow_one])).isProP
      let φ : K_init →* H ⧸ U_H.toSubgroup :=
        (QuotientGroup.mk' U_H.toSubgroup).comp K_init.subtype
      have hφ_cont : Continuous φ :=
        (QuotientGroup.continuous_mk (N := U_H.toSubgroup)).comp continuous_subtype_val
      have hφ_mem : ∀ k : K_init, φ k ∈ P_q := by
        have hle : Subgroup.zpowers h_init ≤ (P_q.comap (QuotientGroup.mk' U_H.toSubgroup)) := by
          rw [Subgroup.zpowers_le, Subgroup.mem_comap, hh_init]
          exact Subgroup.mem_zpowers xbar
        have hcl : K_init ≤ (P_q.comap (QuotientGroup.mk' U_H.toSubgroup)) :=
          Subgroup.topologicalClosure_minimal (Subgroup.zpowers h_init) hle
            ((isClosed_discrete (P_q : Set (H ⧸ U_H.toSubgroup))).preimage
              (QuotientGroup.continuous_mk (N := U_H.toSubgroup)))
        exact fun k ↦ hcl k.2
      let φ' : K_init →* P_q := φ.codRestrict P_q hφ_mem
      have hφ'_cont : Continuous φ' := continuous_induced_rng.mpr hφ_cont
      have hker_top : proPKernel q K_init = ⊤ := by
        rw [eq_top_iff]
        intro k _
        obtain ⟨⟨y, hyQ⟩, hy_eq⟩ :=
          hQ₀.bijective_domRestrict_maximalProPQuotient_mk.2 (maximalProPQuotient.mk q K_init k)
        have hy1 : y = 1 := Subgroup.mem_bot.mp (hQ₀_bot ▸ hyQ)
        subst hy1; rw [← QuotientGroup.eq_one_iff]; exact hy_eq.symm
      have hk_init_mem :
          ⟨h_init, Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers h_init)⟩ ∈
            proPKernel q K_init := hker_top ▸ Subgroup.mem_top _
      have hxbar1 : xbar = 1 := by
        have h1 := proPKernel_le_ker hPq_proQ φ' hφ'_cont hk_init_mem
        rw [MonoidHom.mem_ker, Subtype.ext_iff] at h1; exact hh_init.symm.trans h1
      exact hq_prime.ne_one (hxbar ▸ orderOf_eq_one_iff.mpr hxbar1)
    rw [ne_eq, eq_bot_iff, IsConcreteLE.le_iff] at hQ₀_ne_bot
    simp only [Subgroup.mem_bot] at hQ₀_ne_bot; push Not at hQ₀_ne_bot
    obtain ⟨y₀, hy₀_mem, hy₀_ne⟩ := hQ₀_ne_bot
    let h₀ : H := (y₀ : H)
    have hh₀_ne : h₀ ≠ 1 := fun h1 ↦ hy₀_ne (Subtype.ext h1)
    obtain ⟨g₀, hg₀_eq⟩ := QuotientGroup.mk'_surjective C h₀
    have hg₀C : g₀ ∉ C := fun hmem ↦ hh₀_ne (by
      rw [← hg₀_eq, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact hmem)
    let K₀ : Subgroup H := (Subgroup.zpowers h₀).topologicalClosure
    have hK₀_proQ : IsProP q K₀ := by
      let Q₀H : Subgroup H := Q₀.map K_init.subtype
      have hQ₀H_closed : IsClosed (Q₀H : Set H) :=
        (hQ₀.isClosed.isCompact.image continuous_subtype_val).isClosed
      have hQ₀H_proQ : IsProP q Q₀H := by
        let f : Q₀ →* Q₀H :=
          { toFun := fun x ↦ ⟨(x : H), ⟨x.1, x.2, rfl⟩⟩
            map_one' := Subtype.ext rfl
            map_mul' := fun _ _ ↦ Subtype.ext rfl }
        exact hQ₀.isProP.of_surjective f
          (continuous_induced_rng.mpr (by dsimp [f]; fun_prop))
          (fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext rfl⟩)
      have hK₀_le : K₀ ≤ Q₀H := Subgroup.topologicalClosure_minimal (Subgroup.zpowers h₀)
        (Subgroup.zpowers_le.mpr ⟨y₀, hy₀_mem, rfl⟩) hQ₀H_closed
      let _ : CompactSpace Q₀H := isCompact_iff_compactSpace.mp hQ₀H_closed.isCompact
      let _ : CompactSpace K₀ :=
        isCompact_iff_compactSpace.mp (Subgroup.isClosed_topologicalClosure _).isCompact
      let gK : K₀.subgroupOf Q₀H →* K₀ :=
        { toFun := fun x ↦ ⟨(x : H), x.2⟩
          map_one' := Subtype.ext rfl
          map_mul' := fun _ _ ↦ Subtype.ext rfl }
      exact (hQ₀H_proQ.subgroup (K₀.subgroupOf Q₀H)).of_surjective gK
        (continuous_induced_rng.mpr (by dsimp [gK]; fun_prop))
        (fun ⟨x, hx⟩ ↦ ⟨⟨⟨x, hK₀_le hx⟩, hx⟩, Subtype.ext rfl⟩)
    have hg₀H : (g₀ : H) = h₀ := (QuotientGroup.mk'_apply C g₀).symm.trans hg₀_eq
    have hcop_K₀ : ∀ (U : OpenNormalSubgroup P_p)
        (V : OpenNormalSubgroup (Subgroup.zpowers (g₀ : H)).topologicalClosure),
        Nat.Coprime (Nat.card ((Subgroup.zpowers (g₀ : H)).topologicalClosure ⧸ V.toSubgroup))
          (Nat.card (P_p ⧸ U.toSubgroup)) := by
      rw [hg₀H]; intro U (V : OpenNormalSubgroup K₀)
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (isProP_iff.mp hP_p.isProP U)
      obtain ⟨r, hr⟩ := IsPGroup.iff_card.mp (isProP_iff.mp hK₀_proQ V)
      rw [hk, hr]; exact Nat.coprime_pow_primes r k hq_prime Fact.out hqp
    obtain ⟨m₀, hm₀⟩ := h1
    obtain ⟨a, haP, n, hnN, hm₀_eq⟩ := hsplit m₀
    obtain ⟨y, z, hy_fix, ha_decomp⟩ :=
      exists_fixed_mul_actionComm_of_coprime_quotients hP_p.isClosed hPp_inv hcop_K₀ ⟨a, haP⟩
    have hy1 : (y : M) = 1 := by_contra fun hy_ne ↦ hg₀C (h3 (y : M) hy_ne g₀ hy_fix)
    obtain ⟨c, hc⟩ :=
      pow_prime_surjective_of_proPKernel_eq_top (R := N) proPKernel_proPKernel_eq_top ⟨n, hnN⟩
    have hm₀_contra : m₀ = (c : M) ^ p *
        ∏ i : Fin 1, actionComm ((fun _ : Fin 1 ↦ (z : M)) i) ((fun _ : Fin 1 ↦ g₀) i) := by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
      dsimp only at ha_decomp
      rw [hm₀_eq, ← Subgroup.coe_pow, congrArg Subtype.val hc, ha_decomp, hy1, one_mul, mul_comm]
    exact hm₀ (c : M) 1 (fun _ ↦ g₀) (fun _ ↦ (z : M)) hm₀_contra
  -- Step 3: Prove `N = proPKernel p M = ⊥`, so `M` is pro-$p$.
  refine proPKernel_eq_bot_iff.mp (eq_bot_iff.mpr fun m₀ hm₀ ↦ ?_)
  by_contra hm₀_ne
  obtain ⟨g, hgC, hm₀_not_range⟩ :
      ∃ g : G, g ∉ C ∧ m₀ ∉ (actionCommEnd (G := G) g).toMonoidHom.range := by
    by_contra hall; push Not at hall
    exact hm₀_ne (h2 m₀ fun g hgC ↦ (hall g hgC).imp fun _ ha ↦ ha.symm)
  have hcop_N : ∀ (U : OpenNormalSubgroup N)
      (V : OpenNormalSubgroup (Subgroup.zpowers (g : H)).topologicalClosure),
      Nat.Coprime (Nat.card ((Subgroup.zpowers (g : H)).topologicalClosure ⧸ V.toSubgroup))
        (Nat.card (N ⧸ U.toSubgroup)) := by
    intro U V
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp
      (isProP_iff.mp (hH_proP.subgroup (Subgroup.zpowers (g : H)).topologicalClosure) V)
    rw [hk]
    exact ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
      (not_prime_dvd_card_quotient_of_proPKernel_eq_top proPKernel_proPKernel_eq_top U)).pow_left k
  obtain ⟨y, z, hy_fix, hm₀_decomp⟩ :=
    exists_fixed_mul_actionComm_of_coprime_quotients hN_closed hN_inv hcop_N ⟨m₀, hm₀⟩
  have hy1 : (y : M) = 1 := by_contra fun hy_ne ↦ hgC (h3 (y : M) hy_ne g hy_fix)
  rw [hy1, one_mul] at hm₀_decomp
  exact hm₀_not_range ⟨(z : M), hm₀_decomp.symm⟩

end ProfiniteModuleCriterion

end Papers.arxiv_2505_04816
