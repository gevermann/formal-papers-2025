module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Đorđe Mitrović, Gabriel Verret, "On
   transitive permutation groups with exponential graph growth", arXiv:2508.12588,
   https://arxiv.org/abs/2508.12588. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.LocalAction.Conjectures
public import PaperLib.Combinatorics.SimpleGraph.LocalAction.Growth
public import Papers.arxiv_2508_12588.CompatibleSubgroups

import Mathlib.Data.Fintype.BigOperators

/-!
# Main Theorem: Exponential Graph Growth from Pointwise Complement Fixers

Formalization of Section 3, Phases VI–VIII (`\label{Mvdef}`–`\label{LowerBound}`, Claims 6–9:
`\label{MnormalinH}`, `\label{StabiliserInH}`, `\label{LocMwinsideLocNw}`, `\label{AllAboutH}`),
together with Section 1 main results (Theorem 1.2 `\label{MainThm}`, Conjecture 1.3
`\label{ExpConj}`, Conjecture 1.5 `\label{AlmostAllAreExpConj}`, and small-degree Table 1
witnesses) of Đorđe Mitrović and Gabriel Verret, *On transitive permutation groups with exponential
graph growth*, `arXiv:2508.12588` (2025).

## Main declarations

* `Papers.arxiv_2508_12588.bubbleKernelPerm`: fiber permutation group
  $L_{(\Omega \setminus B_0)}$ acting on `Fin E.k`.
* `Papers.arxiv_2508_12588.subgroupMv`: single-bubble stabilizer subgroup
  $M_v \le \mathrm{Aut}(\Lambda)$ (`\label{Mvdef}`).
* `Papers.arxiv_2508_12588.subgroupM`: direct product $M = \prod_{v \in V(\Gamma)} M_v$
  (`\label{Mdef}`).
* `Papers.arxiv_2508_12588.subgroupH`: the group $H = \langle M, D \rangle$ (`\label{Hdef}`).
* `Papers.arxiv_2508_12588.subgroupM_normal_subgroupH`: Claim 6 (`\label{MnormalinH}`),
  $M \trianglelefteq H$.
* `Papers.arxiv_2508_12588.mem_stabilizer_subgroupH_iff`: Claim 7 (`\label{StabiliserInH}`),
  $H_{(0, w)} = M_{(0, w)} D_{(0, w)} = M_{(0, w)} N_{(0, w)}$.
* `Papers.arxiv_2508_12588.exists_subgroupN_stabilizer_agree_neighborSet`: Claim 8
  (`\label{LocMwinsideLocNw}`), $M_{(0, w)}^{\Lambda(0, w)} \le N_{(0, w)}^{\Lambda(0, w)}$.
* `Papers.arxiv_2508_12588.isLocallyPerm_subgroupH` &
  `Papers.arxiv_2508_12588.card_stabilizer_subgroupH_ge`: Claim 9 (`\label{AllAboutH}` and
  `\label{LowerBound}`), showing $(\Lambda, H)$ is locally-$L$ and
  $|H_{(0, w)}| \ge |L_{(\Omega \setminus B_0)}|^{|V(\Lambda)|/k - 1}$.
* `Papers.arxiv_2508_12588.exponentialGraphGrowth_of_fixingSubgroup_compl_ne_bot`: **Theorem 1.2
  (`\label{MainThm}`)**, proving that any finite transitive permutation group
  $L \le \mathrm{Perm}(\Omega)$ admitting a nontrivial block $B$ with
  $L_{(\Omega \setminus B)} \ne 1$ has exponential graph growth.
* `Papers.arxiv_2508_12588.hasExponentialGraphGrowth_dihedralFourPermGroup`: concrete degree-4
  witness ($D_4 \le S_4$, Table 1) having exponential graph growth via Theorem 1.2.

## Source correspondence

* Phase VI (`BlockComplement.tex`, lines 563–573): `bubbleKernelPerm`, `subgroupMv`, `subgroupM`.
* Phase VII (`BlockComplement.tex`, lines 574–707): `subgroupH`, `subgroupM_normal_subgroupH`,
  `mem_subgroupH_iff`, `bubbleComplX`, `mem_stabilizer_subgroupH_iff`,
  `exists_subgroupN_stabilizer_agree_neighborSet`, `isLocallyPerm_subgroupH`,
  `card_stabilizer_subgroupH_ge`.
* Phase VIII & Section 1 (`BlockComplement.tex`, lines 115–216, 709–711):
  `exponentialGraphGrowth_of_fixingSubgroup_compl_ne_bot`,
  `hasExponentialGraphGrowth_of_blockKernelConjecture`,
  `hasExponentialGraphGrowth_dihedralFourPermGroup`.
-/

@[expose] public section

namespace Papers.arxiv_2508_12588

open SimpleGraph

attribute [local instance] BipartiteCoverData.fintypeV BipartiteCoverData.decEqV
  BipartiteCoverData.decAdj

section PhasesVIandVII

variable {Ω : Type*} [Finite Ω] {L : Subgroup (Equiv.Perm Ω)} {B : Set Ω}
  (E : BlockWreathEmbedding L B) (D : BipartiteCoverData E.baseHom.range)

/-! ### Phase VI: The Subgroups $M_v$ and $M$ -/

/-- Fiber subgroup $L_{(\Omega \setminus B_0)} \le \mathrm{Perm}(\mathrm{Fin}\, k)$ consisting of
permutations $a$ such that $(a, 1, \dots, 1)$ lies in the embedded copy of $L$. -/
def bubbleKernelPerm : Subgroup (Equiv.Perm (Fin E.k)) where
  carrier := { a | ∃ g : L, E.baseHom g = 1 ∧
    E.fiberPerm g = Pi.mulSingle (⟨0, by have := E.hn; omega⟩ : Fin E.n) a }
  one_mem' := ⟨1, map_one E.baseHom, by ext j x; simp⟩
  mul_mem' := by
    rintro a b ⟨g, hg_base, hg_fib⟩ ⟨h, hh_base, hh_fib⟩
    refine ⟨g * h, by simp [hg_base, hh_base], ?_⟩
    ext j x
    rw [E.fiberPerm_mul, hh_base, Equiv.Perm.coe_one, id_eq, hg_fib, hh_fib]
    let i₀ : Fin E.n := ⟨0, by have := E.hn; omega⟩
    let mulS (c : Equiv.Perm (Fin E.k)) : Fin E.n → Equiv.Perm (Fin E.k) := Pi.mulSingle i₀ c
    suffices hval : (mulS a j * mulS b j) x = mulS (a * b) j x from congrArg Fin.val hval
    by_cases hj : j = i₀
    · subst hj; simp [mulS]
    · simp [mulS, Pi.mulSingle_eq_of_ne hj]
  inv_mem' := by
    rintro a ⟨g, hg_base, hg_fib⟩
    refine ⟨g⁻¹, by simp [hg_base], ?_⟩
    ext j x
    rw [E.fiberPerm_inv, hg_base, inv_one, Equiv.Perm.coe_one, id_eq, hg_fib]
    let i₀ : Fin E.n := ⟨0, by have := E.hn; omega⟩
    let mulS (c : Equiv.Perm (Fin E.k)) : Fin E.n → Equiv.Perm (Fin E.k) := Pi.mulSingle i₀ c
    suffices hval : (mulS a j)⁻¹ x = mulS a⁻¹ j x from congrArg Fin.val hval
    by_cases hj : j = i₀
    · subst hj; simp [mulS]
    · simp [mulS, Pi.mulSingle_eq_of_ne hj]

/-- Whenever `fixingSubgroup L Bᶜ ≠ ⊥`, `bubbleKernelPerm E` has cardinality at least $2$. -/
theorem two_le_natCard_bubbleKernelPerm (hfix : fixingSubgroup L Bᶜ ≠ ⊥) :
    2 ≤ Nat.card (bubbleKernelPerm E) := by
  classical
  obtain ⟨c, k₀, hc_ne, hk₀_base, hk₀_fib⟩ := E.exists_complFixer hfix
  have hc_mem : c ∈ bubbleKernelPerm E := ⟨k₀, hk₀_base, hk₀_fib⟩
  have hne : (1 : bubbleKernelPerm E) ≠ ⟨c, hc_mem⟩ := fun h ↦ hc_ne (congrArg Subtype.val h).symm
  have h12 : Fintype.card (bubbleKernelPerm E) ≥ 2 :=
    Fintype.one_lt_card_iff.mpr ⟨1, ⟨c, hc_mem⟩, hne⟩
  rwa [Nat.card_eq_fintype_card]

/-- Single-bubble subgroup
$M_v = \{ [a]_v : a \in L_{(\Omega \setminus B_0)} \} \le \mathrm{Aut}(\Lambda)$
(`\label{Mvdef}`). -/
def subgroupMv (v : D.V) : Subgroup (lexGraph E.k D.Γ ≃g lexGraph E.k D.Γ) where
  carrier := { φ | ∃ a ∈ bubbleKernelPerm E, bubblePerm (Γ := D.Γ) a v = φ }
  one_mem' := ⟨1, (bubbleKernelPerm E).one_mem, bubblePerm_one v⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, (bubbleKernelPerm E).mul_mem ha hb, (bubblePerm_mul a b v).symm⟩
  inv_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a⁻¹, (bubbleKernelPerm E).inv_mem ha, (bubblePerm_inv a v).symm⟩

/-- Pointwise evaluation of a finite product $\prod_{v} [a_v]_v$ on `lexGraph E.k D.Γ`. -/
lemma prod_bubblePerm_apply (a : D.V → Equiv.Perm (Fin E.k)) (x : Fin E.k) (u : D.V) :
    ((Finset.univ : Finset D.V).toList.map
      (fun v ↦ bubblePerm (Γ := D.Γ) (a v) v)).prod (x, u) = (a u x, u) := by
  have hgen : ∀ (l : List D.V), l.Nodup →
      (l.map (fun v ↦ bubblePerm (Γ := D.Γ) (a v) v)).prod (x, u) =
        (if u ∈ l then a u x else x, u) := by
    intro l hnodup
    induction l with
    | nil => simp
    | cons w l ih =>
      rw [List.map_cons, List.prod_cons, RelIso.mul_apply, ih (List.nodup_cons.mp hnodup).2]
      by_cases huw : u = w
      · subst huw
        have hnot : u ∉ l := (List.nodup_cons.mp hnodup).1
        simp [hnot]
      · simp [huw]
  simpa using hgen (Finset.univ : Finset D.V).toList (Finset.nodup_toList _)

/-- The direct product subgroup $M = \prod_{v \in V(\Gamma)} M_v \le \mathrm{Aut}(\Lambda)$
(`\label{Mdef}`). -/
def subgroupM : Subgroup (lexGraph E.k D.Γ ≃g lexGraph E.k D.Γ) where
  carrier := { φ | ∃ a : D.V → bubbleKernelPerm E,
    ((Finset.univ : Finset D.V).toList.map
      (fun v ↦ bubblePerm (Γ := D.Γ) (a v).1 v)).prod = φ }
  one_mem' := ⟨fun _ ↦ 1, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    refine ⟨fun v ↦ a v * b v, ?_⟩
    ext ⟨x, u⟩ <;> simp [prod_bubblePerm_apply]
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    refine ⟨fun v ↦ (a v)⁻¹, ?_⟩
    apply mul_left_cancel (a := ((Finset.univ : Finset D.V).toList.map
      (fun v ↦ bubblePerm (Γ := D.Γ) (a v).1 v)).prod)
    rw [mul_inv_cancel]
    ext ⟨x, u⟩ <;> simp [prod_bubblePerm_apply]

/-- Every single-bubble generator $[a]_v$ with $a \in L_{(\Omega \setminus B_0)}$ lies in $M$. -/
theorem bubblePerm_mem_subgroupM {a : Equiv.Perm (Fin E.k)}
    (ha : a ∈ bubbleKernelPerm E) (v : D.V) :
    bubblePerm (Γ := D.Γ) a v ∈ subgroupM E D := by
  refine ⟨fun u ↦ if u = v then ⟨a, ha⟩ else 1, ?_⟩
  ext ⟨x, u⟩
  · rw [prod_bubblePerm_apply]
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv]
  · rw [prod_bubblePerm_apply]
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv]

/-- Lower bound on the stabilizer cardinality
$|M_{(0, w)}| \ge |L_{(\Omega \setminus B_0)}|^{|V(\Gamma)| - 1}$
(`\label{LowerBound}`, first inequality). -/
theorem card_stabilizer_subgroupM_ge (w : D.V) :
    Nat.card (bubbleKernelPerm E) ^ (Fintype.card D.V - 1) ≤
      Nat.card (MulAction.stabilizer (subgroupM E D)
        ((⟨0, by have := E.hk; omega⟩, w) : Fin E.k × D.V)) := by
  classical
  have hk0 : 0 < E.k := by have := E.hk; omega
  have : Finite (lexGraph E.k D.Γ ≃g lexGraph E.k D.Γ) :=
    Finite.of_injective RelIso.toEquiv RelIso.toEquiv_injective
  let Domain := { a : D.V → bubbleKernelPerm E // a w = 1 }
  let inj : Domain → MulAction.stabilizer (subgroupM E D) ((⟨0, hk0⟩, w) : Fin E.k × D.V) :=
    fun a ↦
      ⟨⟨((Finset.univ : Finset D.V).toList.map
          (fun v ↦ bubblePerm (Γ := D.Γ) (a.1 v).1 v)).prod, ⟨a.1, rfl⟩⟩, by
        change ((Finset.univ : Finset D.V).toList.map
          (fun v ↦ bubblePerm (Γ := D.Γ) (a.1 v).1 v)).prod (⟨0, hk0⟩, w) = (⟨0, hk0⟩, w)
        rw [prod_bubblePerm_apply, a.2]
        rfl⟩
  have hinj : Function.Injective inj := by
    intro a₁ a₂ hEq
    have hval : ((Finset.univ : Finset D.V).toList.map
          (fun v ↦ bubblePerm (Γ := D.Γ) (a₁.1 v).1 v)).prod =
        ((Finset.univ : Finset D.V).toList.map
          (fun v ↦ bubblePerm (Γ := D.Γ) (a₂.1 v).1 v)).prod :=
      congrArg (fun g ↦ g.1.1) hEq
    ext v x
    have hp := congrArg (fun φ ↦ (φ (x, v)).1) hval
    rw [prod_bubblePerm_apply, prod_bubblePerm_apply] at hp
    exact congrArg Fin.val hp
  have hcard_le : Nat.card Domain ≤
      Nat.card (MulAction.stabilizer (subgroupM E D) ((⟨0, hk0⟩, w) : Fin E.k × D.V)) :=
    Nat.card_le_card_of_injective inj hinj
  let eqDom : Domain ≃ ({ v : D.V // v ≠ w } → bubbleKernelPerm E) :=
    { toFun := fun a v ↦ a.1 v.1
      invFun := fun f ↦ ⟨fun v ↦ if hv : v = w then 1 else f ⟨v, hv⟩, by simp⟩
      left_inv := fun a ↦ by
        ext v x
        dsimp
        split_ifs with hv
        · subst hv; simp [a.2]
        · rfl
      right_inv := fun f ↦ by
        ext ⟨v, hv⟩ x
        dsimp
        simp [hv] }
  have hdom_card : Nat.card Domain =
      Nat.card (bubbleKernelPerm E) ^ (Fintype.card D.V - 1) := by
    rw [Nat.card_congr eqDom, Nat.card_fun, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Fintype.card_unique (α := { x : D.V // x = w })]
  rw [← hdom_card]
  exact hcard_le

/-! ### Phase VII: The Group $H = \langle M, D \rangle$ and Claims 6–9 -/

/-- The subgroup $H = \langle M, D \rangle \le \mathrm{Aut}(\Lambda)$ (`\label{Hdef}`). -/
noncomputable def subgroupH : Subgroup (lexGraph E.k D.Γ ≃g lexGraph E.k D.Γ) :=
  subgroupM E D ⊔ subgroupD E D

/-- **Claim 6 (`\label{MnormalinH}`)**: $M$ is normalized by $H = \langle M, D \rangle$. -/
theorem subgroupM_normal_subgroupH :
    ∀ h ∈ subgroupH E D, ∀ m ∈ subgroupM E D, h * m * h⁻¹ ∈ subgroupM E D := by
  have hD_norm : ∀ d ∈ subgroupD E D, ∀ m ∈ subgroupM E D, d * m * d⁻¹ ∈ subgroupM E D := by
    have hN_norm : ∀ n ∈ subgroupN E D, ∀ m ∈ subgroupM E D, n * m * n⁻¹ ∈ subgroupM E D := by
      rintro _ ⟨α, β, s, _, rfl⟩ _ ⟨a, rfl⟩
      have hconj_v : ∀ v : D.V,
          tripleIso E D α β s * bubblePerm (Γ := D.Γ) (a v).1 v * (tripleIso E D α β s)⁻¹ ∈
            subgroupM E D := by
        intro v
        rcases mem_Xpart_or_Ypart E D v with ⟨j, hv⟩ | ⟨j, hv⟩
        · obtain ⟨g₀, hg₀_base, hg₀_fib⟩ :
              ∃ g : L, E.baseHom g = 1 ∧
                E.fiberPerm g =
                  Pi.mulSingle (⟨0, by have := E.hn; omega⟩ : Fin E.n) (a v).1 :=
            (a v).2
          have hconj_step := E.conj_single_zero_by_shift_alpha hg₀_base hg₀_fib α j
          have ha_conj : E.fiberPerm α j * (a v).1 * (E.fiberPerm α j)⁻¹ ∈ bubbleKernelPerm E :=
            ⟨_, hconj_step.1, hconj_step.2⟩
          have heq : tripleIso E D α β s * bubblePerm (Γ := D.Γ) (a v).1 v *
              (tripleIso E D α β s)⁻¹ =
              bubblePerm (Γ := D.Γ) (E.fiberPerm α j * (a v).1 * (E.fiberPerm α j)⁻¹)
                (s.1.1 v) := by
            ext ⟨x, u⟩
            · rw [RelIso.mul_apply, RelIso.mul_apply]
              by_cases hus : u = s.1.1 v
              · subst hus
                have hinv_u : (tripleIso E D α β s)⁻¹ (x, s.1.1 v) =
                    ((E.fiberPerm α j)⁻¹ x, v) := by
                  change (tripleIso E D α β s).symm (x, s.1.1 v) = _
                  rw [RelIso.symm_apply_eq]
                  change (x, s.1.1 v) = tripleIso E D α β s ((E.fiberPerm α j)⁻¹ x, v)
                  rw [tripleIso_apply_of_mem_Xpart E D α β s hv]
                  simp
                rw [hinv_u, bubblePerm_apply_self, tripleIso_apply_of_mem_Xpart E D α β s hv,
                  bubblePerm_apply_self]
                rfl
              · obtain ⟨⟨y, w⟩, hyw⟩ := (tripleIso E D α β s).surjective (x, u)
                have hinv_eq : (tripleIso E D α β s)⁻¹ (x, u) = (y, w) := by
                  rw [← hyw]
                  exact (tripleIso E D α β s).symm_apply_apply (y, w)
                have hw_ne : w ≠ v := by
                  intro hwv
                  subst hwv
                  rw [tripleIso_apply_of_mem_Xpart E D α β s hv] at hyw
                  exact hus (Prod.ext_iff.mp hyw).2.symm
                rw [hinv_eq, bubblePerm_apply_of_ne _ hw_ne, hyw, bubblePerm_apply_of_ne _ hus]
            · rw [RelIso.mul_apply, RelIso.mul_apply]
              by_cases hus : u = s.1.1 v
              · subst hus
                have hinv_u : (tripleIso E D α β s)⁻¹ (x, s.1.1 v) =
                    ((E.fiberPerm α j)⁻¹ x, v) := by
                  change (tripleIso E D α β s).symm (x, s.1.1 v) = _
                  rw [RelIso.symm_apply_eq]
                  change (x, s.1.1 v) = tripleIso E D α β s ((E.fiberPerm α j)⁻¹ x, v)
                  rw [tripleIso_apply_of_mem_Xpart E D α β s hv]
                  simp
                rw [hinv_u, bubblePerm_apply_self, tripleIso_apply_of_mem_Xpart E D α β s hv,
                  bubblePerm_apply_self]
              · obtain ⟨⟨y, w⟩, hyw⟩ := (tripleIso E D α β s).surjective (x, u)
                have hinv_eq : (tripleIso E D α β s)⁻¹ (x, u) = (y, w) := by
                  rw [← hyw]
                  exact (tripleIso E D α β s).symm_apply_apply (y, w)
                have hw_ne : w ≠ v := by
                  intro hwv
                  subst hwv
                  rw [tripleIso_apply_of_mem_Xpart E D α β s hv] at hyw
                  exact hus (Prod.ext_iff.mp hyw).2.symm
                rw [hinv_eq, bubblePerm_apply_of_ne _ hw_ne, hyw, bubblePerm_apply_of_ne _ hus]
          rw [heq]
          exact bubblePerm_mem_subgroupM E D ha_conj (s.1.1 v)
        · obtain ⟨g₀, hg₀_base, hg₀_fib⟩ :
              ∃ g : L, E.baseHom g = 1 ∧
                E.fiberPerm g =
                  Pi.mulSingle (⟨0, by have := E.hn; omega⟩ : Fin E.n) (a v).1 :=
            (a v).2
          have hconj_step := E.conj_single_zero_by_shift_alpha hg₀_base hg₀_fib β j
          have ha_conj : E.fiberPerm β j * (a v).1 * (E.fiberPerm β j)⁻¹ ∈ bubbleKernelPerm E :=
            ⟨_, hconj_step.1, hconj_step.2⟩
          have heq : tripleIso E D α β s * bubblePerm (Γ := D.Γ) (a v).1 v *
              (tripleIso E D α β s)⁻¹ =
              bubblePerm (Γ := D.Γ) (E.fiberPerm β j * (a v).1 * (E.fiberPerm β j)⁻¹)
                (s.1.1 v) := by
            ext ⟨x, u⟩
            · rw [RelIso.mul_apply, RelIso.mul_apply]
              by_cases hus : u = s.1.1 v
              · subst hus
                have hinv_u : (tripleIso E D α β s)⁻¹ (x, s.1.1 v) =
                    ((E.fiberPerm β j)⁻¹ x, v) := by
                  change (tripleIso E D α β s).symm (x, s.1.1 v) = _
                  rw [RelIso.symm_apply_eq]
                  change (x, s.1.1 v) = tripleIso E D α β s ((E.fiberPerm β j)⁻¹ x, v)
                  rw [tripleIso_apply_of_mem_Ypart E D α β s hv]
                  simp
                rw [hinv_u, bubblePerm_apply_self, tripleIso_apply_of_mem_Ypart E D α β s hv,
                  bubblePerm_apply_self]
                rfl
              · obtain ⟨⟨y, w⟩, hyw⟩ := (tripleIso E D α β s).surjective (x, u)
                have hinv_eq : (tripleIso E D α β s)⁻¹ (x, u) = (y, w) := by
                  rw [← hyw]
                  exact (tripleIso E D α β s).symm_apply_apply (y, w)
                have hw_ne : w ≠ v := by
                  intro hwv
                  subst hwv
                  rw [tripleIso_apply_of_mem_Ypart E D α β s hv] at hyw
                  exact hus (Prod.ext_iff.mp hyw).2.symm
                rw [hinv_eq, bubblePerm_apply_of_ne _ hw_ne, hyw, bubblePerm_apply_of_ne _ hus]
            · rw [RelIso.mul_apply, RelIso.mul_apply]
              by_cases hus : u = s.1.1 v
              · subst hus
                have hinv_u : (tripleIso E D α β s)⁻¹ (x, s.1.1 v) =
                    ((E.fiberPerm β j)⁻¹ x, v) := by
                  change (tripleIso E D α β s).symm (x, s.1.1 v) = _
                  rw [RelIso.symm_apply_eq]
                  change (x, s.1.1 v) = tripleIso E D α β s ((E.fiberPerm β j)⁻¹ x, v)
                  rw [tripleIso_apply_of_mem_Ypart E D α β s hv]
                  simp
                rw [hinv_u, bubblePerm_apply_self, tripleIso_apply_of_mem_Ypart E D α β s hv,
                  bubblePerm_apply_self]
              · obtain ⟨⟨y, w⟩, hyw⟩ := (tripleIso E D α β s).surjective (x, u)
                have hinv_eq : (tripleIso E D α β s)⁻¹ (x, u) = (y, w) := by
                  rw [← hyw]
                  exact (tripleIso E D α β s).symm_apply_apply (y, w)
                have hw_ne : w ≠ v := by
                  intro hwv
                  subst hwv
                  rw [tripleIso_apply_of_mem_Ypart E D α β s hv] at hyw
                  exact hus (Prod.ext_iff.mp hyw).2.symm
                rw [hinv_eq, bubblePerm_apply_of_ne _ hw_ne, hyw, bubblePerm_apply_of_ne _ hus]
          rw [heq]
          exact bubblePerm_mem_subgroupM E D ha_conj (s.1.1 v)
      have hprod : ∀ (l : List D.V),
          tripleIso E D α β s * (l.map (fun v ↦ bubblePerm (Γ := D.Γ) (a v).1 v)).prod *
            (tripleIso E D α β s)⁻¹ ∈ subgroupM E D := by
        intro l
        induction l with
        | nil =>
          simp [(subgroupM E D).one_mem]
        | cons v l ih =>
          rw [List.map_cons, List.prod_cons]
          have hrewrite : tripleIso E D α β s *
              (bubblePerm (Γ := D.Γ) (a v).1 v *
                (l.map (fun u ↦ bubblePerm (Γ := D.Γ) (a u).1 u)).prod) *
              (tripleIso E D α β s)⁻¹ =
              (tripleIso E D α β s * bubblePerm (Γ := D.Γ) (a v).1 v *
                (tripleIso E D α β s)⁻¹) *
              (tripleIso E D α β s * (l.map (fun u ↦ bubblePerm (Γ := D.Γ) (a u).1 u)).prod *
                (tripleIso E D α β s)⁻¹) := by group
          rw [hrewrite]
          exact (subgroupM E D).mul_mem (hconj_v v) ih
      exact hprod (Finset.univ : Finset D.V).toList
    have hf_norm : ∀ m ∈ subgroupM E D,
        liftGraphIso E.k D.f.1 * m * (liftGraphIso E.k D.f.1)⁻¹ ∈ subgroupM E D := by
      rintro _ ⟨a, rfl⟩
      have hprod : ∀ (l : List D.V),
          liftGraphIso E.k D.f.1 * (l.map (fun v ↦ bubblePerm (Γ := D.Γ) (a v).1 v)).prod *
            (liftGraphIso E.k D.f.1)⁻¹ ∈ subgroupM E D := by
        intro l
        induction l with
        | nil =>
          simp only [List.map_nil, List.prod_nil, mul_one, mul_inv_cancel]
          exact (subgroupM E D).one_mem
        | cons v l ih =>
          rw [List.map_cons, List.prod_cons]
          have hrewrite : liftGraphIso E.k D.f.1 *
              (bubblePerm (Γ := D.Γ) (a v).1 v *
                (l.map (fun u ↦ bubblePerm (Γ := D.Γ) (a u).1 u)).prod) *
              (liftGraphIso E.k D.f.1)⁻¹ =
              (liftGraphIso E.k D.f.1 * bubblePerm (Γ := D.Γ) (a v).1 v *
                (liftGraphIso E.k D.f.1)⁻¹) *
              (liftGraphIso E.k D.f.1 * (l.map (fun u ↦ bubblePerm (Γ := D.Γ) (a u).1 u)).prod *
                (liftGraphIso E.k D.f.1)⁻¹) := by group
          rw [hrewrite, liftGraphIso_conj_bubblePerm]
          exact (subgroupM E D).mul_mem (bubblePerm_mem_subgroupM E D (a v).2 (D.f.1 v)) ih
      exact hprod (Finset.univ : Finset D.V).toList
    have hf_sq : liftGraphIso E.k D.f.1 * liftGraphIso E.k D.f.1 = 1 := by
      rw [← liftGraphIso_mul]
      have h1 : D.f.1 * D.f.1 = 1 := Subtype.ext_iff.mp D.f_sq
      rw [h1, liftGraphIso_one]
    have hf_inv : (liftGraphIso E.k D.f.1)⁻¹ = liftGraphIso E.k D.f.1 :=
      inv_eq_of_mul_eq_one_right hf_sq
    intro d hd
    have hd_cl : d ∈ Subgroup.closure
        ((subgroupN E D : Set (lexGraph E.k D.Γ ≃g lexGraph E.k D.Γ)) ∪
          (Subgroup.zpowers (liftGraphIso E.k D.f.1) :
            Set (lexGraph E.k D.Γ ≃g lexGraph E.k D.Γ))) := by
      rw [← Subgroup.sup_eq_closure]
      exact hd
    suffices hboth : (∀ m ∈ subgroupM E D, d * m * d⁻¹ ∈ subgroupM E D) ∧
        (∀ m ∈ subgroupM E D, d⁻¹ * m * d ∈ subgroupM E D) from hboth.1
    refine Subgroup.closure_induction
      (p := fun g _ ↦ (∀ m ∈ subgroupM E D, g * m * g⁻¹ ∈ subgroupM E D) ∧
        (∀ m ∈ subgroupM E D, g⁻¹ * m * g ∈ subgroupM E D))
      ?_ ?_ ?_ ?_ (hx := hd_cl)
    · rintro g (hgN | hgf)
      · refine ⟨hN_norm g hgN, fun m hm ↦ ?_⟩
        simpa using hN_norm g⁻¹ ((subgroupN E D).inv_mem hgN) m hm
      · obtain ⟨r, rfl⟩ := Subgroup.mem_zpowers_iff.mp hgf
        have hzpow : ∀ k : ℤ, ∀ m ∈ subgroupM E D,
            liftGraphIso E.k D.f.1 ^ k * m * (liftGraphIso E.k D.f.1 ^ k)⁻¹ ∈ subgroupM E D := by
          intro k
          refine Int.induction_on k (fun m hm ↦ by simpa using hm) ?_ ?_
          · intro n ih m hm
            rw [zpow_add, zpow_one]
            have hrew : (liftGraphIso E.k D.f.1 ^ (n : ℤ) * liftGraphIso E.k D.f.1) * m *
                (liftGraphIso E.k D.f.1 ^ (n : ℤ) * liftGraphIso E.k D.f.1)⁻¹ =
                liftGraphIso E.k D.f.1 ^ (n : ℤ) *
                  (liftGraphIso E.k D.f.1 * m * (liftGraphIso E.k D.f.1)⁻¹) *
                  (liftGraphIso E.k D.f.1 ^ (n : ℤ))⁻¹ := by group
            rw [hrew]
            exact ih _ (hf_norm m hm)
          · intro n ih m hm
            rw [zpow_sub, zpow_one, hf_inv]
            have hrew : (liftGraphIso E.k D.f.1 ^ (-(n : ℤ)) * liftGraphIso E.k D.f.1) * m *
                (liftGraphIso E.k D.f.1 ^ (-(n : ℤ)) * liftGraphIso E.k D.f.1)⁻¹ =
                liftGraphIso E.k D.f.1 ^ (-(n : ℤ)) *
                  (liftGraphIso E.k D.f.1 * m * (liftGraphIso E.k D.f.1)⁻¹) *
                  (liftGraphIso E.k D.f.1 ^ (-(n : ℤ)))⁻¹ := by group
            rw [hrew]
            exact ih _ (hf_norm m hm)
        refine ⟨hzpow r, fun m hm ↦ ?_⟩
        simpa [zpow_neg] using hzpow (-r) m hm
    · exact ⟨fun m hm ↦ by simpa using hm, fun m hm ↦ by simpa using hm⟩
    · rintro g₁ g₂ _ _ ih₁ ih₂
      refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
      · have hrew : (g₁ * g₂) * m * (g₁ * g₂)⁻¹ = g₁ * (g₂ * m * g₂⁻¹) * g₁⁻¹ := by group
        rw [hrew]
        exact ih₁.1 _ (ih₂.1 m hm)
      · have hrew : (g₁ * g₂)⁻¹ * m * (g₁ * g₂) = g₂⁻¹ * (g₁⁻¹ * m * g₁) * g₂ := by group
        rw [hrew]
        exact ih₂.2 _ (ih₁.2 m hm)
    · rintro g _ ih
      exact ⟨ih.2, fun m hm ↦ by simpa using ih.1 m hm⟩
  let MD : Subgroup (lexGraph E.k D.Γ ≃g lexGraph E.k D.Γ) :=
    { carrier := { x | ∃ m ∈ subgroupM E D, ∃ d ∈ subgroupD E D, m * d = x }
      one_mem' := ⟨1, (subgroupM E D).one_mem, 1, (subgroupD E D).one_mem, mul_one 1⟩
      mul_mem' := by
        rintro _ _ ⟨m₁, hm₁, d₁, hd₁, rfl⟩ ⟨m₂, hm₂, d₂, hd₂, rfl⟩
        refine ⟨m₁ * (d₁ * m₂ * d₁⁻¹), (subgroupM E D).mul_mem hm₁ (hD_norm d₁ hd₁ m₂ hm₂),
          d₁ * d₂, (subgroupD E D).mul_mem hd₁ hd₂, ?_⟩
        group
      inv_mem' := by
        rintro _ ⟨m, hm, d, hd, rfl⟩
        refine ⟨d⁻¹ * m⁻¹ * d, ?_, d⁻¹, (subgroupD E D).inv_mem hd, ?_⟩
        · simpa using hD_norm d⁻¹ ((subgroupD E D).inv_mem hd) m⁻¹ ((subgroupM E D).inv_mem hm)
        · group }
  have hH_le_MD : subgroupH E D ≤ MD := by
    apply sup_le
    · intro m hm; exact ⟨m, hm, 1, (subgroupD E D).one_mem, mul_one m⟩
    · intro d hd; exact ⟨1, (subgroupM E D).one_mem, d, hd, one_mul d⟩
  intro h hh m hm
  obtain ⟨m₀, hm₀, d₀, hd₀, rfl⟩ := hH_le_MD hh
  have hrew : (m₀ * d₀) * m * (m₀ * d₀)⁻¹ = m₀ * (d₀ * m * d₀⁻¹) * m₀⁻¹ := by group
  rw [hrew]
  exact (subgroupM E D).mul_mem
    ((subgroupM E D).mul_mem hm₀ (hD_norm d₀ hd₀ m hm))
    ((subgroupM E D).inv_mem hm₀)

/-- Equation `\label{H=MNtilde}`: $H = M D$. -/
theorem mem_subgroupH_iff (h : lexGraph E.k D.Γ ≃g lexGraph E.k D.Γ) :
    h ∈ subgroupH E D ↔ ∃ m ∈ subgroupM E D, ∃ d ∈ subgroupD E D, m * d = h := by
  have hD_norm : ∀ d ∈ subgroupD E D, ∀ m ∈ subgroupM E D,
      d * m * d⁻¹ ∈ subgroupM E D := fun d hd m hm ↦
    subgroupM_normal_subgroupH E D d (Subgroup.mem_sup_right hd) m hm
  let MD : Subgroup (lexGraph E.k D.Γ ≃g lexGraph E.k D.Γ) :=
    { carrier := { x | ∃ m ∈ subgroupM E D, ∃ d ∈ subgroupD E D, m * d = x }
      one_mem' := ⟨1, (subgroupM E D).one_mem, 1, (subgroupD E D).one_mem, mul_one 1⟩
      mul_mem' := by
        rintro _ _ ⟨m₁, hm₁, d₁, hd₁, rfl⟩ ⟨m₂, hm₂, d₂, hd₂, rfl⟩
        refine ⟨m₁ * (d₁ * m₂ * d₁⁻¹), (subgroupM E D).mul_mem hm₁ (hD_norm d₁ hd₁ m₂ hm₂),
          d₁ * d₂, (subgroupD E D).mul_mem hd₁ hd₂, ?_⟩
        group
      inv_mem' := by
        rintro _ ⟨m, hm, d, hd, rfl⟩
        refine ⟨d⁻¹ * m⁻¹ * d, ?_, d⁻¹, (subgroupD E D).inv_mem hd, ?_⟩
        · simpa using hD_norm d⁻¹ ((subgroupD E D).inv_mem hd) m⁻¹ ((subgroupM E D).inv_mem hm)
        · group }
  refine ⟨fun hh ↦ ?_, fun ⟨m, hm, d, hd, heq⟩ ↦ heq ▸ (subgroupH E D).mul_mem
    (Subgroup.mem_sup_left hm) (Subgroup.mem_sup_right hd)⟩
  have hH_le_MD : subgroupH E D ≤ MD := by
    apply sup_le
    · intro m hm; exact ⟨m, hm, 1, (subgroupD E D).one_mem, mul_one m⟩
    · intro d hd; exact ⟨1, (subgroupM E D).one_mem, d, hd, one_mul d⟩
  exact hH_le_MD hh

/-- The element $z = \prod_{v \in X} [a]_v \in M \cap N \le M \cap D$ (`\label{z}`) used to match
the $M$-orbit and $(M \cap D)$-orbit of $(0, w)$. -/
noncomputable def bubbleComplX (a : Equiv.Perm (Fin E.k)) :
    lexGraph E.k D.Γ ≃g lexGraph E.k D.Γ :=
  partBubblePerm (Γ := D.Γ) a D.X

theorem bubbleComplX_mem_subgroupM {a : Equiv.Perm (Fin E.k)} (ha : a ∈ bubbleKernelPerm E) :
    bubbleComplX E D a ∈ subgroupM E D := by
  classical
  refine ⟨fun v ↦ if v ∈ D.X then ⟨a, ha⟩ else 1, ?_⟩
  ext ⟨x, u⟩
  · dsimp [bubbleComplX]
    rw [prod_bubblePerm_apply]
    by_cases hu : u ∈ D.X
    · rw [partBubblePerm_apply_mem a hu]; simp [hu]
    · rw [partBubblePerm_apply_notMem a hu]; simp [hu]
  · dsimp [bubbleComplX]
    rw [prod_bubblePerm_apply]
    by_cases hu : u ∈ D.X
    · rw [partBubblePerm_apply_mem a hu]
    · rw [partBubblePerm_apply_notMem a hu]

theorem bubbleComplX_mem_subgroupN {a : Equiv.Perm (Fin E.k)} (ha : a ∈ bubbleKernelPerm E) :
    bubbleComplX E D a ∈ subgroupN E D := by
  have ha' : ∃ g : L, E.baseHom g = 1 ∧
      E.fiberPerm g = Pi.mulSingle ⟨0, by have := E.hn; omega⟩ a := by
    simpa [bubbleKernelPerm] using ha
  obtain ⟨k₀, hk₀_base, hk₀_fib⟩ := ha'
  let α : L := ((Finset.univ : Finset (Fin E.n)).toList.map
    (fun i ↦ E.transversal i * k₀ * (E.transversal i)⁻¹)).prod
  have hα : ∀ (x : Fin E.k) (j : Fin E.n), α • E.coord (x, j) = E.coord (a x, j) := by
    intro x j
    have hgen : ∀ (l : List (Fin E.n)), l.Nodup →
        (l.map (fun i ↦ E.transversal i * k₀ * (E.transversal i)⁻¹)).prod • E.coord (x, j) =
          E.coord (if j ∈ l then a x else x, j) := by
      intro l hnodup
      induction l with
      | nil => simp
      | cons m l ih =>
        rw [List.map_cons, List.prod_cons, mul_smul, ih (List.nodup_cons.mp hnodup).2]
        have hstep := E.conj_single_zero_by_transversal hk₀_base hk₀_fib m
        by_cases hmj : m = j
        · subst hmj
          have hnot : m ∉ l := (List.nodup_cons.mp hnodup).1
          simp [hnot, E.smul_coord, hstep.1, hstep.2]
        · rw [E.smul_coord, hstep.1, hstep.2, Pi.mulSingle_eq_of_ne (Ne.symm hmj)]
          simp [Ne.symm hmj]
    simpa using hgen (Finset.univ : Finset (Fin E.n)).toList (Finset.nodup_toList _)
  have hα_base : E.baseHom α = 1 := by
    ext j
    have hk0 : 0 < E.k := by have := E.hk; omega
    have h := hα ⟨0, hk0⟩ j
    rw [E.smul_coord] at h
    exact congrArg Fin.val (Prod.ext_iff.mp (E.coord.injective h)).2
  have hα_fib : ∀ j : Fin E.n, E.fiberPerm α j = a := by
    intro j
    ext x
    have h := hα x j
    rw [E.smul_coord] at h
    exact congrArg Fin.val (Prod.ext_iff.mp (E.coord.injective h)).1
  have hcomp : IsCompatibleTriple E D α 1 1 := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [hα_base]; simp
    · simp
  refine ⟨α, 1, 1, hcomp, ?_⟩
  ext ⟨x, v⟩
  · dsimp [bubbleComplX]
    rcases mem_Xpart_or_Ypart E D v with ⟨j, hv⟩ | ⟨j, hv⟩
    · have hvX : v ∈ D.X := D.iUnion_Xpart ▸ Set.mem_iUnion.mpr ⟨j, hv⟩
      rw [tripleIso_apply_of_mem_Xpart E D α 1 1 hv, hα_fib j,
        partBubblePerm_apply_mem a hvX]
    · have hvNotX : v ∉ D.X := fun hvX ↦
        Set.disjoint_left.mp D.bipartiteWith.disjoint hvX
          (D.iUnion_Ypart ▸ Set.mem_iUnion.mpr ⟨j, hv⟩)
      rw [tripleIso_apply_of_mem_Ypart E D α 1 1 hv, partBubblePerm_apply_notMem a hvNotX]
      simp
  · dsimp [bubbleComplX]
    rcases mem_Xpart_or_Ypart E D v with ⟨j, hv⟩ | ⟨j, hv⟩
    · have hvX : v ∈ D.X := D.iUnion_Xpart ▸ Set.mem_iUnion.mpr ⟨j, hv⟩
      rw [tripleIso_apply_of_mem_Xpart E D α 1 1 hv, partBubblePerm_apply_mem a hvX]
      rfl
    · have hvNotX : v ∉ D.X := fun hvX ↦
        Set.disjoint_left.mp D.bipartiteWith.disjoint hvX
          (D.iUnion_Ypart ▸ Set.mem_iUnion.mpr ⟨j, hv⟩)
      rw [tripleIso_apply_of_mem_Ypart E D α 1 1 hv, partBubblePerm_apply_notMem a hvNotX]
      rfl

/-- **Claim 7 (`\label{StabiliserInH}`)**: for $w \in X_0$, $H_{(0, w)} = M_{(0, w)} D_{(0, w)}$. -/
theorem mem_stabilizer_subgroupH_iff {w : D.V}
    (hw : w ∈ D.Xpart ⟨0, by have := E.hn; omega⟩) (h : subgroupH E D) :
    h ∈ MulAction.stabilizer (subgroupH E D) ((⟨0, by have := E.hk; omega⟩, w) : Fin E.k × D.V) ↔
      ∃ (m : subgroupM E D) (d : subgroupD E D),
        m ∈ MulAction.stabilizer (subgroupM E D)
            ((⟨0, by have := E.hk; omega⟩, w) : Fin E.k × D.V) ∧
          d ∈ MulAction.stabilizer (subgroupD E D)
            ((⟨0, by have := E.hk; omega⟩, w) : Fin E.k × D.V) ∧
          m.1 * d.1 = h.1 := by
  have hk0 : 0 < E.k := by have := E.hk; omega
  have hwX : w ∈ D.X := D.iUnion_Xpart ▸ Set.mem_iUnion.mpr ⟨⟨0, by have := E.hn; omega⟩, hw⟩
  refine ⟨fun hstab ↦ ?_, ?_⟩
  · obtain ⟨m₀, hm₀, d₀, hd₀, heq⟩ := (mem_subgroupH_iff E D h.1).mp h.2
    obtain ⟨a, ha_eq⟩ : ∃ a : D.V → bubbleKernelPerm E,
        ((Finset.univ : Finset D.V).toList.map
          (fun v ↦ bubblePerm (Γ := D.Γ) (a v).1 v)).prod = m₀ := by
      exact hm₀
    let b : Equiv.Perm (Fin E.k) := ((a w).1)⁻¹
    have hb_mem : b ∈ bubbleKernelPerm E := (bubbleKernelPerm E).inv_mem (a w).2
    let z := bubbleComplX E D b
    have hzM : z ∈ subgroupM E D := bubbleComplX_mem_subgroupM E D hb_mem
    have hzD : z ∈ subgroupD E D := Subgroup.mem_sup_left (bubbleComplX_mem_subgroupN E D hb_mem)
    have hfix : m₀ (d₀ (⟨0, hk0⟩, w)) = (⟨0, hk0⟩, w) := by
      have h1 : h.1 (⟨0, hk0⟩, w) = (⟨0, hk0⟩, w) := hstab
      rwa [← heq] at h1
    have hd₀_act : d₀ (⟨0, hk0⟩, w) = (b ⟨0, hk0⟩, w) := by
      have h1 : d₀ (⟨0, hk0⟩, w) = m₀⁻¹ (⟨0, hk0⟩, w) := by
        change d₀ (⟨0, hk0⟩, w) = m₀.symm (⟨0, hk0⟩, w)
        rw [RelIso.eq_symm_apply]
        exact hfix
      rw [h1, ← ha_eq]
      have hminv : (((Finset.univ : Finset D.V).toList.map
            (fun v ↦ bubblePerm (Γ := D.Γ) (a v).1 v)).prod)⁻¹ =
          ((Finset.univ : Finset D.V).toList.map
            (fun v ↦ bubblePerm (Γ := D.Γ) ((a v).1)⁻¹ v)).prod := by
        apply mul_left_cancel (a := ((Finset.univ : Finset D.V).toList.map
          (fun v ↦ bubblePerm (Γ := D.Γ) (a v).1 v)).prod)
        rw [mul_inv_cancel]
        ext ⟨x, u⟩ <;> simp [prod_bubblePerm_apply]
      rw [hminv, prod_bubblePerm_apply]
    have hz_act : z (⟨0, hk0⟩, w) = (b ⟨0, hk0⟩, w) := partBubblePerm_apply_mem b hwX ⟨0, hk0⟩
    refine ⟨⟨m₀ * z, (subgroupM E D).mul_mem hm₀ hzM⟩,
      ⟨z⁻¹ * d₀, (subgroupD E D).mul_mem ((subgroupD E D).inv_mem hzD) hd₀⟩, ?_, ?_, ?_⟩
    · change (m₀ * z) (⟨0, hk0⟩, w) = (⟨0, hk0⟩, w)
      change m₀ (z (⟨0, hk0⟩, w)) = (⟨0, hk0⟩, w)
      rw [hz_act, ← hd₀_act, hfix]
    · change (z⁻¹ * d₀) (⟨0, hk0⟩, w) = (⟨0, hk0⟩, w)
      change z.symm (d₀ (⟨0, hk0⟩, w)) = (⟨0, hk0⟩, w)
      rw [hd₀_act, ← hz_act, RelIso.symm_apply_apply]
    · calc
        (m₀ * z) * (z⁻¹ * d₀) = m₀ * (z * z⁻¹) * d₀ := by group
        _ = m₀ * d₀ := by rw [mul_inv_cancel, mul_one]
        _ = h.1 := heq
  · rintro ⟨m, d, hm_stab, hd_stab, heq⟩
    change h.1 (⟨0, hk0⟩, w) = (⟨0, hk0⟩, w)
    rw [← heq]
    change m.1 (d.1 (⟨0, hk0⟩, w)) = (⟨0, hk0⟩, w)
    have hd1 : d.1 (⟨0, hk0⟩, w) = (⟨0, hk0⟩, w) := hd_stab
    rw [hd1]
    exact hm_stab

/-- **Claim 8 (`\label{LocMwinsideLocNw}`)**: for $w \in X_0$, every $m \in M_{(0, w)}$ induces on
$\Lambda(0, w)$ the same permutation as some $n \in N_{(0, w)}$. -/
theorem exists_subgroupN_stabilizer_agree_neighborSet {w : D.V}
    (hw : w ∈ D.Xpart ⟨0, by have := E.hn; omega⟩)
    (m : MulAction.stabilizer (subgroupM E D) ((⟨0, by have := E.hk; omega⟩, w) : Fin E.k × D.V)) :
    ∃ n : MulAction.stabilizer (subgroupN E D) ((⟨0, by have := E.hk; omega⟩, w) : Fin E.k × D.V),
      ∀ nbr : (lexGraph E.k D.Γ).neighborSet (⟨0, by have := E.hk; omega⟩, w),
        (m • nbr : (lexGraph E.k D.Γ).neighborSet (⟨0, by have := E.hk; omega⟩, w)) = n • nbr := by
  classical
  have hk0 : 0 < E.k := by have := E.hk; omega
  have hn0 : 0 < E.n := by have := E.hn; omega
  have hwX : w ∈ D.X := D.iUnion_Xpart ▸ Set.mem_iUnion.mpr ⟨⟨0, hn0⟩, hw⟩
  obtain ⟨a, ha_eq⟩ : ∃ a : D.V → bubbleKernelPerm E,
      ((Finset.univ : Finset D.V).toList.map
        (fun v ↦ bubblePerm (Γ := D.Γ) (a v).1 v)).prod = m.1.1 := m.1.2
  let u : Fin E.n → D.V := fun q ↦ Classical.choose (D.existsUnique_adj_Ypart w hwX q).exists
  have hu_mem : ∀ q : Fin E.n, u q ∈ D.Ypart q := fun q ↦
    (Classical.choose_spec (D.existsUnique_adj_Ypart w hwX q).exists).1
  have hu_adj : ∀ q : Fin E.n, D.Γ.Adj w (u q) := fun q ↦
    (Classical.choose_spec (D.existsUnique_adj_Ypart w hwX q).exists).2
  have hu_uniq : ∀ (q : Fin E.n) (y : D.V), y ∈ D.Ypart q → D.Γ.Adj w y → y = u q := by
    intro q y hy hadj
    exact (D.existsUnique_adj_Ypart w hwX q).unique ⟨hy, hadj⟩ ⟨hu_mem q, hu_adj q⟩
  have ha_ex : ∀ q : Fin E.n, ∃ g : L, E.baseHom g = 1 ∧
      E.fiberPerm g = Pi.mulSingle ⟨0, hn0⟩ (a (u q)).1 := fun q ↦ by
    simpa [bubbleKernelPerm] using (a (u q)).2
  let k_elem : Fin E.n → L := fun q ↦ Classical.choose (ha_ex q)
  have hk_base : ∀ q : Fin E.n, E.baseHom (k_elem q) = 1 := fun q ↦
    (Classical.choose_spec (ha_ex q)).1
  have hk_fib : ∀ q : Fin E.n, E.fiberPerm (k_elem q) = Pi.mulSingle ⟨0, hn0⟩ (a (u q)).1 := fun q ↦
    (Classical.choose_spec (ha_ex q)).2
  let β : L := ((Finset.univ : Finset (Fin E.n)).toList.map
    (fun q ↦ E.transversal q * k_elem q * (E.transversal q)⁻¹)).prod
  have hβ : ∀ (x : Fin E.k) (j : Fin E.n), β • E.coord (x, j) = E.coord ((a (u j)).1 x, j) := by
    intro x j
    have hgen : ∀ (l : List (Fin E.n)), l.Nodup →
        (l.map (fun q ↦ E.transversal q * k_elem q * (E.transversal q)⁻¹)).prod • E.coord (x, j) =
          E.coord (if j ∈ l then (a (u j)).1 x else x, j) := by
      intro l hnodup
      induction l with
      | nil => simp
      | cons m l ih =>
        rw [List.map_cons, List.prod_cons, mul_smul, ih (List.nodup_cons.mp hnodup).2]
        have hstep := E.conj_single_zero_by_transversal (hk_base m) (hk_fib m) m
        by_cases hmj : m = j
        · subst hmj
          have hnot : m ∉ l := (List.nodup_cons.mp hnodup).1
          simp [hnot, E.smul_coord, hstep.1, hstep.2]
        · rw [E.smul_coord, hstep.1, hstep.2, Pi.mulSingle_eq_of_ne (Ne.symm hmj)]
          simp [Ne.symm hmj]
    simpa using hgen (Finset.univ : Finset (Fin E.n)).toList (Finset.nodup_toList _)
  have hβ_base : E.baseHom β = 1 := by
    ext j
    have h := hβ ⟨0, hk0⟩ j
    rw [E.smul_coord] at h
    exact congrArg Fin.val (Prod.ext_iff.mp (E.coord.injective h)).2
  have hβ_fib : ∀ j : Fin E.n, E.fiberPerm β j = (a (u j)).1 := by
    intro j
    ext x
    have h := hβ x j
    rw [E.smul_coord] at h
    exact congrArg Fin.val (Prod.ext_iff.mp (E.coord.injective h)).1
  have hcomp : IsCompatibleTriple E D 1 β 1 := by
    refine ⟨fun i ↦ by simp, fun i ↦ ?_⟩
    rw [hβ_base]; simp
  have hn₀_mem : tripleIso E D 1 β 1 ∈ subgroupN E D := ⟨1, β, 1, hcomp, rfl⟩
  let n₀ : subgroupN E D := ⟨tripleIso E D 1 β 1, hn₀_mem⟩
  have hn₀_stab : n₀ ∈ MulAction.stabilizer (subgroupN E D) ((⟨0, hk0⟩, w) : Fin E.k × D.V) := by
    rw [mem_stabilizer_subgroupN_iff E D hw]
    exact ⟨1, β, 1, hcomp, rfl, by simp, rfl⟩
  refine ⟨⟨n₀, hn₀_stab⟩, fun ⟨⟨p, y⟩, hy_adj⟩ ↦ ?_⟩
  apply Subtype.ext
  have hy_adj' : D.Γ.Adj w y := hy_adj
  have hyY : y ∈ D.Y := by
    rcases D.bipartiteWith.2 hy_adj' with ⟨_, hy⟩ | ⟨hwY, _⟩
    · exact hy
    · exact (Set.disjoint_left.mp D.bipartiteWith.disjoint hwX hwY).elim
  rw [← D.iUnion_Ypart, Set.mem_iUnion] at hyY
  obtain ⟨q, hyq⟩ := hyY
  have hy_eq : y = u q := hu_uniq q y hyq hy_adj'
  subst hy_eq
  change m.1.1 (p, u q) = n₀.1 (p, u q)
  rw [← ha_eq, prod_bubblePerm_apply, tripleIso_apply_of_mem_Ypart E D 1 β 1 (hu_mem q),
    hβ_fib q]
  rfl

/-- **Claim 9 (`\label{AllAboutH}`, part 1)**: $(\Lambda, H)$ is a locally-$L$ pair. -/
theorem isLocallyPerm_subgroupH [MulAction.IsPretransitive L Ω] :
    (lexGraph E.k D.Γ).IsLocallyPerm (subgroupH E D) L := by
  have hk0 : 0 < E.k := by have := E.hk; omega
  have hn0 : 0 < E.n := by have := E.hn; omega
  have hD_loc := isLocallyPerm_subgroupD E D
  have hconn : (lexGraph E.k D.Γ).Connected := hD_loc.connected
  have htrans : MulAction.IsPretransitive (subgroupH E D) (Fin E.k × D.V) := by
    have := hD_loc.isPretransitive
    refine ⟨fun p q ↦ ?_⟩
    obtain ⟨d, hd⟩ := MulAction.exists_smul_eq (subgroupD E D) p q
    exact ⟨⟨d.1, Subgroup.mem_sup_right d.2⟩, hd⟩
  have hX0_ne : (D.Xpart ⟨0, hn0⟩).Nonempty := by
    have : Nonempty D.V := D.connected.nonempty
    have hv₀ : D.V := Classical.arbitrary D.V
    have hv_in : hv₀ ∈ D.X ∪ D.Y := by rw [D.union_XY]; trivial
    rcases hv_in with hvX | hvY
    · rw [← D.iUnion_Xpart, Set.mem_iUnion] at hvX
      obtain ⟨j, hvj⟩ := hvX
      have := E.isPretransitive_baseHom_range
      obtain ⟨b, hb⟩ := MulAction.exists_smul_eq E.baseHom.range j ⟨0, hn0⟩
      obtain ⟨α, hα⟩ : ∃ α : L, E.baseHom α = b.1 := b.2
      obtain ⟨s, hs⟩ := D.toProd_surjective (⟨E.baseHom α, ⟨α, rfl⟩⟩, 1)
      have hj0 : E.baseHom α j = ⟨0, hn0⟩ :=
        (congrArg (fun p : Equiv.Perm (Fin E.n) ↦ p j) hα).trans hb
      have hsim : s.1.1 '' D.Xpart j = D.Xpart ⟨0, hn0⟩ := by
        rw [D.s_image_Xpart s j, hs]
        exact congrArg D.Xpart hj0
      rw [← hsim]
      exact ⟨s.1.1 hv₀, ⟨hv₀, hvj, rfl⟩⟩
    · rw [← D.iUnion_Ypart, Set.mem_iUnion] at hvY
      obtain ⟨j, hvj⟩ := hvY
      have := E.isPretransitive_baseHom_range
      obtain ⟨b, hb⟩ := MulAction.exists_smul_eq E.baseHom.range j ⟨0, hn0⟩
      obtain ⟨α, hα⟩ : ∃ α : L, E.baseHom α = b.1 := b.2
      obtain ⟨s, hs⟩ := D.toProd_surjective (⟨E.baseHom α, ⟨α, rfl⟩⟩, 1)
      have hj0 : E.baseHom α j = ⟨0, hn0⟩ :=
        (congrArg (fun p : Equiv.Perm (Fin E.n) ↦ p j) hα).trans hb
      have hsim : s.1.1 '' D.Xpart j = D.Xpart ⟨0, hn0⟩ := by
        rw [D.s_image_Xpart s j, hs]
        exact congrArg D.Xpart hj0
      have hfw : D.f.1 hv₀ ∈ D.Xpart j := D.f_image_Ypart j ▸ ⟨hv₀, hvj, rfl⟩
      rw [← hsim]
      exact ⟨s.1.1 (D.f.1 hv₀), ⟨D.f.1 hv₀, hfw, rfl⟩⟩
  obtain ⟨w, hw⟩ := hX0_ne
  have hloc_eq : (lexGraph E.k D.Γ).localPermGroup (subgroupH E D) (⟨0, hk0⟩, w) =
      (lexGraph E.k D.Γ).localPermGroup (subgroupN E D) (⟨0, hk0⟩, w) := by
    ext σ
    simp only [SimpleGraph.mem_localPermGroup_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨h, rfl⟩
      obtain ⟨m, d, hm_stab, hd_stab, heq⟩ := (mem_stabilizer_subgroupH_iff E D hw h.1).mp h.2
      obtain ⟨n_m, hn_m⟩ := exists_subgroupN_stabilizer_agree_neighborSet E D hw ⟨m, hm_stab⟩
      obtain ⟨hdN, hd_n⟩ := (mem_stabilizer_subgroupD_iff E D hw d).mp hd_stab
      let dN : MulAction.stabilizer (subgroupN E D) ((⟨0, hk0⟩, w) : Fin E.k × D.V) :=
        ⟨⟨d.1, hdN⟩, hd_n⟩
      refine ⟨n_m * dN, ?_⟩
      ext ⟨⟨x, y⟩, hy⟩
      · simp only [MulAction.toPerm_apply, mul_smul]
        rw [← hn_m (dN • ⟨(x, y), hy⟩)]
        exact congrArg (fun φ : lexGraph E.k D.Γ ≃g lexGraph E.k D.Γ ↦ (φ (x, y)).1.val) heq
      · simp only [MulAction.toPerm_apply, mul_smul]
        rw [← hn_m (dN • ⟨(x, y), hy⟩)]
        exact congrArg (fun φ : lexGraph E.k D.Γ ≃g lexGraph E.k D.Γ ↦ (φ (x, y)).2) heq
    · rintro ⟨n, rfl⟩
      refine ⟨⟨⟨n.1.1, Subgroup.mem_sup_right (Subgroup.mem_sup_left n.1.2)⟩, n.2⟩, ?_⟩
      ext ⟨⟨x, y⟩, hy⟩
      · rfl
      · rfl
  rw [SimpleGraph.isLocallyPerm_iff_exists]
  refine ⟨hconn, htrans, (⟨0, hk0⟩, w), ?_⟩
  rw [hloc_eq]
  exact isPermIso_localPermGroup_subgroupN E D hw

/-- **Claim 9 (`\label{AllAboutH}`, part 2) & Equation `\label{LowerBound}`**: for $w \in X_0$,
$|H_{(0, w)}| \ge |L_{(\Omega \setminus B_0)}|^{|V(\Gamma)| - 1}$. -/
theorem card_stabilizer_subgroupH_ge {w : D.V} :
    Nat.card (bubbleKernelPerm E) ^ (Fintype.card D.V - 1) ≤
      Nat.card (MulAction.stabilizer (subgroupH E D)
        ((⟨0, by have := E.hk; omega⟩, w) : Fin E.k × D.V)) := by
  have hk0 : 0 < E.k := by have := E.hk; omega
  have : Finite (lexGraph E.k D.Γ ≃g lexGraph E.k D.Γ) :=
    Finite.of_injective RelIso.toEquiv RelIso.toEquiv_injective
  let emb : MulAction.stabilizer (subgroupM E D) ((⟨0, hk0⟩, w) : Fin E.k × D.V) →
      MulAction.stabilizer (subgroupH E D) ((⟨0, hk0⟩, w) : Fin E.k × D.V) :=
    fun m ↦ ⟨⟨m.1.1, Subgroup.mem_sup_left m.1.2⟩, m.2⟩
  have hemb_inj : Function.Injective emb := fun m₁ m₂ h ↦
    Subtype.ext (Subtype.ext (congrArg (fun x ↦ x.1.1) h))
  have hle : Nat.card (MulAction.stabilizer (subgroupM E D) ((⟨0, hk0⟩, w) : Fin E.k × D.V)) ≤
      Nat.card (MulAction.stabilizer (subgroupH E D) ((⟨0, hk0⟩, w) : Fin E.k × D.V)) :=
    Nat.card_le_card_of_injective emb hemb_inj
  exact (card_stabilizer_subgroupM_ge E D w).trans hle

end PhasesVIandVII

/-! ### Phase VIII & Section 1: Main Theorem (`\label{MainThm}`) and Consequences -/

/-- **Theorem 1.2 (`\label{MainThm}`)**: Let $L \le \mathrm{Perm}(\Omega)$ be a transitive
permutation group on a finite set $\Omega$ admitting a nontrivial block $B$. If
$L_{(\Omega \setminus B)} \ne 1$ (`fixingSubgroup L Bᶜ ≠ ⊥`), then $L$ has exponential graph
growth. -/
theorem exponentialGraphGrowth_of_fixingSubgroup_compl_ne_bot {Ω : Type*} [Finite Ω]
    (L : Subgroup (Equiv.Perm Ω)) [MulAction.IsPretransitive L Ω] {B : Set Ω}
    (hB : MulAction.IsBlock L B) (hne : B.Nonempty) (hproper : B ≠ Set.univ)
    (hfix : fixingSubgroup L Bᶜ ≠ ⊥) :
    Equiv.Perm.HasExponentialGraphGrowth L := by
  obtain ⟨E⟩ := exists_blockWreathEmbedding L hB hne hproper hfix
  have hb_ge2 : 2 ≤ Nat.card (bubbleKernelPerm E) := two_le_natCard_bubbleKernelPerm E hfix
  have hb_gt1 : (1 : ℝ) < (Nat.card (bubbleKernelPerm E) : ℝ) := by exact_mod_cast hb_ge2
  have hk_ge1 : 1 ≤ E.k := by have := E.hk; omega
  have hk0 : 0 < E.k := by have := E.hk; omega
  have := E.isPretransitive_baseHom_range
  refine Equiv.Perm.hasExponentialGraphGrowth_of_forall_ge (k := E.k) hb_gt1 hk_ge1 fun M ↦ ?_
  obtain ⟨D, hDM⟩ := exists_bipartiteCoverData_large E.hn E.baseHom.range M
  have hcardV : Nat.card (Fin E.k × D.V) = E.k * Fintype.card D.V := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
  have hM_le : M ≤ Nat.card (Fin E.k × D.V) := by
    rw [hcardV]
    calc
      M ≤ 1 * Fintype.card D.V := by simpa using hDM
      _ ≤ E.k * Fintype.card D.V := Nat.mul_le_mul_right _ hk_ge1
  have : Nonempty D.V := D.connected.nonempty
  let w₀ : D.V := Classical.arbitrary D.V
  have hbound_nat : Nat.card (bubbleKernelPerm E) ^ (Fintype.card D.V - 1) ≤
      Nat.card (MulAction.stabilizer (subgroupH E D) ((⟨0, hk0⟩, w₀) : Fin E.k × D.V)) :=
    card_stabilizer_subgroupH_ge E D
  have hexp_eq : (Nat.card (Fin E.k × D.V) : ℝ) / (E.k : ℝ) - 1 =
      ((Fintype.card D.V - 1 : ℕ) : ℝ) := by
    have hV_pos : 1 ≤ Fintype.card D.V := Fintype.card_pos_iff.mpr ⟨w₀⟩
    have hk_ne : (E.k : ℝ) ≠ 0 := by positivity
    rw [hcardV, Nat.cast_mul, mul_div_cancel_left₀ _ hk_ne, Nat.cast_sub hV_pos, Nat.cast_one]
  refine ⟨Fin E.k × D.V, inferInstance, lexGraph E.k D.Γ, subgroupH E D,
    isLocallyPerm_subgroupH E D, hM_le, (⟨0, hk0⟩, w₀), ?_⟩
  rw [hexp_eq, Real.rpow_natCast]
  exact_mod_cast hbound_nat

/-- Theorem 1.2 establishes the $(\Leftarrow)$ direction of Conjecture 1.3 (`\label{ExpConj}`)
whenever the pointwise complement fixer condition holds: `fixingSubgroup L Bᶜ ≠ ⊥` implies both
`HasBlockKernelFixedComplement L` and `HasExponentialGraphGrowth L`. -/
theorem hasBlockKernelFixedComplement_and_exponentialGraphGrowth_of_compl_fixer
    {Ω : Type*} [Finite Ω] (L : Subgroup (Equiv.Perm Ω)) [MulAction.IsPretransitive L Ω]
    {B : Set Ω} (hB : MulAction.IsBlock L B) (hne : B.Nonempty) (hproper : B ≠ Set.univ)
    (hfix : fixingSubgroup L Bᶜ ≠ ⊥) :
    Equiv.Perm.HasBlockKernelFixedComplement L ∧ Equiv.Perm.HasExponentialGraphGrowth L :=
  ⟨Equiv.Perm.hasBlockKernelFixedComplement_of_fixingSubgroup_compl_ne_bot hB hne hproper hfix,
    exponentialGraphGrowth_of_fixingSubgroup_compl_ne_bot L hB hne hproper hfix⟩

/-- Conditional characterization under **Conjecture 1.3 (`\label{ExpConj}`)**: assuming
`Equiv.Perm.BlockKernelExponentialGrowthConjecture`, a finite transitive permutation group $L$
has exponential graph growth if and only if $L$ admits a proper nonempty block $B$ such that the
block-system kernel fixes $B$ pointwise nontrivially. -/
theorem hasExponentialGraphGrowth_iff_of_blockKernelConjecture
    (hConj : Equiv.Perm.BlockKernelExponentialGrowthConjecture)
    {Ω : Type*} [Finite Ω] (L : Subgroup (Equiv.Perm Ω)) [MulAction.IsPretransitive L Ω] :
    Equiv.Perm.HasExponentialGraphGrowth L ↔ Equiv.Perm.HasBlockKernelFixedComplement L :=
  (Equiv.Perm.blockKernelExponentialGrowthConjecture_iff_forall_finite.mp hConj) Ω L inferInstance

/-- **Concrete degree-4 witness (Table 1, row $n = 4$, `Current Exp = 1`)**: the dihedral group
$D_8 = \mathrm{Sym}(2) \wr \mathrm{Sym}(2) \le S_4$ (`Equiv.Perm.dihedralFourPermGroup`) acts
transitively on `Fin 4` with block $B = \{0, 1\}$ and nontrivial complement fixer
$(0\; 1) \in (D_8)_{(\{2, 3\})}$, so `dihedralFourPermGroup` has exponential graph growth by
Theorem 1.2 (`\label{MainThm}`). -/
theorem hasExponentialGraphGrowth_dihedralFourPermGroup :
    Equiv.Perm.HasExponentialGraphGrowth Equiv.Perm.dihedralFourPermGroup := by
  have := Equiv.Perm.isPretransitive_dihedralFourPermGroup
  let B : Set (Fin 4) := {0, 1}
  have hpart : ∀ g ∈ Equiv.Perm.dihedralFourPermGroup,
      (∀ x : Fin 4, x ∈ B ↔ g x ∈ B) ∨ (∀ x : Fin 4, x ∈ B ↔ g x ∉ B) := by
    intro g hg
    refine Subgroup.closure_induction (p := fun g _ ↦
        (∀ x : Fin 4, x ∈ B ↔ g x ∈ B) ∨ (∀ x : Fin 4, x ∈ B ↔ g x ∉ B))
      ?_ ?_ ?_ ?_ (hx := hg)
    · intro s hs
      rcases Set.mem_insert_iff.mp hs with rfl | hs'
      · left; intro x; fin_cases x <;> decide
      · rw [Set.mem_singleton_iff.mp hs']
        right; intro x; fin_cases x <;> decide
    · left; intro _; rfl
    · rintro g₁ g₂ _ _ (h₁ | h₁) (h₂ | h₂)
      · left; intro x; exact (h₂ x).trans (h₁ (g₂ x))
      · right; intro x
        change x ∈ B ↔ g₁ (g₂ x) ∉ B
        exact (h₂ x).trans (not_congr (h₁ (g₂ x)))
      · right; intro x; exact (h₂ x).trans (h₁ (g₂ x))
      · left; intro x
        change x ∈ B ↔ g₁ (g₂ x) ∈ B
        have ha := h₁ (g₂ x)
        have hb := h₂ x
        exact ⟨fun hx ↦ Classical.byContradiction fun hnot ↦ (hb.mp hx) (ha.mpr hnot),
          fun hx ↦ hb.mpr fun hnot ↦ (ha.mp hnot) hx⟩
    · rintro g _ (h | h)
      · left; intro x
        simpa using (h (g⁻¹ x)).symm
      · right; intro x
        have h1 := h (g⁻¹ x)
        have hgg : g (g⁻¹ x) = x := by simp
        rw [hgg] at h1
        exact ⟨fun hx hgx ↦ (h1.mp hgx) hx,
          fun hgx ↦ Classical.byContradiction fun hx ↦ hgx (h1.mpr hx)⟩
  have hB : MulAction.IsBlock Equiv.Perm.dihedralFourPermGroup B := by
    rw [MulAction.isBlock_iff_smul_eq_of_nonempty]
    rintro ⟨g, hg⟩ ⟨y₀, ⟨x, hxB, rfl⟩, hgxB⟩
    ext y
    simp only [Set.mem_smul_set]
    rcases hpart g hg with hpres | hswap
    · refine ⟨?_, fun hy ↦ ⟨g⁻¹ y, (hpres (g⁻¹ y)).mpr ?_, by simp⟩⟩
      · rintro ⟨z, hz, rfl⟩
        exact (hpres z).mp hz
      · simpa using hy
    · exfalso
      exact ((hswap x).mp hxB) hgxB
  have hne : B.Nonempty := ⟨0, by simp [B]⟩
  have hproper : B ≠ Set.univ := by
    intro h
    have h2 : (2 : Fin 4) ∈ B := h ▸ trivial
    simp [B] at h2
  have hfix : fixingSubgroup Equiv.Perm.dihedralFourPermGroup Bᶜ ≠ ⊥ := by
    intro hbot
    let σ : Equiv.Perm.dihedralFourPermGroup :=
      ⟨Equiv.swap 0 1, Subgroup.subset_closure (Set.mem_insert _ _)⟩
    have hmem : σ ∈ fixingSubgroup Equiv.Perm.dihedralFourPermGroup Bᶜ := by
      rw [mem_fixingSubgroup_iff]
      intro y hy
      fin_cases y
      · exfalso; apply hy; simp [B]
      · exfalso; apply hy; simp [B]
      · rfl
      · rfl
    rw [hbot, Subgroup.mem_bot] at hmem
    have h01 : (Equiv.swap (0 : Fin 4) 1) 0 = (0 : Fin 4) :=
      congrArg (fun τ : Equiv.Perm (Fin 4) ↦ τ 0) (congrArg Subtype.val hmem)
    exact absurd h01 (by decide)
  exact exponentialGraphGrowth_of_fixingSubgroup_compl_ne_bot
    Equiv.Perm.dihedralFourPermGroup hB hne hproper hfix

end Papers.arxiv_2508_12588
