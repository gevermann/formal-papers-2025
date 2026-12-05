module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hangyang Meng, Yuting Yang, "Connectivity
   of $p$-subgroup posets with irreducible characters", arXiv:2512.22410,
   https://arxiv.org/abs/2512.22410. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2512_22410.PosetDefs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Sylow

/-!
# Brown's Characterization of Connected Components of $\mathcal{S}_{p,e}(G)$

This module formalizes the orbit-stabilizer formula for $\pi_0 \mathcal{S}_{p,e}(G)$, Brown's
characterization of proper subgroups containing the stabilizer of a connected component
(Lemma 1, after Brown 2000, Proposition 7), and the equivalence between disconnectedness
of $\mathcal{S}_{p,e}(G)$ and the existence of a strongly $p^{e+1}$-embedded subgroup
(Corollary 2) from Section 2 of Hangyang Meng and Yuting Yang, *Connectivity of
$p$-subgroup posets with irreducible characters* (`arXiv:2512.22410`).

## Main declarations

* `S_pe.card_piZero_eq_index_stab`: $|\pi_0 \mathcal{S}_{p,e}(G)| = |G : \mathrm{Stab}_G(C)|$.
* `S_pe.stab_lt_top_iff_disconnected`: $\mathrm{Stab}_G(C) < G$ iff $\mathcal{S}_{p,e}(G)$ is
  disconnected.
* `brown_coset_tfae`: five equivalent characterizations of proper subgroups containing a component
  stabilizer of $\mathcal{S}_{p,e}(G)$, including being strongly $p^{e+1}$-embedded.
* `S_pe.stab_isStronglyPEmbedded_iff_disconnected`: $\mathrm{Stab}_G(C)$ is strongly
  $p^{e+1}$-embedded iff $\mathcal{S}_{p,e}(G)$ is disconnected.
* `sPe_disconnected_iff_exists_stronglyPEmbedded`: $\mathcal{S}_{p,e}(G)$ is disconnected iff $G$
  has a strongly $p^{e+1}$-embedded subgroup.

## Source correspondence

* Section 2 (orbit-stabilizer on $\pi_0 \mathcal{S}_{p,e}(G)$):
  `S_pe.card_piZero_eq_index_stab`, `S_pe.stab_lt_top_iff_disconnected`.
* Section 2, Lemma 1: `brown_coset_tfae`,
  `S_pe.stab_isStronglyPEmbedded_iff_disconnected`.
* Section 2, Corollary 2:
  `sPe_disconnected_iff_exists_stronglyPEmbedded`.
-/

public section

namespace Papers.arxiv_2512_22410

/-! ### 1. Orbit-Stabilizer on `π₀(S_{p,e}(G))` -/

private noncomputable def cosetEquivPiZero {G : Type*} [Group G] [Finite G] {p e : ℕ}
    [Fact p.Prime] (C : PosetPiZero (S_pe G p e)) :
    G ⧸ S_pe.stab C ≃ PosetPiZero (S_pe G p e) :=
  Equiv.ofBijective
    (fun q : G ⧸ S_pe.stab C =>
      Quotient.liftOn' q (fun g : G => S_pe.piZeroConjRight C g⁻¹) fun g₁ g₂ h => by
        have hmem : g₁⁻¹ * g₂ ∈ S_pe.stab C := QuotientGroup.leftRel_apply.mp h
        have hinv : g₂⁻¹ * g₁ ∈ S_pe.stab C := by
          simpa [mul_inv_rev] using (S_pe.stab C).inv_mem hmem
        have hstab : S_pe.piZeroConjRight C (g₂⁻¹ * g₁) = C := S_pe.mem_stab_iff.mp hinv
        calc S_pe.piZeroConjRight C g₁⁻¹
            = S_pe.piZeroConjRight (S_pe.piZeroConjRight C (g₂⁻¹ * g₁)) g₁⁻¹ := by rw [hstab]
          _ = S_pe.piZeroConjRight C (g₂⁻¹ * g₁ * g₁⁻¹) := S_pe.piZeroConjRight_mul _ _ _
          _ = S_pe.piZeroConjRight C g₂⁻¹ := by rw [mul_inv_cancel_right])
    ⟨by
        intro q₁ q₂ hq
        induction q₁ using Quotient.inductionOn' with | h g₁ =>
        induction q₂ using Quotient.inductionOn' with | h g₂ =>
        change S_pe.piZeroConjRight C g₁⁻¹ = S_pe.piZeroConjRight C g₂⁻¹ at hq
        apply QuotientGroup.eq.mpr
        rw [S_pe.mem_stab_iff]
        calc S_pe.piZeroConjRight C (g₁⁻¹ * g₂)
            = S_pe.piZeroConjRight (S_pe.piZeroConjRight C g₁⁻¹) g₂ :=
                (S_pe.piZeroConjRight_mul C g₁⁻¹ g₂).symm
          _ = S_pe.piZeroConjRight (S_pe.piZeroConjRight C g₂⁻¹) g₂ := by rw [hq]
          _ = S_pe.piZeroConjRight C (g₂⁻¹ * g₂) := S_pe.piZeroConjRight_mul C g₂⁻¹ g₂
          _ = C := by rw [inv_mul_cancel, S_pe.piZeroConjRight_one],
      by
        intro C'
        obtain ⟨g, rfl⟩ := S_pe.piZeroConjRight_transitive C C'
        refine ⟨(g⁻¹ : G), ?_⟩
        change S_pe.piZeroConjRight C g⁻¹⁻¹ = S_pe.piZeroConjRight C g
        rw [inv_inv]⟩

/-- The number of connected components of `S_{p,e}(G)` equals the index of the stabilizer of any
connected component `C ∈ π₀(S_{p,e}(G))`. -/
theorem S_pe.card_piZero_eq_index_stab {G : Type*} [Group G] [Finite G] {p e : ℕ} [Fact p.Prime]
    (C : PosetPiZero (S_pe G p e)) :
    Nat.card (PosetPiZero (S_pe G p e)) = (S_pe.stab C).index := by
  rw [Subgroup.index_eq_card]
  exact Nat.card_congr (cosetEquivPiZero C).symm

/-- For any connected component `C` of `S_{p,e}(G)`, its stabilizer is a proper subgroup of `G` if
and only if `S_{p,e}(G)` is disconnected. -/
theorem S_pe.stab_lt_top_iff_disconnected {G : Type*} [Group G] [Finite G] {p e : ℕ}
    [Fact p.Prime] (C : PosetPiZero (S_pe G p e)) :
    S_pe.stab C ≠ ⊤ ↔ PosetDisconnected (S_pe G p e) := by
  rw [posetDisconnected_def, S_pe.card_piZero_eq_index_stab C]
  have hne0 : (S_pe.stab C).index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have h1 : S_pe.stab C = ⊤ ↔ (S_pe.stab C).index = 1 := Subgroup.index_eq_one.symm
  rw [ne_eq, h1]
  omega

/-! ### 2. Internal Helpers for Brown's Characterization -/

private theorem conjSubgroup_normalizer {G : Type*} [Group G] (H : Subgroup G) (g : G) :
    conjSubgroup (Subgroup.normalizer (H : Set G)) g =
      Subgroup.normalizer ((conjSubgroup H g : Subgroup G) : Set G) := by
  ext x
  simp only [mem_conjSubgroup, mem_normalizer_iff_conjSubgroup_eq]
  constructor
  · intro h
    calc conjSubgroup (conjSubgroup H g) x
        = conjSubgroup H (g * x) := conjSubgroup_mul H g x
      _ = conjSubgroup H ((g * x * g⁻¹) * g) := by rw [inv_mul_cancel_right]
      _ = conjSubgroup (conjSubgroup H (g * x * g⁻¹)) g := (conjSubgroup_mul H _ g).symm
      _ = conjSubgroup H g := by rw [h]
  · intro h
    calc conjSubgroup H (g * x * g⁻¹)
        = conjSubgroup (conjSubgroup H (g * x)) g⁻¹ := (conjSubgroup_mul H (g * x) g⁻¹).symm
      _ = conjSubgroup (conjSubgroup (conjSubgroup H g) x) g⁻¹ := by
          rw [conjSubgroup_mul H g x]
      _ = conjSubgroup (conjSubgroup H g) g⁻¹ := by rw [h]
      _ = H := conjSubgroup_conjSubgroup_inv H g

private theorem conjSubgroup_eq_self_of_mem {G : Type*} [Group G] {M : Subgroup G} {m : G}
    (hm : m ∈ M) :
    conjSubgroup M m = M := by
  ext x
  rw [mem_conjSubgroup]
  exact ⟨fun hx => by simpa [mul_assoc] using M.mul_mem (M.mul_mem (M.inv_mem hm) hx) hm,
    fun hx => M.mul_mem (M.mul_mem hm hx) (M.inv_mem hm)⟩

private theorem le_of_conjSubgroup_le_of_mem {G : Type*} [Group G] {K M : Subgroup G} {m : G}
    (hm : m ∈ M) (h : conjSubgroup K m ≤ M) :
    K ≤ M := by
  calc K = conjSubgroup (conjSubgroup K m) m⁻¹ := (conjSubgroup_conjSubgroup_inv K m).symm
    _ ≤ conjSubgroup M m⁻¹ := conjSubgroup_mono h m⁻¹
    _ = M := conjSubgroup_eq_self_of_mem (M.inv_mem hm)

private theorem pow_dvd_natCard_sylow {G : Type*} [Group G] [Finite G] {p k : ℕ}
    [hp : Fact p.Prime] (hdvd : p ^ k ∣ Nat.card G) (S : Sylow p G) :
    p ^ k ∣ Nat.card ↥S.1 := by
  rw [S.card_eq_multiplicity]
  exact Nat.pow_dvd_pow p ((hp.out.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp hdvd)

private theorem isPGroup_subgroupOf {G : Type*} [Group G] {p : ℕ} {H M : Subgroup G}
    (hH : IsPGroup p H) :
    IsPGroup p (H.subgroupOf M) := by
  intro ⟨x, hx⟩
  obtain ⟨k, hk⟩ := hH ⟨x.1, hx⟩
  refine ⟨k, Subtype.ext (Subtype.ext ?_)⟩
  simpa using congrArg Subtype.val hk

private theorem natCard_subgroupOf_eq {G : Type*} [Group G] {H M : Subgroup G} (hHM : H ≤ M) :
    Nat.card ↥(H.subgroupOf M) = Nat.card ↥H := by
  rw [← Subgroup.card_map_of_injective M.subtype_injective, Subgroup.map_subgroupOf_eq_of_le hHM]

private theorem natCard_lt_of_lt {G : Type*} [Group G] [Finite G] {H K : Subgroup G}
    (hlt : H < K) :
    Nat.card ↥H < Nat.card ↥K := by
  have hle : H ≤ K := hlt.le
  obtain ⟨x, hxK, hxH⟩ := IsConcreteLE.exists_of_lt hlt
  have hsub : H.subgroupOf K ≠ ⊤ := by
    intro htop
    have hxmem : (⟨x, hxK⟩ : K) ∈ H.subgroupOf K := htop ▸ Subgroup.mem_top _
    exact hxH hxmem
  have hidx1 : (H.subgroupOf K).index ≠ 1 := fun h => hsub (Subgroup.index_eq_one.mp h)
  have hidx0 : (H.subgroupOf K).index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hmul : Nat.card ↥H * (H.subgroupOf K).index = Nat.card ↥K := by
    rw [← natCard_subgroupOf_eq hle]
    exact Subgroup.card_mul_index (H.subgroupOf K)
  have hpos : 0 < Nat.card ↥H := Nat.card_pos
  have hidx2 : 2 ≤ (H.subgroupOf K).index := by omega
  nlinarith

private theorem factorization_eq_of_sylow_le {G : Type*} [Group G] [Finite G] {p : ℕ}
    [hp : Fact p.Prime] {M : Subgroup G} {S : Sylow p G} (hSM : S.1 ≤ M) :
    (Nat.card ↥M).factorization p = (Nat.card G).factorization p := by
  have hMne : Nat.card ↥M ≠ 0 := Nat.card_pos.ne'
  have hGne : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have h1 : Nat.card ↥S.1 ∣ Nat.card ↥M := by
    rw [← natCard_subgroupOf_eq hSM]
    exact Subgroup.card_subgroup_dvd_card (S.1.subgroupOf M)
  have h2 : Nat.card ↥M ∣ Nat.card G := Subgroup.card_subgroup_dvd_card M
  have hle1 : (Nat.card G).factorization p ≤ (Nat.card ↥M).factorization p := by
    rw [S.card_eq_multiplicity] at h1
    exact (hp.out.pow_dvd_iff_le_factorization hMne).mp h1
  have hle2 : (Nat.card ↥M).factorization p ≤ (Nat.card G).factorization p :=
    (Nat.factorization_le_iff_dvd hMne hGne).mpr h2 p
  exact le_antisymm hle2 hle1

private theorem exists_mem_conjSubgroup_eq_in_subgroup {G : Type*} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] {M H₁ H₂ : Subgroup G}
    (hH₁M : H₁ ≤ M) (hH₂M : H₂ ≤ M)
    (hcard₁ : Nat.card ↥H₁ = p ^ (Nat.card ↥M).factorization p)
    (hcard₂ : Nat.card ↥H₂ = p ^ (Nat.card ↥M).factorization p) :
    ∃ m ∈ M, conjSubgroup H₁ m = H₂ := by
  let S₁ : Sylow p M := Sylow.ofCard (H₁.subgroupOf M) (by
    rw [natCard_subgroupOf_eq hH₁M, hcard₁])
  let S₂ : Sylow p M := Sylow.ofCard (H₂.subgroupOf M) (by
    rw [natCard_subgroupOf_eq hH₂M, hcard₂])
  obtain ⟨m, hm⟩ := MulAction.exists_smul_eq M S₁ S₂
  refine ⟨m⁻¹.1, m⁻¹.2, ?_⟩
  ext x
  rw [mem_conjSubgroup]
  have hinv_eq : (m⁻¹ : M).1⁻¹ = m.1 := by simp
  rw [hinv_eq]
  constructor
  · intro hx
    have hxM : x ∈ M := by
      have hmx : m⁻¹.1 * x * m.1 ∈ M := hH₁M hx
      simpa [mul_assoc] using M.mul_mem (M.mul_mem m.2 hmx) m⁻¹.2
    have hmem : (⟨x, hxM⟩ : M) ∈ S₂.1 := by
      rw [← hm, Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
        MulAut.smul_def, MulAut.conj_inv_apply]
      exact hx
    exact hmem
  · intro hx
    have hxM : x ∈ M := hH₂M hx
    have hmem : (⟨x, hxM⟩ : M) ∈ (m • S₁).1 := hm.symm ▸ hx
    rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
      MulAut.smul_def, MulAut.conj_inv_apply] at hmem
    exact hmem

private theorem exists_mem_conjSubgroup_le_in_subgroup {G : Type*} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] {M P S : Subgroup G}
    (hPM : P ≤ M) (hSM : S ≤ M) (hPP : IsPGroup p P)
    (hcardS : Nat.card ↥S = p ^ (Nat.card ↥M).factorization p) :
    ∃ m ∈ M, conjSubgroup P m ≤ S := by
  obtain ⟨T₀, hPT₀⟩ := (isPGroup_subgroupOf (M := M) hPP).exists_le_sylow
  let T : Subgroup G := T₀.1.map M.subtype
  have hTM : T ≤ M := by
    rintro _ ⟨y, _, rfl⟩
    exact y.2
  have hPT : P ≤ T := fun x hx => ⟨⟨x, hPM hx⟩, hPT₀ hx, rfl⟩
  have hTcard : Nat.card ↥T = p ^ (Nat.card ↥M).factorization p := by
    rw [Subgroup.card_map_of_injective M.subtype_injective, T₀.card_eq_multiplicity]
  obtain ⟨m, hm, hconj⟩ :=
    exists_mem_conjSubgroup_eq_in_subgroup hTM hSM hTcard hcardS
  exact ⟨m, hm, (conjSubgroup_mono hPT m).trans hconj.le⟩

private theorem not_dvd_index_of_isStronglyPEmbedded {G : Type*} [Group G] [Finite G] {p k : ℕ}
    [hp : Fact p.Prime] {M : Subgroup G} (hM : IsStronglyPEmbedded G p k M) :
    ¬ (p ∣ M.index) := by
  classical
  rcases isStronglyPEmbedded_iff.mp hM with ⟨_, hMdvd, hMsep⟩
  let e1 : G ⧸ M := (1 : G)
  let α := {q : G ⧸ M // q ≠ e1}
  have hact_ne : ∀ (m : M) (q : G ⧸ M), q ≠ e1 → m • q ≠ e1 := by
    intro m q hq h1
    apply hq
    have hmul : m⁻¹ • (m • q) = m⁻¹ • e1 := congrArg (m⁻¹ • ·) h1
    rw [inv_smul_smul] at hmul
    rw [hmul]
    change ((m⁻¹.1 * 1 : G) : G ⧸ M) = ((1 : G) : G ⧸ M)
    rw [mul_one, QuotientGroup.eq]
    simp
  let _ : SMul M α := ⟨fun m q => ⟨m • q.1, hact_ne m q.1 q.2⟩⟩
  let _ : MulAction M α :=
    { one_smul := fun q => Subtype.ext (one_smul M q.1)
      mul_smul := fun m₁ m₂ q => Subtype.ext (mul_smul m₁ m₂ q.1) }
  have hstab_dvd : ∀ q : α, p ∣ (MulAction.stabilizer M q).index := by
    intro ⟨q, hq⟩
    induction q using Quotient.inductionOn' with | h x =>
    have hxM : x ∉ M := by
      intro hx
      apply hq
      change (x : G ⧸ M) = ((1 : G) : G ⧸ M)
      rw [QuotientGroup.eq]
      simpa using M.inv_mem hx
    have hstab_eq : MulAction.stabilizer M (⟨(x : G ⧸ M), hq⟩ : α) =
        (M ⊓ conjSubgroup M x⁻¹).subgroupOf M := by
      ext ⟨m, hm⟩
      change (⟨m • (x : G ⧸ M), _⟩ : α) = ⟨(x : G ⧸ M), hq⟩ ↔
        m ∈ M ∧ m ∈ conjSubgroup M x⁻¹
      rw [Subtype.mk.injEq, mem_conjSubgroup, inv_inv]
      change ((m * x : G) : G ⧸ M) = (x : G ⧸ M) ↔ m ∈ M ∧ x⁻¹ * m * x ∈ M
      rw [QuotientGroup.eq]
      constructor
      · intro h
        have h' : x⁻¹ * m⁻¹ * x ∈ M := by simpa [mul_inv_rev, mul_assoc] using h
        have hinv : x⁻¹ * m * x ∈ M := by
          simpa [mul_inv_rev, mul_assoc] using M.inv_mem h'
        exact ⟨hm, hinv⟩
      · rintro ⟨_, h⟩
        have hinv : x⁻¹ * m⁻¹ * x ∈ M := by
          simpa [mul_inv_rev, mul_assoc] using M.inv_mem h
        simpa [mul_inv_rev, mul_assoc] using hinv
    by_contra hndvd
    have hcop : Nat.Coprime (p ^ k) (MulAction.stabilizer M (⟨(x : G ⧸ M), hq⟩ : α)).index :=
      (hp.out.coprime_iff_not_dvd.mpr hndvd).pow_left k
    have hmul : Nat.card ↥(MulAction.stabilizer M (⟨(x : G ⧸ M), hq⟩ : α)) *
        (MulAction.stabilizer M (⟨(x : G ⧸ M), hq⟩ : α)).index = Nat.card ↥M :=
      Subgroup.card_mul_index _
    have hdvd_stab : p ^ k ∣ Nat.card ↥(MulAction.stabilizer M (⟨(x : G ⧸ M), hq⟩ : α)) := by
      apply hcop.dvd_of_dvd_mul_right
      rw [hmul]
      exact hMdvd
    rw [hstab_eq, natCard_subgroupOf_eq inf_le_left] at hdvd_stab
    exact hMsep x⁻¹ (fun h => hxM (by simpa using M.inv_mem h)) hdvd_stab
  have hcard_alpha : p ∣ Nat.card α := by
    let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient M α)
    rw [Nat.card_congr (MulAction.selfEquivSigmaOrbitsQuotientStabilizer M α), Nat.card_sigma]
    refine Finset.dvd_sum fun ω _ => ?_
    rw [← Subgroup.index_eq_card]
    exact hstab_dvd ω.out
  have hcard_quot : Nat.card (G ⧸ M) = Nat.card α + 1 := by
    let _ := Fintype.ofFinite α
    have heq : (G ⧸ M) ≃ Option α :=
      { toFun := fun q => if h : q = e1 then none else some ⟨q, h⟩
        invFun := fun o => o.elim e1 Subtype.val
        left_inv := fun q => by
          by_cases h : q = e1 <;> simp [h]
        right_inv := fun o => by
          cases o with
          | none => simp
          | some q => simp [q.2] }
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_option,
      Nat.card_eq_fintype_card]
  intro hpdvd
  rw [Subgroup.index_eq_card, hcard_quot] at hpdvd
  have hp1 : p ∣ 1 := (Nat.dvd_add_right hcard_alpha).mp hpdvd
  exact hp.out.not_dvd_one hp1

private theorem comp_le_iff_of_isStronglyPEmbedded {G : Type*} [Group G] [Finite G] {p e : ℕ}
    [Fact p.Prime] {M : Subgroup G}
    (hM : IsStronglyPEmbedded G p (e + 1) M)
    (hfact : (Nat.card ↥M).factorization p = (Nat.card G).factorization p)
    {A B : S_pe G p e} (hAB : posetCompRel (S_pe G p e) A B) :
    A.1 ≤ M ↔ B.1 ≤ M := by
  have hMsep := (isStronglyPEmbedded_iff.mp hM).2.2
  refine posetCompRel_ind (P := fun X Y => X.1 ≤ M ↔ Y.1 ≤ M)
    (fun X Y hXY => ?_) (fun _ => Iff.rfl) (fun _ _ h => h.symm)
    (fun _ _ _ h1 h2 => h1.trans h2) hAB
  have hXY' : X.1 ≤ Y.1 := hXY
  constructor
  · intro hXM
    obtain ⟨Q₁₀, hXQ₁₀⟩ := (isPGroup_subgroupOf (M := M) X.2.1).exists_le_sylow
    let Q₁G : Subgroup G := Q₁₀.1.map M.subtype
    have hQ₁M : Q₁G ≤ M := by
      rintro _ ⟨y, _, rfl⟩
      exact y.2
    have hQ₁card : Nat.card ↥Q₁G = p ^ (Nat.card G).factorization p := by
      rw [Subgroup.card_map_of_injective M.subtype_injective, Q₁₀.card_eq_multiplicity, hfact]
    let Q₁ : Sylow p G := Sylow.ofCard Q₁G hQ₁card
    have hQ₁val : Q₁.1 = Q₁G := rfl
    obtain ⟨Q₂, hYQ₂⟩ := Y.2.1.exists_le_sylow
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G Q₁ Q₂
    have hconj : conjSubgroup Q₁G g⁻¹ = Q₂.1 := by
      ext z
      rw [mem_conjSubgroup, inv_inv]
      change g⁻¹ * z * g ∈ Q₁.1 ↔ z ∈ Q₂.1
      rw [← hg, Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
        MulAut.smul_def, MulAut.conj_inv_apply]
    have hXinf : X.1 ≤ M ⊓ conjSubgroup M g⁻¹ := by
      refine le_inf hXM ?_
      calc X.1 ≤ Y.1 := hXY'
        _ ≤ Q₂.1 := hYQ₂
        _ = conjSubgroup Q₁G g⁻¹ := hconj.symm
        _ ≤ conjSubgroup M g⁻¹ := conjSubgroup_mono hQ₁M g⁻¹
    have hdvd : p ^ (e + 1) ∣ Nat.card ↥(M ⊓ conjSubgroup M g⁻¹) := by
      have hXdvd : p ^ (e + 1) ∣ Nat.card ↥X.1 := (prime_pow_lt_card_iff_dvd X.2.1).mp X.2.2
      have hXle : Nat.card ↥X.1 ∣ Nat.card ↥(M ⊓ conjSubgroup M g⁻¹) := by
        rw [← natCard_subgroupOf_eq hXinf]
        exact Subgroup.card_subgroup_dvd_card _
      exact hXdvd.trans hXle
    have hgM : g⁻¹ ∈ M := by
      by_contra hnot
      exact hMsep g⁻¹ hnot hdvd
    calc Y.1 ≤ Q₂.1 := hYQ₂
      _ = conjSubgroup Q₁G g⁻¹ := hconj.symm
      _ ≤ conjSubgroup M g⁻¹ := conjSubgroup_mono hQ₁M g⁻¹
      _ = M := conjSubgroup_eq_self_of_mem hgM
  · intro hYM
    exact hXY'.trans hYM

private theorem lt_inf_normalizer_of_isPGroup {G : Type*} [Group G] [Finite G] {p : ℕ}
    [hp : Fact p.Prime] {H Q : Subgroup G} (hQP : IsPGroup p Q) (hlt : H < Q) :
    H < Q ⊓ Subgroup.normalizer (H : Set G) := by
  classical
  have hle : H ≤ Q ⊓ Subgroup.normalizer (H : Set G) := le_inf hlt.le Subgroup.le_normalizer
  refine lt_of_le_of_ne hle fun heq => ?_
  let H' : Subgroup Q := H.subgroupOf Q
  have hH'ne : H' ≠ ⊤ := by
    obtain ⟨x, hxQ, hxH⟩ := IsConcreteLE.exists_of_lt hlt
    intro htop
    have : (⟨x, hxQ⟩ : Q) ∈ H' := htop ▸ Subgroup.mem_top _
    exact hxH this
  have hidx_dvd : p ∣ H'.index := by
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hQP
    have hdvd : H'.index ∣ p ^ n := hn ▸ Subgroup.index_dvd_card H'
    obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow hp.out).mp hdvd
    have hm0 : m ≠ 0 := fun h0 =>
      hH'ne (Subgroup.index_eq_one.mp (by rwa [h0, pow_zero] at hm))
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    rw [hm, pow_succ]
    exact dvd_mul_left p (p ^ r)
  let e1 : Q ⧸ H' := (1 : Q)
  let α := {q : Q ⧸ H' // q ≠ e1}
  have hact_ne : ∀ (h : H') (q : Q ⧸ H'), q ≠ e1 → h • q ≠ e1 := by
    intro h q hq h1
    apply hq
    have hmul : h⁻¹ • (h • q) = h⁻¹ • e1 := congrArg (h⁻¹ • ·) h1
    rw [inv_smul_smul] at hmul
    rw [hmul]
    change ((h⁻¹.1 * 1 : Q) : Q ⧸ H') = ((1 : Q) : Q ⧸ H')
    rw [mul_one, QuotientGroup.eq]
    simp
  let _ : SMul H' α := ⟨fun h q => ⟨h • q.1, hact_ne h q.1 q.2⟩⟩
  let _ : MulAction H' α :=
    { one_smul := fun q => Subtype.ext (one_smul H' q.1)
      mul_smul := fun h₁ h₂ q => Subtype.ext (mul_smul h₁ h₂ q.1) }
  have hstab_dvd : ∀ q : α, p ∣ (MulAction.stabilizer H' q).index := by
    intro ⟨q, hq⟩
    induction q using Quotient.inductionOn' with | h x =>
    have hxH : x.1 ∉ H := by
      intro hx
      apply hq
      change (x : Q ⧸ H') = ((1 : Q) : Q ⧸ H')
      rw [QuotientGroup.eq]
      simpa using H'.inv_mem hx
    have hstab_ne : MulAction.stabilizer H' (⟨(x : Q ⧸ H'), hq⟩ : α) ≠ ⊤ := by
      intro htop
      have hsub : H ≤ conjSubgroup H x.1⁻¹ := by
        intro y hy
        rw [mem_conjSubgroup, inv_inv]
        have hmem : (⟨⟨y⁻¹, hlt.le (H.inv_mem hy)⟩, H.inv_mem hy⟩ : H') ∈
            MulAction.stabilizer H' (⟨(x : Q ⧸ H'), hq⟩ : α) :=
          htop ▸ Subgroup.mem_top _
        have hact : ((⟨y⁻¹, hlt.le (H.inv_mem hy)⟩ * x : Q) : Q ⧸ H') = (x : Q ⧸ H') :=
          congrArg Subtype.val hmem
        rw [QuotientGroup.eq] at hact
        change ((⟨y⁻¹, hlt.le (H.inv_mem hy)⟩ * x : Q)⁻¹ * x : Q).1 ∈ H at hact
        simpa [mul_inv_rev, mul_assoc] using hact
      have hconj_eq : conjSubgroup H x.1⁻¹ = H := by
        by_contra hne
        have hlt_c : H < conjSubgroup H x.1⁻¹ := lt_of_le_of_ne hsub (Ne.symm hne)
        have hlt_card : Nat.card ↥H < Nat.card ↥(conjSubgroup H x.1⁻¹) := natCard_lt_of_lt hlt_c
        rw [natCard_conjSubgroup] at hlt_card
        exact lt_irrefl _ hlt_card
      have hxnorm : x.1 ∈ Subgroup.normalizer (H : Set G) := by
        have hinv : x.1⁻¹ ∈ Subgroup.normalizer (H : Set G) :=
          mem_normalizer_iff_conjSubgroup_eq.mpr hconj_eq
        simpa using (Subgroup.normalizer (H : Set G)).inv_mem hinv
      have hxmem : x.1 ∈ H := heq ▸ (⟨x.2, hxnorm⟩ : x.1 ∈ Q ⊓ Subgroup.normalizer (H : Set G))
      exact hxH hxmem
    have hH'p : IsPGroup p H' := isPGroup_subgroupOf (hQP.to_le hlt.le)
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hH'p
    have hdvd : (MulAction.stabilizer H' (⟨(x : Q ⧸ H'), hq⟩ : α)).index ∣ p ^ n :=
      hn ▸ Subgroup.index_dvd_card _
    obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow hp.out).mp hdvd
    have hm0 : m ≠ 0 := fun h0 =>
      hstab_ne (Subgroup.index_eq_one.mp (by rwa [h0, pow_zero] at hm))
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    rw [hm, pow_succ]
    exact dvd_mul_left p (p ^ r)
  have hcard_alpha : p ∣ Nat.card α := by
    let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient H' α)
    rw [Nat.card_congr (MulAction.selfEquivSigmaOrbitsQuotientStabilizer H' α), Nat.card_sigma]
    refine Finset.dvd_sum fun ω _ => ?_
    rw [← Subgroup.index_eq_card]
    exact hstab_dvd ω.out
  have hcard_quot : Nat.card (Q ⧸ H') = Nat.card α + 1 := by
    let _ := Fintype.ofFinite α
    have heq' : (Q ⧸ H') ≃ Option α :=
      { toFun := fun q => if h : q = e1 then none else some ⟨q, h⟩
        invFun := fun o => o.elim e1 Subtype.val
        left_inv := fun q => by
          by_cases h : q = e1 <;> simp [h]
        right_inv := fun o => by
          cases o with
          | none => simp
          | some q => simp [q.2] }
    rw [Nat.card_congr heq', Nat.card_eq_fintype_card, Fintype.card_option,
      Nat.card_eq_fintype_card]
  rw [Subgroup.index_eq_card, hcard_quot] at hidx_dvd
  have hp1 : p ∣ 1 := (Nat.dvd_add_right hcard_alpha).mp hidx_dvd
  exact hp.out.not_dvd_one hp1

/-! ### 3. Brown's Theorem (Lemma 1) and Disconnectedness Corollary (Corollary 2) -/

/-- Brown's characterization (Proposition 7 of Brown 2000; Lemma 1): for a finite
group `G` with `p ^ (e + 1) ∣ |G|` and a proper subgroup `M < G`, five conditions characterizing
when `M` contains a component stabilizer of `S_{p,e}(G)` (equivalently, when `M` is strongly
`p ^ (e + 1)`-embedded in `G`) are equivalent. -/
theorem brown_coset_tfae {G : Type*} [Group G] [Finite G] {p e : ℕ} [hp : Fact p.Prime]
    (hdvd : p ^ (e + 1) ∣ Nat.card G) {M : Subgroup G} (hM : M ≠ ⊤) :
    List.TFAE
      [ ∃ C : PosetPiZero (S_pe G p e), S_pe.stab C ≤ M,
        ∃ S : Sylow p G, ∀ P : S_pe G p e, P.1 ≤ S.1 →
          Subgroup.normalizer (P.1 : Set G) ≤ M,
        p ^ (e + 1) ∣ Nat.card ↥M ∧ ∀ P : S_pe G p e, P.1 ≤ M →
          Subgroup.normalizer (P.1 : Set G) ≤ M,
        (∃ S : Sylow p G, Subgroup.normalizer (S.1 : Set G) ≤ M) ∧
          ∀ P : S_pe G p e, P.1 ≤ M →
            ∀ Q : Subgroup G, IsPGroup p Q → P.1 ≤ Q → Q ≤ M,
        IsStronglyPEmbedded G p (e + 1) M ] := by
  tfae_have 1 → 2 := by
    rintro ⟨C, hCM⟩
    obtain ⟨S, hS, rfl⟩ := S_pe.exists_sylow_in_component C
    refine ⟨S, fun P hPS g hg => hCM ?_⟩
    have hPeq : (⟦P⟧ : PosetPiZero (S_pe G p e)) = ⟦⟨S.1, S.isPGroup, hS⟩⟧ :=
      posetCompRel_iff_quotient_eq.mp
        (posetCompRel_of_le (X := S_pe G p e) (y := ⟨S.1, S.isPGroup, hS⟩) hPS)
    rw [S_pe.mem_stab_iff, ← hPeq, S_pe.piZeroConjRight_mk]
    congr 1
    apply Subtype.ext
    rw [S_pe.conj_val]
    exact mem_normalizer_iff_conjSubgroup_eq.mp hg
  tfae_have 2 → 3 := by
    rintro ⟨S, hS⟩
    have hSdvd : p ^ (e + 1) ∣ Nat.card ↥S.1 := pow_dvd_natCard_sylow hdvd S
    have hSlt : p ^ e < Nat.card ↥S.1 := (prime_pow_lt_card_iff_dvd S.isPGroup).mpr hSdvd
    have hNS : Subgroup.normalizer (S.1 : Set G) ≤ M :=
      hS ⟨S.1, S.isPGroup, hSlt⟩ le_rfl
    have hSM : S.1 ≤ M := Subgroup.le_normalizer.trans hNS
    have hMdvd : p ^ (e + 1) ∣ Nat.card ↥M := by
      have hSMdvd : Nat.card ↥S.1 ∣ Nat.card ↥M := by
        rw [← natCard_subgroupOf_eq hSM]
        exact Subgroup.card_subgroup_dvd_card _
      exact hSdvd.trans hSMdvd
    refine ⟨hMdvd, fun P hPM => ?_⟩
    have hScard : Nat.card ↥S.1 = p ^ (Nat.card ↥M).factorization p := by
      rw [S.card_eq_multiplicity, factorization_eq_of_sylow_le hSM]
    obtain ⟨m, hm, hconj⟩ :=
      exists_mem_conjSubgroup_le_in_subgroup hPM hSM P.2.1 hScard
    have hnorm : Subgroup.normalizer ((P.conj m).1 : Set G) ≤ M :=
      hS (P.conj m) (by rw [S_pe.conj_val]; exact hconj)
    rw [S_pe.conj_val, ← conjSubgroup_normalizer] at hnorm
    exact le_of_conjSubgroup_le_of_mem hm hnorm
  tfae_have 3 → 4 := by
    rintro ⟨hMdvd, hMnorm⟩
    constructor
    · obtain ⟨S₀⟩ := (inferInstance : Nonempty (Sylow p M))
      let S_G : Subgroup G := S₀.1.map M.subtype
      have hS_GM : S_G ≤ M := by
        rintro _ ⟨y, _, rfl⟩
        exact y.2
      have hS_GP : IsPGroup p S_G := S₀.isPGroup.map _
      have hS_Gcard : Nat.card ↥S_G = p ^ (Nat.card ↥M).factorization p := by
        rw [Subgroup.card_map_of_injective M.subtype_injective, S₀.card_eq_multiplicity]
      have hS_Gdvd : p ^ (e + 1) ∣ Nat.card ↥S_G := by
        rw [Subgroup.card_map_of_injective M.subtype_injective]
        exact pow_dvd_natCard_sylow hMdvd S₀
      have hS_Glt : p ^ e < Nat.card ↥S_G := (prime_pow_lt_card_iff_dvd hS_GP).mpr hS_Gdvd
      obtain ⟨T, hST⟩ := hS_GP.exists_le_sylow
      have hEq : S_G = T.1 := by
        by_contra hne
        have hlt : S_G < T.1 := lt_of_le_of_ne hST hne
        have hlt' : S_G < T.1 ⊓ Subgroup.normalizer (S_G : Set G) :=
          lt_inf_normalizer_of_isPGroup T.isPGroup hlt
        let K := T.1 ⊓ Subgroup.normalizer (S_G : Set G)
        have hKM : K ≤ M := inf_le_right.trans (hMnorm ⟨S_G, hS_GP, hS_Glt⟩ hS_GM)
        have hKP : IsPGroup p K := T.isPGroup.to_le inf_le_left
        obtain ⟨r, hr⟩ := IsPGroup.iff_card.mp hKP
        have hKdvdM : p ^ r ∣ Nat.card ↥M := by
          rw [← hr, ← natCard_subgroupOf_eq hKM]
          exact Subgroup.card_subgroup_dvd_card _
        have hKle : Nat.card ↥K ≤ Nat.card ↥S_G := by
          rw [hr, hS_Gcard]
          exact Nat.pow_le_pow_right hp.out.pos
            ((hp.out.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp hKdvdM)
        have hlt_card : Nat.card ↥S_G < Nat.card ↥K := natCard_lt_of_lt hlt'
        omega
      refine ⟨T, ?_⟩
      rw [← hEq]
      exact hMnorm ⟨S_G, hS_GP, hS_Glt⟩ hS_GM
    · intro P hPM Q hQP hPQ
      by_contra hnot
      have hlt : Q ⊓ M < Q := lt_of_le_of_ne inf_le_left (fun h => hnot (h ▸ inf_le_right))
      have hPinf : P.1 ≤ Q ⊓ M := le_inf hPQ hPM
      have hinfP : IsPGroup p (Q ⊓ M : Subgroup G) := hQP.to_le inf_le_left
      have hinflt : p ^ e < Nat.card ↥(Q ⊓ M : Subgroup G) :=
        lt_of_lt_of_le P.2.2 (Subgroup.card_le_of_le hPinf)
      have hnormM : Subgroup.normalizer ((Q ⊓ M : Subgroup G) : Set G) ≤ M :=
        hMnorm ⟨Q ⊓ M, hinfP, hinflt⟩ inf_le_right
      have hlt' : Q ⊓ M < Q ⊓ Subgroup.normalizer ((Q ⊓ M : Subgroup G) : Set G) :=
        lt_inf_normalizer_of_isPGroup hQP hlt
      have hle' : Q ⊓ Subgroup.normalizer ((Q ⊓ M : Subgroup G) : Set G) ≤ Q ⊓ M :=
        inf_le_inf_left Q hnormM
      exact (lt_of_lt_of_le hlt' hle').false
  tfae_have 4 → 5 := by
    rintro ⟨⟨S, hNS⟩, hle⟩
    have hSM : S.1 ≤ M := Subgroup.le_normalizer.trans hNS
    have hSdvd : p ^ (e + 1) ∣ Nat.card ↥S.1 := pow_dvd_natCard_sylow hdvd S
    have hMdvd : p ^ (e + 1) ∣ Nat.card ↥M := by
      have hSMdvd : Nat.card ↥S.1 ∣ Nat.card ↥M := by
        rw [← natCard_subgroupOf_eq hSM]
        exact Subgroup.card_subgroup_dvd_card _
      exact hSdvd.trans hSMdvd
    refine isStronglyPEmbedded_iff.mpr ⟨hM, hMdvd, fun x hxM hxdvd => ?_⟩
    obtain ⟨Q₀⟩ := (inferInstance : Nonempty (Sylow p ↥(M ⊓ conjSubgroup M x)))
    let Q : Subgroup G := Q₀.1.map (M ⊓ conjSubgroup M x).subtype
    have hQinf : Q ≤ M ⊓ conjSubgroup M x := by
      rintro _ ⟨y, _, rfl⟩
      exact y.2
    have hQM : Q ≤ M := hQinf.trans inf_le_left
    have hQP : IsPGroup p Q := Q₀.isPGroup.map _
    have hQdvd : p ^ (e + 1) ∣ Nat.card ↥Q := by
      rw [Subgroup.card_map_of_injective (M ⊓ conjSubgroup M x).subtype_injective]
      exact pow_dvd_natCard_sylow hxdvd Q₀
    have hQlt : p ^ e < Nat.card ↥Q := (prime_pow_lt_card_iff_dvd hQP).mpr hQdvd
    obtain ⟨H₀, hQH₀⟩ := (isPGroup_subgroupOf (M := M) hQP).exists_le_sylow
    let H : Subgroup G := H₀.1.map M.subtype
    have hHM : H ≤ M := by
      rintro _ ⟨y, _, rfl⟩
      exact y.2
    have hQH : Q ≤ H := fun y hy => ⟨⟨y, hQM hy⟩, hQH₀ hy, rfl⟩
    have hHP : IsPGroup p H := H₀.isPGroup.map _
    have hHcard : Nat.card ↥H = p ^ (Nat.card ↥M).factorization p := by
      rw [Subgroup.card_map_of_injective M.subtype_injective, H₀.card_eq_multiplicity]
    have hQinvM : conjSubgroup Q x⁻¹ ≤ M := by
      calc conjSubgroup Q x⁻¹
          ≤ conjSubgroup (M ⊓ conjSubgroup M x) x⁻¹ := conjSubgroup_mono hQinf x⁻¹
        _ = conjSubgroup M x⁻¹ ⊓ conjSubgroup (conjSubgroup M x) x⁻¹ := conjSubgroup_inf _ _ _
        _ = conjSubgroup M x⁻¹ ⊓ M := by rw [conjSubgroup_conjSubgroup_inv]
        _ ≤ M := inf_le_right
    have hQinvP : IsPGroup p (conjSubgroup Q x⁻¹) := isPGroup_conjSubgroup hQP x⁻¹
    have hQinvlt : p ^ e < Nat.card ↥(conjSubgroup Q x⁻¹) := by
      rw [natCard_conjSubgroup]
      exact hQlt
    have hHinvM : conjSubgroup H x⁻¹ ≤ M :=
      hle ⟨conjSubgroup Q x⁻¹, hQinvP, hQinvlt⟩ hQinvM
        (conjSubgroup H x⁻¹) (isPGroup_conjSubgroup hHP x⁻¹) (conjSubgroup_mono hQH x⁻¹)
    have hScard : Nat.card ↥S.1 = p ^ (Nat.card ↥M).factorization p := by
      rw [S.card_eq_multiplicity, factorization_eq_of_sylow_le hSM]
    have hHinvcard : Nat.card ↥(conjSubgroup H x⁻¹) = p ^ (Nat.card ↥M).factorization p := by
      rw [natCard_conjSubgroup, hHcard]
    obtain ⟨m, hm, hmEq⟩ :=
      exists_mem_conjSubgroup_eq_in_subgroup hSM hHM hScard hHcard
    obtain ⟨m', hm', hm'Eq⟩ :=
      exists_mem_conjSubgroup_eq_in_subgroup hSM hHinvM hScard hHinvcard
    have hconjS : conjSubgroup S.1 (m' * x * m⁻¹) = S.1 := by
      calc conjSubgroup S.1 (m' * x * m⁻¹)
          = conjSubgroup (conjSubgroup S.1 (m' * x)) m⁻¹ :=
              (conjSubgroup_mul S.1 (m' * x) m⁻¹).symm
        _ = conjSubgroup (conjSubgroup (conjSubgroup S.1 m') x) m⁻¹ := by
              rw [conjSubgroup_mul S.1 m' x]
        _ = conjSubgroup (conjSubgroup (conjSubgroup H x⁻¹) x) m⁻¹ := by rw [hm'Eq]
        _ = conjSubgroup H m⁻¹ := by
              rw [conjSubgroup_mul H x⁻¹ x, inv_mul_cancel, conjSubgroup_one]
        _ = conjSubgroup (conjSubgroup S.1 m) m⁻¹ := by rw [hmEq]
        _ = S.1 := conjSubgroup_conjSubgroup_inv S.1 m
    have hmemNS : m' * x * m⁻¹ ∈ M :=
      hNS (mem_normalizer_iff_conjSubgroup_eq.mpr hconjS)
    have hx : x ∈ M := by
      simpa [mul_assoc] using M.mul_mem (M.mul_mem (M.inv_mem hm') hmemNS) hm
    exact hxM hx
  tfae_have 5 → 1 := by
    intro h5
    have h5' := isStronglyPEmbedded_iff.mp h5
    have hndvd : ¬ (p ∣ M.index) := not_dvd_index_of_isStronglyPEmbedded h5
    have hfact : (Nat.card ↥M).factorization p = (Nat.card G).factorization p := by
      have hmul : Nat.card ↥M * M.index = Nat.card G := Subgroup.card_mul_index M
      rw [← hmul, Nat.factorization_mul Nat.card_pos.ne' Subgroup.index_ne_zero_of_finite,
        Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]
    obtain ⟨P₀⟩ := (inferInstance : Nonempty (Sylow p M))
    let P : Subgroup G := P₀.1.map M.subtype
    have hPM : P ≤ M := by
      rintro _ ⟨y, _, rfl⟩
      exact y.2
    have hPP : IsPGroup p P := P₀.isPGroup.map _
    have hPcard : Nat.card ↥P = p ^ (Nat.card ↥M).factorization p := by
      rw [Subgroup.card_map_of_injective M.subtype_injective, P₀.card_eq_multiplicity]
    have hPdvd : p ^ (e + 1) ∣ Nat.card ↥P := by
      rw [Subgroup.card_map_of_injective M.subtype_injective]
      exact pow_dvd_natCard_sylow h5'.2.1 P₀
    have hPlt : p ^ e < Nat.card ↥P := (prime_pow_lt_card_iff_dvd hPP).mpr hPdvd
    let P' : S_pe G p e := ⟨P, hPP, hPlt⟩
    refine ⟨⟦P'⟧, fun g hg => ?_⟩
    rw [S_pe.mem_stab_iff, S_pe.piZeroConjRight_mk] at hg
    have hrel : posetCompRel (S_pe G p e) P' (P'.conj g) :=
      posetCompRel_iff_quotient_eq.mpr hg.symm
    have hPgM : conjSubgroup P g ≤ M := by
      simpa [S_pe.conj_val] using (comp_le_iff_of_isStronglyPEmbedded h5 hfact hrel).mp hPM
    have hPgcard : Nat.card ↥(conjSubgroup P g) = p ^ (Nat.card ↥M).factorization p := by
      rw [natCard_conjSubgroup, hPcard]
    obtain ⟨m, hm, hmEq⟩ :=
      exists_mem_conjSubgroup_eq_in_subgroup hPM hPgM hPcard hPgcard
    have hconjEq : conjSubgroup P (g * m⁻¹) = P := by
      calc conjSubgroup P (g * m⁻¹)
          = conjSubgroup (conjSubgroup P g) m⁻¹ := (conjSubgroup_mul P g m⁻¹).symm
        _ = conjSubgroup (conjSubgroup P m) m⁻¹ := by rw [hmEq]
        _ = P := conjSubgroup_conjSubgroup_inv P m
    have hPinf : P ≤ M ⊓ conjSubgroup M (g * m⁻¹) := by
      refine le_inf hPM ?_
      rw [← hconjEq]
      exact conjSubgroup_mono hPM (g * m⁻¹)
    have hinfdvd : p ^ (e + 1) ∣ Nat.card ↥(M ⊓ conjSubgroup M (g * m⁻¹)) := by
      have hPle : Nat.card ↥P ∣ Nat.card ↥(M ⊓ conjSubgroup M (g * m⁻¹)) := by
        rw [← natCard_subgroupOf_eq hPinf]
        exact Subgroup.card_subgroup_dvd_card _
      exact hPdvd.trans hPle
    have hgmM : g * m⁻¹ ∈ M := by
      by_contra hnot
      exact h5'.2.2 (g * m⁻¹) hnot hinfdvd
    simpa [mul_assoc] using M.mul_mem hgmM hm
  tfae_finish

/-- For any connected component `C` of `S_{p,e}(G)`, its stabilizer `S_pe.stab C` is strongly
`p ^ (e + 1)`-embedded in `G` if and only if `S_{p,e}(G)` is disconnected. -/
theorem S_pe.stab_isStronglyPEmbedded_iff_disconnected {G : Type*} [Group G] [Finite G]
    {p e : ℕ} [Fact p.Prime] (C : PosetPiZero (S_pe G p e)) :
    IsStronglyPEmbedded G p (e + 1) (S_pe.stab C) ↔ PosetDisconnected (S_pe G p e) := by
  constructor
  · intro h
    exact (S_pe.stab_lt_top_iff_disconnected C).mp (isStronglyPEmbedded_iff.mp h).1
  · intro hdisc
    obtain ⟨H, rfl⟩ := Quotient.exists_rep C
    have hdvd : p ^ (e + 1) ∣ Nat.card G :=
      ((prime_pow_lt_card_iff_dvd H.2.1).mp H.2.2).trans (Subgroup.card_subgroup_dvd_card H.1)
    have hne : S_pe.stab ⟦H⟧ ≠ ⊤ := (S_pe.stab_lt_top_iff_disconnected ⟦H⟧).mpr hdisc
    have hiff : (∃ C' : PosetPiZero (S_pe G p e), S_pe.stab C' ≤ S_pe.stab ⟦H⟧) ↔
        IsStronglyPEmbedded G p (e + 1) (S_pe.stab ⟦H⟧) :=
      (brown_coset_tfae hdvd hne).out 1 5
    exact hiff.mp ⟨⟦H⟧, le_rfl⟩

/-- Corollary 2: for a finite group `G`, a prime `p`, and `e ≥ 0`, the poset
`S_{p,e}(G)` is disconnected if and only if `G` has a strongly `p ^ (e + 1)`-embedded subgroup. -/
theorem sPe_disconnected_iff_exists_stronglyPEmbedded {G : Type*} [Group G] [Finite G]
    {p e : ℕ} [Fact p.Prime] :
    PosetDisconnected (S_pe G p e) ↔ ∃ M : Subgroup G, IsStronglyPEmbedded G p (e + 1) M := by
  constructor
  · intro hdisc
    have hpos : 0 < Nat.card (PosetPiZero (S_pe G p e)) :=
      lt_trans Nat.zero_lt_one (posetDisconnected_def (S_pe G p e) ▸ hdisc)
    have hne : Nonempty (PosetPiZero (S_pe G p e)) := (Nat.card_pos_iff.mp hpos).1
    obtain ⟨C⟩ := hne
    exact ⟨S_pe.stab C, (S_pe.stab_isStronglyPEmbedded_iff_disconnected C).mpr hdisc⟩
  · rintro ⟨M, hM⟩
    have hM' := isStronglyPEmbedded_iff.mp hM
    have hdvd : p ^ (e + 1) ∣ Nat.card G :=
      hM'.2.1.trans (Subgroup.card_subgroup_dvd_card M)
    have hiff : IsStronglyPEmbedded G p (e + 1) M ↔
        ∃ C : PosetPiZero (S_pe G p e), S_pe.stab C ≤ M :=
      (brown_coset_tfae hdvd hM'.1).out 5 1
    obtain ⟨C, hCM⟩ := hiff.mp hM
    have hne : S_pe.stab C ≠ ⊤ := fun htop => hM'.1 (top_le_iff.mp (htop ▸ hCM))
    exact (S_pe.stab_lt_top_iff_disconnected C).mp hne

end Papers.arxiv_2512_22410
