import Fertility.Counting
import Fertility.Seeds

namespace Fertility
open List

inductive Mode | hare | tortoise
open Mode
def leftBound (s : Mode) (m : Nat) := match s with | hare => m | tortoise => m+1
def rightBound (s : Mode) (m : Nat) := match s with | hare => m+1 | tortoise => m
/-- En la liebre se elige el primer máximo, en la tortuga el último.
Las cotas se escriben sobre las salidas de los dos subproblemas. -/
inductive Pass (s : Mode) : Word → Word → Prop
  | nil : Pass s [] []
  | node {a b u v : Word} {m : Nat} :
      Pass s a u → Pass s b v →
      Below u (leftBound s m) →
      Below v (rightBound s m) →
      Pass s (a ++ m::b) (u ++ v ++ [m])

variable {s : Mode} {a b w u v : Word} {m : Nat}
theorem Pass.data (h : Pass s a w) :
    a.length = w.length ∧ ∀ x, x ∈ a ↔ x ∈ w := by
  induction h with
  | nil => simp
  | node _ _ _ _ ih ig =>
    constructor
    · simp [ih.1, ig.1]
    · intro x
      simp only [mem_append, mem_cons, not_mem_nil, or_false, ih.2, ig.2]
      grind

def candidates (w : Word) : Nat → List Word
  | 0 => [[]]
  | n+1 => w.flatMap (fun x => (candidates w n).map (x :: ·))

theorem finite_fiber (s : Mode) (w : Word) : ∃ n, Counts (fun a => Pass s a w) n := by
  apply count_exists (candidates w w.length)
  intro a h
  obtain ⟨he, hs⟩ := h.data
  rw [← he]
  clear he h
  have sub : ∀ x ∈ a, x ∈ w := fun x hx => (hs x).mp hx
  clear hs
  induction a with
  | nil => simp [candidates]
  | cons x a ih =>
    rw [length_cons, candidates]
    exact mem_flatMap.mpr ⟨x, sub x (by simp), mem_map.mpr
      ⟨a, ih (fun z hz => sub z (by simp [hz])), rfl⟩⟩

noncomputable def score (s : Mode) (w : Word) := Classical.choose (finite_fiber s w)

theorem counts (s : Mode) (w : Word) : Counts (fun a => Pass s a w) (score s w) :=
  Classical.choose_spec (finite_fiber s w)

theorem empty (s : Mode) : score s [] = 1 := by
  apply (counts s []).unique
  refine ⟨[[]], by simp, rfl, fun x => ?_⟩
  simp only [mem_singleton]
  exact ⟨fun e => by subst x; exact Pass.nil, fun h => eq_nil_of_length_eq_zero h.data.1⟩

theorem invert (h : Pass s a (w ++ [m])) :
    ∃ l r p q : Word, a = l ++ m::r ∧ w = p ++ q ∧ Pass s l p ∧ Pass s r q ∧
      Below p (leftBound s m) ∧
      Below q (rightBound s m) := by
  generalize he : w ++ [m] = t at h
  cases h with
  | nil => simp at he
  | @node l r p q z hl hr hp hq =>
    obtain ⟨hw, hz⟩ := append_inj' he rfl
    simp at hz
    subst z
    exact ⟨l, r, p, q, rfl, hw, hl, hr, hp, hq⟩

theorem bad (s : Mode) (p : Word) (z : Nat) (t : Word) (ht : t ≠ [])
    (hb : Below t z) : score s (p ++ [z] ++ t) = 0 := by
  apply (counts s _).unique
  refine ⟨[], by simp, rfl, fun a => ⟨by simp, fun h => ?_⟩⟩
  obtain he | ⟨v, y, he⟩ := eq_nil_or_concat t
  · contradiction
  rw [concat_eq_append] at he
  subst t
  rw [← append_assoc] at h
  obtain ⟨_, _, u, r, _, hu, _, _, h1, h2⟩ := invert h
  have hy := hb y (by simp)
  have hz : z ∈ u ++ r := by rw [← hu]; simp
  rcases mem_append.mp hz with hx | hx
  · have := h1 z hx; cases s <;> simp [leftBound] at this <;> omega
  · have := h2 z hx; cases s <;> simp [rightBound] at this <;> omega

/-- Una frontera marcada se recupera localizando la primera copia de m. -/
theorem marker {c e : Word} (ha : m ∉ a) (hc : m ∉ c)
    (h : a ++ m::b = c ++ m::e) : a = c ∧ b = e := by
  rcases append_eq_append_iff.mp h with ⟨s, rfl, hs⟩ | ⟨s, rfl, hs⟩
  · cases s with
    | nil => simp_all
    | cons x xs => simp at hs; simp [← hs.1] at hc
  · cases s with
    | nil => simp_all
    | cons x xs => simp at hs; simp [← hs.1] at ha

theorem missing (h : Pass s a w) (hb : Below w m) : m ∉ a :=
  fun hm => Nat.lt_irrefl _ (hb m ((h.data.2 m).mp hm))

def Join (s : Mode) (m : Nat) (t L w z : Word) :=
  ∃ a b, Pass s a L ∧ Pass s b (w ++ t) ∧ z = a ++ m::b

def Span (s : Mode) (m : Nat) (t L w z : Word) :=
  ∃ u v : Word, w = u ++ v ∧ Join s m t (L ++ u) v z

theorem count_span (s : Mode) (m : Nat) (t : Word) (G : Score)
    (hg : ∀ v, Below v m → score s (v ++ t) = G v)
    (L w : Word) (hl : Below L m) (hw : Below w m) :
    Counts (Span s m t L w) (cuts (score s) G L w) := by
  induction w generalizing L with
  | nil =>
    rw [cuts, ← hg [] hw]
    have hj : Counts (Join s m t L []) (score s L * score s ([] ++ t)) :=
      (counts s L).mul (counts s ([] ++ t)) (fun a b => a ++ m::b)
        (fun _ _ _ _ ha _ hc _ => marker (missing ha hl) (missing hc hl))
    exact hj.congr (by simp [Span, eq_comm (a:= ([] : Word)), and_assoc])
  | cons x xs ih =>
    have hx : x < m := hw x (by simp)
    have hs : Below xs m := fun y hy => hw y (by simp [hy])
    have hL : Below (L ++ [x]) m := below_append.mpr ⟨hl, by simp [Below, hx]⟩
    have hj : Counts (Join s m t L (x::xs)) (score s L * G (x::xs)) := by
      rw [← hg _ hw]
      exact (counts s L).mul (counts s _) (fun a b => a ++ m::b)
        (fun _ _ _ _ ha _ hc _ => marker (missing ha hl) (missing hc hl))
    have hd : ∀ z, Join s m t L (x::xs) z → Span s m t (L ++ [x]) xs z → False := by
      rintro z ⟨a,b,pa,_,rfl⟩ ⟨u,v,he,c,e,pc,_,hz⟩
      have hu := (below_append.mp (he ▸ hs : Below (u ++ v) m)).1
      have hac := (marker (missing pa hl) (missing pc (below_append.mpr ⟨hL,hu⟩)) hz).1
      have h1 := pa.data.1
      have h2 := pc.data.1
      simp [hac] at h1 h2
      omega
    rw [cuts]
    apply (hj.add (ih _ hL hs) hd).congr
    intro z
    constructor
    · rintro (hz | ⟨u,v,he,hz⟩)
      · exact ⟨[], _, rfl, by simpa using hz⟩
      · exact ⟨x::u,v,by simp [he],by simpa using hz⟩
    · rintro ⟨u,v,he,hz⟩
      cases u with
      | nil => simp at he; subst v; left; simpa using hz
      | cons y u =>
        simp at he
        obtain ⟨rfl,he⟩ := he
        exact Or.inr ⟨u,v,he,by simpa using hz⟩

theorem span_rule (hw : Below w m) (t : Word)
    (ht : Below t (rightBound s m)) (ht' : t = [] ∨ ∃ r, t = m::r)
    (G : Score) (hg : ∀ v, Below v m → score s (v ++ t) = G v) :
    score s (w ++ t ++ [m]) = cuts (score s) G [] w := by
  apply (counts s _).unique
  apply (count_span s m t G hg [] w (by simp [Below]) hw).congr
  intro z
  constructor
  · rintro ⟨u,v,rfl,a,b,ha,hb,rfl⟩
    rw [nil_append] at ha
    obtain ⟨hu,hv⟩ := below_append.mp hw
    rw [append_assoc u v t]
    exact Pass.node ha hb (below_mono hu (by cases s <;> simp [leftBound]))
      (below_append.mpr ⟨below_mono hv (by cases s <;> simp [rightBound]),ht⟩)
  · intro h
    obtain ⟨a,b,p,q,rfl,he,ha,hb,hp,_⟩ := invert h
    rcases append_eq_append_iff.mp he with ⟨l,rfl,hl⟩ | ⟨l,hl,rfl⟩
    · have hnil : l = [] := by
        cases l with
        | nil => rfl
        | cons x xs =>
          rcases ht' with rfl | ⟨r,rfl⟩
          · simp at hl
          · cases s with
            | hare =>
              simp at hl
              exact False.elim (Nat.lt_irrefl _ (hp m (by simp [hl.1])))
            | tortoise => exact False.elim (Nat.lt_irrefl _ (ht m (by simp)))
      subst l
      simp at hl ha
      subst q
      exact ⟨w,[],by simp,a,b,by simpa using ha,by simpa using hb,rfl⟩
    · exact ⟨p,l,hl,a,b,by simpa using ha,hb,rfl⟩

theorem binary (s : Mode) : Binary (score s) := by
  intro w m hw
  simpa using span_rule (s:=s) hw [] (by simp [Below]) (Or.inl rfl)
    (score s) (by simp)

theorem hare_root (r : Nat) (hw : Below w m) :
    score hare (w ++ replicate r m) = forest (score hare) r w := by
  induction r generalizing w with
  | zero => simp [forest]
  | succ r ih =>
    rw [replicate_succ', ← append_assoc, forest]
    apply span_rule hw _ (below_run (Nat.lt_succ_self _)) _ _ (fun _ h => ih h)
    cases r with
    | zero => left; rfl
    | succ n => right; exact ⟨_,replicate_succ⟩

theorem tortoise_again (hw : Below w (m+1)) (hm : ∃ t, w = t ++ [m]) :
    score tortoise (w ++ [m]) = score tortoise w := by
  apply (counts tortoise _).unique
  have h := (counts tortoise w).mul (counts tortoise []) (fun a b => a ++ m::b)
    (by
      intro a b c e _ hb _ he eq
      have hb0 := eq_nil_of_length_eq_zero hb.data.1
      have he0 := eq_nil_of_length_eq_zero he.data.1
      subst b e
      exact ⟨append_cancel_right eq,rfl⟩)
  rw [empty, Nat.mul_one] at h
  apply h.congr
  intro z
  constructor
  · rintro ⟨a,b,ha,hb,rfl⟩
    simpa using (Pass.node (m:=m) ha hb hw (by simp [Below]))
  · intro hz
    obtain ⟨a,b,p,q,rfl,he,ha,hb,_,hq⟩ := invert hz
    subst w
    have hnil : q = [] := by
      obtain hq0 | ⟨t,y,hy⟩ := eq_nil_or_concat q
      · exact hq0
      obtain ⟨l,hl⟩ := hm
      rw [concat_eq_append] at hy
      subst q
      rw [← append_assoc] at hl
      have heq : [y] = [m] := (append_inj' hl rfl).2
      simp at heq
      subst y
      exact False.elim (Nat.lt_irrefl _ (hq m (by simp)))
    subst q
    exact ⟨a,b,by simpa using ha,hb,rfl⟩

theorem tortoise_root (r : Nat) (hw : Below w m) :
    score tortoise (w ++ replicate (r+1) m) = forest (score tortoise) 1 w := by
  induction r with
  | zero => exact binary tortoise w m hw
  | succ r ih =>
    rw [replicate_succ', ← append_assoc]
    apply Eq.trans (tortoise_again _ _) ih
    · exact below_append.mpr ⟨below_mono hw (Nat.le_succ _), below_run (Nat.lt_succ_self _)⟩
    · rw [replicate_succ', ← append_assoc]
      exact ⟨_,rfl⟩

def degree (s : Mode) (k : Nat) := match s with | hare => k | tortoise => 1

theorem root_formula (s : Mode) {k : Nat} (hk : 0 < k) (hw : Below w m) :
    score s (w ++ replicate k m) = forest (score s) (degree s k) w := by
  cases s with
  | hare => exact hare_root k hw
  | tortoise =>
    cases k with
    | zero => omega
    | succ r => exact tortoise_root r hw

theorem forest_empty (s : Mode) (r : Nat) : forest (score s) r [] = 1 := by
  induction r with
  | zero => exact empty s
  | succ r ih => simp [forest, cuts, empty, ih]

theorem rules (s : Mode) {k : Nat} (hk : 0 < k) : Rules (score s) k (degree s k) := by
  refine ⟨hk, by cases s <;> simp [degree, hk], ?_, bad s, fun _ _ => root_formula s hk⟩
  intro x r
  cases r with
  | zero => exact empty s
  | succ r =>
    simpa [forest_empty] using root_formula (m:=x) (w:=[]) s (Nat.succ_pos r) (by simp [Below])

/-- Una lista sin duplicados enumera exactamente todas las preimágenes. -/
theorem all_fertilities (s : Mode) (k : Nat) (hk : 2 ≤ k) (f : Nat) :
    ∃ w, Uniform k w ∧ Counts (fun a => Pass s a w) f := by
  obtain ⟨w, hw, he⟩ := spectrum (rules s (by omega : 0 < k)) (binary s) hk f
  exact ⟨w, hw, he ▸ counts s w⟩

theorem question_5_4 (s : Mode) (f : Nat) :
    ∃ w, Uniform 2 w ∧ Counts (fun a => Pass s a w) f :=
  all_fertilities s 2 (by decide) f

end Fertility
