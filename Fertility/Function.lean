import Fertility.Maps
namespace Fertility
open List Mode

variable {s : Mode} {a b w u v : Word} {m : Nat}

theorem transfer (h : Pass s a w) : Below a m ↔ Below w m := by
  simp only [Below, h.data.2]

theorem pivot (s : Mode) (w : Word) (h : w ≠ []) :
    ∃ a m b, w = a ++ m::b ∧ Below a (leftBound s m) ∧ Below b (rightBound s m) := by
  induction w with
  | nil => contradiction
  | cons x t ih =>
    by_cases ht : t = []
    · subst t; exact ⟨[], x, [], rfl, by simp [Below], by simp [Below]⟩
    obtain ⟨a,m,b,he,ha,hb⟩ := ih ht
    subst t
    by_cases hx : x < leftBound s m
    · exact ⟨x::a,m,b,rfl, fun y hy => (mem_cons.mp hy).elim
        (fun e => e ▸ hx) (ha _),hb⟩
    refine ⟨[],x,_,rfl,by simp [Below],?_⟩
    intro y hy
    simp only [mem_append, mem_cons] at hy
    rcases hy with hy | rfl | hy
    · have := ha y hy; cases s <;> simp [leftBound,rightBound] at * <;> omega
    · cases s <;> simp [leftBound,rightBound] at * <;> omega
    · have := hb y hy; cases s <;> simp [leftBound,rightBound] at * <;> omega

theorem total (s : Mode) (w : Word) : ∃ u, Pass s w u := by
  by_cases he : w = []
  · subst w; exact ⟨[],Pass.nil⟩
  obtain ⟨a,m,b,h,ha,hb⟩ := pivot s w he
  have h1 : a.length < w.length := by simp [h]
  have h2 : b.length < w.length := by simp [h]; omega
  obtain ⟨u,hu⟩ := total s a
  obtain ⟨v,hv⟩ := total s b
  rw [h]
  exact ⟨_,Pass.node hu hv ((transfer hu).mp ha) ((transfer hv).mp hb)⟩
termination_by w.length

theorem maximal (ha : Below a (leftBound s m)) (hb : Below b (rightBound s m)) :
    Below (a ++ m::b) (m+1) := by
  intro y hy
  simp only [mem_append,mem_cons] at hy
  rcases hy with h | rfl | h
  · have := ha y h; cases s <;> simp [leftBound] at this <;> omega
  · omega
  · have := hb y h; cases s <;> simp [rightBound] at this <;> omega

theorem functional (h : Pass s w u) (g : Pass s w v) : u = v := by
  induction h generalizing v with
  | nil => exact (eq_nil_of_length_eq_zero g.data.1.symm).symm
  | @node a b l r m pa pb hl hr ih ig =>
    generalize he : a ++ m::b = t at g
    cases g with
    | nil => simp at he
    | @node c d p q z pc pd hp hq =>
      have ha := (transfer pa).mpr hl
      have hb := (transfer pb).mpr hr
      have hc := (transfer pc).mpr hp
      have hd := (transfer pd).mpr hq
      have hm := maximal ha hb z (by rw [he]; simp)
      have hz := maximal hc hd m (by rw [← he]; simp)
      have : z = m := by omega
      subst z
      have hsplit : a = c ∧ b = d := by
        cases s with
        | hare => exact marker (missing pa hl) (missing pc hp) he
        | tortoise =>
          have e := congrArg List.reverse he
          simp [append_assoc] at e
          obtain ⟨h1,h2⟩ := marker (a:=b.reverse) (c:=d.reverse) (m:=m)
            (by simpa using missing pb hr) (by simpa using missing pd hq) e
          simp_all
      obtain ⟨rfl,rfl⟩ := hsplit
      rw [ih pc,ig pd]

noncomputable def run (s : Mode) (w : Word) := Classical.choose (total s w)

theorem uniform_spectrum (s : Mode) (k : Nat) (hk : 2 ≤ k) (f : Nat) :
    ∃ w, Uniform k w ∧ Counts (fun a => run s a = w) f := by
  obtain ⟨w, hw, hf⟩ := all_fertilities s k hk f
  refine ⟨w, hw, hf.congr ?_⟩
  intro a
  have h : Pass s a (run s a) := Classical.choose_spec (total s a)
  exact ⟨functional h,fun e => e ▸ h⟩
end Fertility
