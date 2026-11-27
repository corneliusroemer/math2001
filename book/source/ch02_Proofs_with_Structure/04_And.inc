.. _and:

"And"
-----

Example
~~~~~~~

In mathematics, the word "and" (denoted :math:`\land` as a logical symbol), like "or", can connect
two statements. For example, here is a problem in which the hypothesis is an "and"-statement.

.. admonition:: Problem

   Let :math:`x` and :math:`y` be integers and suppose that :math:`2x-y=4`
   and :math:`y-x+1=2`.  Prove that :math:`x=5`.

In fact, we studied this problem before, in :numref:`Example %s <simultaneous>`.  Then, we
considered the problem as having two separate hypotheses:

* :math:`2x-y=4`
* :math:`y-x+1=2`

but now for the sake of argument we're considering it as having a single hypothesis:

* :math:`2x-y=4` and :math:`y-x+1=2`.

The distinction is pretty pedantic, and invisible in the text.  In Lean, it's more visible: we
might find ourselves in a situation with a hypothesis which explicitly features the ``∧`` symbol,
like

.. code-block:: text

   x y : ℤ
   h : 2 * x - y = 4 ∧ y - x + 1 = 2
   ⊢ x = 5

In such a situation, the tactic ``obtain`` will split up an "and" hypothesis into its constituent
parts,

.. code-block:: text

   x y : ℤ
   h1 : 2 * x - y = 4
   h2 : y - x + 1 = 2
   ⊢ x = 5

and then the problem can be solved accessing each of these parts separately, as needed.  In this
case we have effectively brought the problem back to the setup of
:numref:`Example %s <simultaneous>`.

.. code-block:: lean

   example {x y : ℤ} (h : 2 * x - y = 4 ∧ y - x + 1 = 2) : x = 5 := by
     obtain ⟨h1, h2⟩ := h
     calc
       x = 2 * x - y + (y - x + 1) - 1 := by ring
       _ = 4 + 2 - 1 := by rw [h1, h2]
       _ = 5 := by ring

.. _abs_le_of_sq_le_sq:

Example
~~~~~~~

"And" hypotheses turn up relatively rarely in the wild.  One situation in which one might occur is
when a single hypothesis has two natural consequences, which are paired together in a lemma.  For
example, if :math:`x^2 \le y^2` for some positive number :math:`y`, then one can draw the conclusion
:math:`-y \le x \le y`, which is shorthand (recall :numref:`Example %s <shorthand>`) for
":math:`-y\leq x` and :math:`x\le y`."

.. admonition:: Problem

   Let :math:`p` be a rational number for which :math:`p^2\le 8`.  Show that :math:`p\ge -5`.

.. admonition:: Solution

   We have that

   .. math::

      p^2&\le 9\\
      &= 3^2,

   and 3 is positive, so :math:`-3\le p\le 3`.  Thus

   .. math::

      p&\ge -3\\
      &\ge -5.

In Lean, we use the lemma ``abs_le_of_sq_le_sq'`` for this argument.  This lemma was added to Lean's
library by a Fordham student, Ben Davidson. Note the ``∧`` in the conclusion of the lemma statement.

.. code-block:: lean

   theorem abs_le_of_sq_le_sq' {x y : ℚ} (h1 : x ^ 2 ≤ y ^ 2) (h2 : 0 ≤ y) :
       -y ≤ x ∧ x ≤ y :=

Exercise: I have written up in Lean the part of the proof which gets us to the intermediate fact
``hp' : -3 ≤ p ∧ p ≤ 3``. Deal with this "and" hypothesis and then finish the proof in Lean.

.. code-block:: lean

   example {p : ℚ} (hp : p ^ 2 ≤ 8) : p ≥ -5 := by
     have hp' : -3 ≤ p ∧ p ≤ 3
     · apply abs_le_of_sq_le_sq'
       calc
         p ^ 2 ≤ 9 := by addarith [hp]
         _ = 3 ^ 2 := by numbers
       numbers
     sorry

Note a new piece of Lean syntax in the above proof: a line like

.. code-block:: lean

   have hp' : -3 ≤ p ∧ p ≤ 3

without a justification will cause Lean to ask you for that justification -- that is, a new goal
will appear, the goal of proving that statement.

.. code-block:: text

   2 goals

   p : ℚ
   hp : p ^ 2 ≤ 8
   ⊢ -3 ≤ p ∧ p ≤ 3

   p : ℚ
   hp : p ^ 2 ≤ 8
   hp' : -3 ≤ p ∧ p ≤ 3
   ⊢ p ≥ -5

After you complete the proof (as I did here),
you are back to where you were before except that the fact ``hp'`` is now a fully-justified
intermediate fact, available for use.

Example
~~~~~~~

It also sometimes happens that the goal of a problem features an "and" statement.  For example, you
might be given a system of simultaneous equations, and asked to determine the values of all the
variables appearing.  Here's a system of simultaneous equations we saw before in
:numref:`Example %s <1_3_3>`, but the problem statement has been tweaked to ask us to find the
values of both :math:`a` and :math:`b`.

.. admonition:: Problem

   Let :math:`a` and :math:`b` be real numbers and suppose that :math:`a-5b=4`
   and :math:`b+2=3`.  Show that :math:`a=9` and :math:`b=1`.

One way to solve such a problem is to establish the two facts asked for completely independently:

.. admonition:: Solution

   We have,

   .. math::

      a
      &= 4 + 5b \\
      &= -6 + 5(b + 2) \\
      &= -6 + 5 \cdot 3 \\
      &= 9,

   and since :math:`b+2=3`, we have :math:`b=1`.

In Lean, we write this proof using the ``constructor`` tactic, which takes a problem in which the
goal is an "and" statement,

.. code-block:: lean

   a b : ℝ
   h1 : a - 5 * b = 4
   h2 : b + 2 = 3
   ⊢ a = 9 ∧ b = 1

and reduces it two simpler tasks, one for each part of the "and".

.. code-block:: lean

   a b : ℝ
   h1 : a - 5 * b = 4
   h2 : b + 2 = 3
   ⊢ a = 9

   a b : ℝ
   h1 : a - 5 * b = 4
   h2 : b + 2 = 3
   ⊢ b = 1

We then write up Lean proofs for these two tasks, one after the other.

.. code-block:: lean

   example {a b : ℝ} (h1 : a - 5 * b = 4) (h2 : b + 2 = 3) : a = 9 ∧ b = 1 := by
     constructor
     · calc
         a = 4 + 5 * b := by addarith [h1]
         _ = -6 + 5 * (b + 2) := by ring
         _ = -6 + 5 * 3 := by rw [h2]
         _ = 9 := by ring
     · addarith [h2]

Alternatively, there might be an intermediate fact which you wish to note and then use in both
parts of the proof.  For example, you might want to first solve for :math:`b`, and then use that to
shorten the work of solving for :math:`a`.

.. admonition:: Solution

   Since :math:`b+2=3`, we have :math:`b=1`.  Therefore

   .. math::

      a
      &= 4 + 5b \\
      &= 4 + 5 \cdot 3 \\
      &= 9.

It is typically left to the reader to check that both parts of the desired goal, :math:`a=9` and
:math:`b=1`, are established somewhere along the way.

Here is how this proof looks in Lean.  The important observation is that if there is something you
want to use in both parts of the proof (here, the fact :math:`b=1`), then this must be established
before the tactic ``constructor`` is used.  When the tactic ``constructor`` is used, all facts
established so far become available for both of the two tasks created:

.. code-block:: text

   a b : ℝ
   h1 : a - 5 * b = 4
   h2 : b + 2 = 3
   hb : b = 1
   ⊢ a = 9

   a b : ℝ
   h1 : a - 5 * b = 4
   h2 : b + 2 = 3
   hb : b = 1
   ⊢ b = 1

.. code-block:: lean

   example {a b : ℝ} (h1 : a - 5 * b = 4) (h2 : b + 2 = 3) : a = 9 ∧ b = 1 := by
     have hb : b = 1 := by addarith [h2]
     constructor
     · calc
         a = 4 + 5 * b := by addarith [h1]
         _ = 4 + 5 * 1 := by rw [hb]
         _ = 9 := by ring
     · apply hb

Example
~~~~~~~

One more example with an "and" in the goal.

.. admonition:: Problem

   Let :math:`a` and :math:`b` be real numbers and suppose that :math:`a^2+b^2=0`.  Show that
   :math:`a=0` and :math:`b=0`.

.. admonition:: Solution

   We first show that :math:`a^2=0`.  :math:`(\star)` Indeed,

   .. math::

      a ^ 2 &\le a ^ 2 + b ^ 2\\
      &=0.

   and also since squares are nonnegative :math:`a^2\geq 0`.

   By :math:`(\star)`, :math:`a=0`.  Also by :math:`(\star)`,

   .. math::

      b ^ 2 &= a ^ 2 + b ^ 2\\
      &=0,

   so :math:`b=0`.

Part of this problem might feel familiar.  The proof of the intermediate goal, :math:`a^2=0`, is
a repeat of :numref:`Example %s <sum_sq_eq_zero1>`.

Here is the problem statement in Lean, together with a proof of the intermediate goal :math:`a^2=0`
copied from :numref:`Example %s <sum_sq_eq_zero1>`.  Fill in the rest of the proof.  The tactic
``cancel`` will be helpful to deduce that quantities are zero when their squares are known to be
zero.

.. code-block:: lean

   example {a b : ℝ} (h1 : a ^ 2 + b ^ 2 = 0) : a = 0 ∧ b = 0 := by
     have h2 : a ^ 2 = 0
     · apply le_antisymm
       calc
         a ^ 2 ≤ a ^ 2 + b ^ 2 := by extra
         _ = 0 := by rw [h1]
       extra
     sorry

Exercises
~~~~~~~~~

1. Let :math:`a` and :math:`b` be rational numbers and suppose that
   :math:`a \le 1` and :math:`a + b \le 3`.  Show that :math:`2a+b \le 4`.

   .. code-block:: lean

      example {a b : ℚ} (H : a ≤ 1 ∧ a + b ≤ 3) : 2 * a + b ≤ 4 := by
        sorry

2. Let :math:`r` and :math:`s` be real numbers and suppose that
   :math:`r + s \le 1` and :math:`r - s \le 5`.  Show that :math:`2r \le 6`.

   .. code-block:: lean

      example {r s : ℝ} (H : r + s ≤ 1 ∧ r - s ≤ 5) : 2 * r ≤ 6 := by
        sorry

3. Let :math:`m` and :math:`n` be integers and suppose that
   :math:`n \le 8` and :math:`m + 5 \le n`.  Show that :math:`m \le 3`.

   .. code-block:: lean

      example {m n : ℤ} (H : n ≤ 8 ∧ m + 5 ≤ n) : m ≤ 3 := by
        sorry

4. Let :math:`p` be an integer and suppose that :math:`p + 2 \ge 9`.  Show that :math:`p^2\geq 49`
   and :math:`7 \le p`.

   .. code-block:: lean

      example {p : ℤ} (hp : p + 2 ≥ 9) : p ^ 2 ≥ 49 ∧ 7 ≤ p := by
        sorry

5. Let :math:`a` be a rational number and suppose that :math:`a - 1 \ge 5`.  Show that
   :math:`a \ge 6` and :math:`3a \ge 10`.

   .. code-block:: lean

      example {a : ℚ} (h : a - 1 ≥ 5) : a ≥ 6 ∧ 3 * a ≥ 10 := by
        sorry

6. Let :math:`x` and :math:`y` be rational numbers and suppose that :math:`x + y = 5` and
   :math:`x + 2y = 7`.  Show that :math:`x=3` and :math:`y=2`.

   .. code-block:: lean

      example {x y : ℚ} (h : x + y = 5 ∧ x + 2 * y = 7) : x = 3 ∧ y = 2 := by
        sorry

7. Let :math:`a` and :math:`b` be real numbers and suppose that :math:`ab=a=b`.  Show that either
   :math:`a=b=0` or :math:`a=b=1`.

   You will probably need the lemma ``eq_zero_or_eq_zero_of_mul_eq_zero`` proved in
   :numref:`Example %s <solve_quadratic>`.

   .. code-block:: lean

      example {a b : ℝ} (h1 : a * b = a) (h2 : a * b = b) :
          a = 0 ∧ b = 0 ∨ a = 1 ∧ b = 1 := by
        sorry
