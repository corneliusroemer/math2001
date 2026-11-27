.. _tactic_mode:

Intermediate steps
------------------

.. _therefore_discussion:

Example
~~~~~~~

Every proof we've seen so far has been a single calculation.  More typically, though, a proof will
have a more complex structure, with facts established at an early stage which are not used immediately,
but instead brought in later.

For example, here's the algebra problem from :numref:`Example %s <1_3_3>`.

.. admonition:: Problem

   Let :math:`a` and :math:`b` be real numbers and suppose that :math:`a-5b=4`
   and :math:`b+2=3`.  Show that :math:`a=9`.

We previously solved it by a single long calculation,

.. math::

   a
   &= \ldots\\
   &= \ldots\\
   &= 9.

But another way to express the solution -- maybe more natural, and closer to how you might have
learned to solve it in high school -- is to first solve for :math:`b`, and then substitute that
in to help solve for :math:`a`.

.. admonition:: Solution

   Since :math:`b+2=3`, we have :math:`b=1`.  Therefore

   .. math::

      a
      &= (a - 5b) + 5b\\
      &= 4 + 5 \cdot 1 \\
      &= 9.

This is the first time we have seen a proof with words.  The sentence

   Since :math:`b+2=3`, we have :math:`b=1`.

is a use of the reasoning discussed in :numref:`Section %s <shortcut>`:  The fact :math:`b=1` is
deduced from the hypothesis :math:`b+2=3` by mentally subtracting 2 from both sides, and this is
considered sufficiently obvious that we don't explain the reasoning apart from indicating which of
the hypotheses is being invoked.

We have now added one more fact, :math:`b=1`, to our list of known facts in this problem, and
we carry out a calculational proof in which this fact is used (it is substituted, together with
:math:`a-5b=4`, at the step :math:`(a - 5b) + 5b = 4 + 5 \cdot 1`).  The word "Therefore"
(synonyms: "Thus", "So") introduces this calculational proof; its meaning is that the fact just
proved will be used in the reasoning which follows.

Here is how this argument looks in Lean. We state :math:`b=1` with the keyword ``have hb``. This is
immediately followed by the reasoning to justify this fact:  adding/subtracting something from the
hypothesis :math:`b+2=3`, which in this problem is named ``h2``.  Then we give a calculational
proof as usual, in which the fact :math:`b=1` (under the name ``hb``) gets used at some point.

.. code-block:: lean

   example {a b : ℝ} (h1 : a - 5 * b = 4) (h2 : b + 2 = 3) : a = 9 := by
     have hb : b = 1 := by addarith [h2]
     calc
       a = a - 5 * b + 5 * b := by ring
       _ = 4 + 5 * 1 := by rw [h1, hb]
       _ = 9 := by ring

It's not so hard to understand this proof step by step by reading the Lean code.  But Lean actually
provides a powerful tool to help us understand multi-step proofs: the *Lean Infoview* window, which
we will now use for the first time.  Let's walk through what the infoview can tell us as we work
through this problem.

1. Put your cursor at the start of the line

   .. code-block:: lean

      have hb : b = 1

   and look at the Lean Infoview window.  We see this:

   .. code-block:: text

      a b : ℝ
      h1 : a - 5 * b = 4
      h2 : b + 2 = 3
      ⊢ a = 9

   This is simply a vertically-displayed version of the problem we started with:

   .. code-block:: lean

      example {a b : ℝ} (h1 : a - 5 * b = 4) (h2 : b + 2 = 3) :
        a = 9 :=

   It lists all the variables and hypotheses given to us in the problem, and, next to the symbol
   ``⊢``, it displays our *goal*: to show ``a = 9``.

2. Next, move your cursor to the start of the lines

   .. code-block:: lean

      calc
        a = (a - 5 * b) + 5 * b := by ring

   The newly-proved fact ``hb``, that ``b = 1``, has been added to the list of hypotheses in the
   infoview.

   .. code-block:: text

      a b : ℝ
      h1 : a - 5 * b = 4
      h2 : b + 2 = 3
      hb : b = 1
      ⊢ a = 9

3. Finally, move your cursor to the start of the line below the last line of code,

   .. code-block:: lean

      _ = 9 := by ring

   The infoview now displays no tasks for us. Instead it displays the message

   .. code-block:: text

      No goals

   which serves as a visual confirmation that the ``calc`` block solved the goal, thus
   completing the problem.

Example
~~~~~~~

Here's another example of reasoning in which we establish an intermediate statement before the main
proof.

.. admonition:: Problem

   Let :math:`m` and :math:`n` be integers, and suppose that :math:`m+3\le 2n-1` and :math:`n\le 5`.
   Show that :math:`m\le 6`.

.. admonition:: Solution

   We have that

   .. math::

      m+3&\le 2n-1\\
      &\le 2\cdot 5-1\\
      &= 9,

   so :math:`m \le 6`.

Here, the intermediate step is the fact :math:`m+3\le 9`.  This can be read off by looking at the
calculational proof following the text

   We have that

The top left expression in the calculation is :math:`m+3`, the bottom right expression is
:math:`9`, and the sequence of relations :math:`\le`, :math:`\le`, :math:`=` at the steps in
between together establish the relation :math:`\le` between :math:`m+3` and :math:`9`.

We discussed in :numref:`Example %s <therefore_discussion>` the meaning of "therefore"/"thus"/"so". Here
the text

   so :math:`m \le 6`.

tells us that the fact just proved (:math:`m+3\le 9`) implies that :math:`m \le 6`, by a proof
which is too straightforward to require further details; in this case it's another example of the
add/subtract-from-both-sides reasoning discussed in :numref:`Section %s <shortcut>`.

Here is the same proof in Lean.  A calculation block which is being used to establish an
intermediate step is introduced and named by ``have``:

.. code-block:: lean

   example {m n : ℤ} (h1 : m + 3 ≤ 2 * n - 1) (h2 : n ≤ 5) : m ≤ 6 := by
     have h3 :=
     calc
       m + 3 ≤ 2 * n - 1 := by rel [h1]
       _ ≤ 2 * 5 - 1 := by rel [h2]
       _ = 9 := by numbers
     addarith [h3]

Notice that, right at the beginning of the final line

.. code-block:: lean

   addarith [h3]

the goal state (as displayed in the infoview) is

.. code-block:: text

   m n : ℤ
   h1 : m + 3 ≤ 2 * n - 1
   h2 : n ≤ 5
   h3 : m + 3 ≤ 9
   ⊢ m ≤ 6

The fact :math:`m + 3 \le 9`, which was established by the calc block and given the name ``h3``, is
now available as an additional fact to use in future steps, and indeed it is used in the next step
(``addarith [h3]``).

Example
~~~~~~~

Let's redo another example, this time :numref:`Example %s <1_4_2>`.  The problem was:

.. admonition:: Problem

   Let :math:`r` and :math:`s` be rational numbers, and suppose that
   :math:`s+3\geq r` and :math:`s+r \leq 3`.  Show that :math:`r\leq 3`.

We did it before by a single, clever, calculation, but the following solution, though longer, might
be easier to come up with.

.. admonition:: Solution

   From :math:`s + 3 \geq r` we have :math:`r \leq 3 + s`, and
   from :math:`s + r \leq 3` we have :math:`r \leq 3 - s`.
   Therefore

   .. math::

      r&=\frac{r+r}{2}\\
      &\leq \frac{(3+s)+(3-s)}{2}\\
      &=3.

There are two intermediate steps in this problem: proving that :math:`r \leq 3 + s` and that
:math:`r \leq 3 - s`.

Exercise: Here is a Lean setup for this problem, with the stated intermediate intermediate steps
(not yet justified), and the outline of the stated calculational proof as the final step.  Fill in
all the sorries. Also, try to predict what the infoview will display at each position in the proof,
and then compare your prediction with reality.

.. code-block:: lean

   example {r s : ℚ} (h1 : s + 3 ≥ r) (h2 : s + r ≤ 3) : r ≤ 3 := by
     have h3 : r ≤ 3 + s := by sorry -- justify with one tactic
     have h4 : r ≤ 3 - s := by sorry -- justify with one tactic
     calc
       r = (r + r) / 2 := by sorry -- justify with one tactic
       _ ≤ (3 - s + (3 + s)) / 2 := by sorry -- justify with one tactic
       _ = 3 := by sorry -- justify with one tactic

Example
~~~~~~~

The next problem features a new form of reasoning.

.. admonition:: Problem

   Let :math:`t` be a real number, and suppose that :math:`t^2=3t` and :math:`t \geq 1`.  Show that
   in fact :math:`t\geq 2`.

.. admonition:: Solution

   We have that

   .. math::

      t\cdot t&=t^2\\
      &=3t,

   so :math:`t=3`.  Thus :math:`t\geq 2`.

The first step of this proof is a calculation establishing the intermediate statement
:math:`t\cdot t=3t`.  Then, with the phrase

   so :math:`t=3`

we establish another intermediate statement, :math:`t=3`, by cancelling :math:`t` from the left and
right sides of :math:`t\cdot t=3t`.  Finally, we deduce the goal, :math:`t=3`.

In Lean, cancellation reasoning is done with the ``cancel`` tactic.  In the proof below, you will
see that before the line ``cancel t at h3`` the goal state contains the hypothesis

.. code-block:: text

   h3 : t * t = 3 * t

and after that line it has been modified to

.. code-block:: text

   h3 : t = 3

Here is the full proof in Lean.

.. code-block:: lean

   example {t : ℝ} (h1 : t ^ 2 = 3 * t) (h2 : t ≥ 1) : t ≥ 2 := by
     have h3 :=
     calc t * t = t ^ 2 := by ring
       _ = 3 * t := by rw [h1]
     cancel t at h3
     addarith [h3]

There is a mathematical subtlety here.  You can only cancel a common factor from both
sides of an equation if that common factor is known to be nonzero.  In this problem, Lean can deduce
that the common factor, ``t``, is nonzero.  Why?

Example
~~~~~~~

Here's another problem in which we establish an intermediate fact and then simplify it.

.. admonition:: Problem

   Let :math:`a` and :math:`b` be real numbers, and suppose that :math:`a ^ 2 = b ^ 2 + 1` and
   that :math:`a` is nonnegative.  Show that :math:`a \geq 1`.

.. admonition:: Solution

   We have that

   .. math::

      a ^ 2&= b^2 +1\\
      &\geq 1\\
      &=1^2,

   so :math:`a\geq 1`.

The deduction from :math:`a ^ 2 \geq 1 ^ 2` that :math:`a \geq 1` is again something that the
``cancel`` tactic can do.  Notice that Lean is silently checking the condition for this to be
valid (that :math:`a\geq 0`).  Check that if you delete the hypothesis ``h2 : a ≥ 0`` then the
cancellation step fails in Lean.

.. code-block:: lean

   example {a b : ℝ} (h1 : a ^ 2 = b ^ 2 + 1) (h2 : a ≥ 0) : a ≥ 1 := by
     have h3 :=
     calc
       a ^ 2 = b ^ 2 + 1 := by rw [h1]
       _ ≥ 1 := by extra
       _ = 1 ^ 2 := by ring
     cancel 2 at h3

Example
~~~~~~~

We conclude the section with some exercises translating prose proofs into Lean proofs.  The
difficult part with these problems is to pick out, from the text, what the intermediate statements
are.

First, we redo one more example, this time :numref:`Example %s <1_4_1>`.  The problem was:

.. admonition:: Problem

   Let :math:`x` and :math:`y` be integers, and suppose that
   :math:`x + 3 \le 2` and :math:`y + 2x\geq 3`.  Show that :math:`y>3`.

Here is a solution which uses an intermediate step.

.. admonition:: Solution

   Since :math:`x + 3 \le 2`, we have :math:`x \leq -1`. So

   .. math::

      y&\geq 3-2x\\
      &\geq 3-2\cdot -1\\
      &>3.

Exercise: Identify the intermediate step, and express this solution in Lean.

.. code-block:: lean

   example {x y : ℤ} (hx : x + 3 ≤ 2) (hy : y + 2 * x ≥ 3) : y > 3 := by
     sorry

.. _prove_sq_le_sq:

Example
~~~~~~~

This next one is mathematically a little harder.

.. admonition:: Problem

   Let :math:`a` and :math:`b` be real numbers and suppose that :math:`-b \le a \le b`.
   Show that :math:`a ^ 2 \le b ^ 2`.

.. admonition:: Solution

   By the first part of the hypothesis, :math:`0 \le b + a`, and by the
   second part of the hypothesis, :math:`0 \le b - a`.

   Therefore :math:`(b + a)(b - a)` is nonnegative, so

   .. math::

      a ^ 2  &\le a ^ 2 + (b+a)(b-a)\\
      &= b ^ 2.

Exercise: Identify the two intermediate steps, and express this solution in Lean.  (Note that Lean
is a little more powerful here than the human reader:  you do not need to give any Lean translation
of the step

   Therefore :math:`(b + a)(b - a)` is nonnegative,

instead Lean will figure this out by itself at the point where this is needed.)

.. code-block:: lean

   example (a b : ℝ) (h1 : -b ≤ a) (h2 : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
     sorry

.. _cube_inequality:

Example
~~~~~~~

.. admonition:: Problem

   Let :math:`a` and :math:`b` be real numbers and suppose that :math:`a \le b`.
   Show that :math:`a ^ 3 \le b ^ 3`.

Notice that we are not assuming that :math:`a` and :math:`b` be positive, so our easier tricks for
the behaviour of inequalities under multiplication/powers do not apply.

.. admonition:: Solution

   Since :math:`a \le b`, we have :math:`0 \le b - a`.

   Therefore :math:`\frac{(b - a)\left[(b - a)^2+3(b+a)^2\right]}{4}` is nonnegative, so

   .. math::

      a ^ 3 &\le a ^ 3 + \frac{(b - a)\left[(b - a)^2+3(b+a)^2\right]}{4}\\
      &= b ^ 3.

Exercise: Identify the intermediate step, and express this solution in Lean.

.. code-block:: lean

   example (a b : ℝ) (h : a ≤ b) : a ^ 3 ≤ b ^ 3 := by
     sorry

Exercises
~~~~~~~~~

1. Let :math:`x` be a rational number whose square is 4, and which is greater than 1.  Show that
   :math:`x=2`.

   Suggested steps: Prove that :math:`x(x+2)=2(x+2)`, then cancel to deduce that :math:`x=2`.

   .. code-block:: lean

      example {x : ℚ} (h1 : x ^ 2 = 4) (h2 : 1 < x) : x = 2 := by
        sorry

2. Let :math:`n` be an integer satisfying :math:`n^2+4=4n`.  Prove that :math:`n=2`.

   Suggested steps:  Prove that :math:`(n-2)^2=0`, cancel the square to deduce that :math:`n-2=0`,
   then finish off.

   .. code-block:: lean

      example {n : ℤ} (hn : n ^ 2 + 4 = 4 * n) : n = 2 := by
        sorry

3. Let :math:`x` and :math:`y` be rational numbers, and suppose that :math:`xy=1` and
   :math:`x \ge 1`.  Show that :math:`y \le 1`.

   Suggested steps:  Prove that :math:`0<xy`, cancel :math:`x` to deduce that :math:`0<y`, then
   give a calculation to prove the goal.

   .. code-block:: lean

      example (x y : ℚ) (h : x * y = 1) (h2 : x ≥ 1) : y ≤ 1 := by
        sorry
